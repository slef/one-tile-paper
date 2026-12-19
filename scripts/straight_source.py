"""Prepare a memory-saving Lake package override for the I-tromino proof.

Run from the root after fetching the pinned dependencies. The normal
checkout stays untouched. Lake recompiles all affected declarations.

Most certificate splits and import decoupling are already upstream in
the pinned lean-wang (5de89ee) and lean-trominoes (16a6a97d) revisions;
this script applies the remaining 3D-matching fan/gate and clause-pair
splits needed to stay strictly under a 3 GiB cgroup cap.
"""

import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text(encoding="utf-8"))
package = next(p for p in manifest["packages"] if p["name"] == "lean_trominoes")
src = Path(manifest["packagesDir"]) / package["name"]
dest = Path(".lake/straight") / package["rev"]
dest.mkdir(parents=True, exist_ok=True)
archive = subprocess.check_output([
    "git", "-C", src, "archive", package["rev"],
    "LeanTrominoes", "LeanTrominoes.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
])
subprocess.run(["tar", "-x", "-C", dest], input=archive, check=True)


def read_utf8(path: Path) -> str:
    return path.read_text(encoding="utf-8")


def write_utf8(path: Path, text: str) -> None:
    path.write_text(text, encoding="utf-8", newline="\n")


ribbon = dest / "LeanTrominoes/ThreeDM/Reduction/FromSAT/PeriodicPlanarOneInThreeToThreeDMRibbonMacrocellBounds.lean"
fan = dest / "LeanTrominoes/SAT/Planar/OccurrenceSplit/AngularFan/Direct/RetainedAngularFanDirectSourceTailSeparation.lean"

helper = """set_option Elab.async false

private theorem check_one {α : Type} [Inhabited α] {xs : List α} {p : α → Bool}
    (first : p (xs.headD default) = true)
    (rest : xs.tail.all p = true) : xs.all p = true := by
  cases xs with
  | nil => rfl
  | cons x xs =>
    rw [List.all_cons, Bool.and_eq_true]
    exact ⟨by simpa using first, rest⟩

"""

stub = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonSourceClauseCoreStubSeparation.lean")
data = read_utf8(stub)
start = data.index("private def firstTailContactCheck")
write_utf8(
    stub,
    data[:start] + helper + "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n"
    + data[start:].replace(
        "    decide +kernel",
        """    iterate 28
      refine check_one ?_ ?_
      · as_aux_lemma => decide +kernel
    decide +kernel""",
    ),
)

# Two neighboring outer fans have 28 x 28 template pairs. Leave the
# slots, colors and offsets for the kernel after choosing the pair.
for suffix in ["AdjacentVariableOuterFans", "AdjacentVariableFans", "AdjacentClauseFans",
               "VariableFanMacrocellSeparation"]:
    part = ribbon.with_name(f"PeriodicPlanarOneInThreeToThreeDMRibbon{suffix}.lean")
    data = read_utf8(part).replace("set_option maxHeartbeats 2000000", "set_option maxHeartbeats 0")
    data = data.replace("set_option maxHeartbeats 3000000", "set_option maxHeartbeats 0")
    if "import Mathlib.Tactic.FinCases" not in data:
        data = data.replace("import LeanTrominoes.", "import Mathlib.Tactic.FinCases\nimport LeanTrominoes.", 1)
    data = data.replace("namespace LeanTrominoes", "set_option Elab.async false\nnamespace LeanTrominoes", 1)
    single = """    rw [finiteAll_eq_true]
    intro i
    fin_cases i <;> as_aux_lemma => decide +kernel"""
    pair = """rw [finiteAll_eq_true]
  intro i
  rw [finiteAll_eq_true]
  intro j
  fin_cases i <;> fin_cases j <;> as_aux_lemma => decide +kernel"""
    if suffix == "AdjacentVariableOuterFans":
        data = data.replace("    decide +kernel\n", "    " + pair.replace("\n", "\n  ") + "\n")
    else:
        data = data.replace("    decide +kernel\n", single + "\n")
        if suffix == "AdjacentClauseFans":
            data = data.replace("\n  decide +kernel\n", "\n  " + pair + "\n")
    write_utf8(part, data)

# At the variable core, separate counts and triples. For checks over a
# function on three slots, enumerate the three values by extensionality.
site = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonVariableCoreLocalGates.lean")
data = read_utf8(site).replace(
    "set_option maxHeartbeats 2000000",
    "set_option maxHeartbeats 0\nset_option Elab.async false",
)
data = data.replace("import LeanTrominoes.", "import Mathlib.Tactic.FinCases\nimport LeanTrominoes.", 1)
write_utf8(
    site,
    data.replace(
        "\n  decide +kernel\n",
        """
  rw [finiteAll_eq_true]
  intro count
  rw [finiteAll_eq_true]
  intro tripleOrSlot
  fin_cases count <;> fin_cases tripleOrSlot <;> as_aux_lemma => decide +kernel
""",
    ),
)

kind_helper = """
private def kindAtSlot (a b c : VariableConnectorKind) : VariableSiteSlot → VariableConnectorKind
  | .first => a
  | .second => b
  | .third => c

"""
check_kind = """rw [finiteAll_eq_true]
  intro n
  rw [finiteAll_eq_true]
  intro k
  have h : ∃ a b c, k = kindAtSlot a b c :=
    ⟨k .first, k .second, k .third, by funext s; cases s <;> rfl⟩
  obtain ⟨a,b,c,rfl⟩ := h
  fin_cases n <;> cases a <;> cases b <;> cases c <;> as_aux_lemma => decide +kernel"""
for suffix in ["CoordinatedFans", "MacrocellSeparation"]:
    part = site.with_name(site.name.replace("LocalGates", suffix))
    data = read_utf8(part).replace("import LeanTrominoes.", "import Mathlib.Tactic.FinCases\nimport LeanTrominoes.", 1)
    start = data.index("/--")
    data = data[:start] + kind_helper + data[start:]
    for limit in [2000000, 2500000]:
        data = data.replace(
            f"set_option maxHeartbeats {limit}",
            "set_option maxHeartbeats 0\nset_option Elab.async false",
        )
    for indent in ["  ", "    "]:
        data = data.replace(
            "\n" + indent + "decide +kernel\n",
            "\n" + indent + check_kind.replace("\n  ", "\n" + indent) + "\n",
        )
    write_utf8(part, data)


# Check each pair in a separate kernel declaration. A separate module
# per first clause lets Lake keep the completed rows across retries.
def split_clause_pairs(source: str, check: str) -> str:
    crossover = "crossover" + check
    duplicator = "duplicator" + check
    count = source.count("theorem " + crossover + "_")
    if source.count("  decide +kernel") != count + source.count("theorem " + duplicator + "_"):
        raise ValueError(f"Unexpected {check} clause checks")
    return source.replace(
        "  decide +kernel",
        f"""  rw [{crossover}, finiteAll_eq_true]
  intro second
  fin_cases second <;> as_aux_lemma => decide +kernel""",
        count,
    ).replace(
        "\n  decide +kernel",
        f"""
  rw [{duplicator}, finiteAll_eq_true]
  intro arm
  cases arm <;> rw [finiteAll_eq_true] <;> intro second
  all_goals fin_cases second <;> as_aux_lemma => decide +kernel""",
    )


cross = fan.with_name("RetainedAngularFanDirectSourceCrossClauseCertificates.lean")
data = read_utf8(cross)
row = "theorem crossoverOtherTargetsCheck_case"
first = data.index(row)
stop = data.index("theorem crossoverOtherTargetsCheck_correct")
dup_start = data.index("theorem duplicatorOtherTargetsCheck_left0")
dup_end = data.index("theorem duplicatorOtherTargetsCheck_correct")
imports = []
for i in range(26):
    part = cross.with_name(f"{cross.stem}Row{i}.lean")
    start = data.index(f"{row}{i} :")
    end = data.index(f"{row}{i+1} :") if i < 25 else stop
    proof = data[start:end].replace(
        "fin_cases second <;> decide +kernel",
        "fin_cases second <;> as_aux_lemma => decide +kernel",
    )
    write_utf8(part, data[:first] + proof + "end LeanTrominoes.PeriodicEightOccurrenceSplit\n")
    imports.append("import " + ".".join(part.relative_to(dest).with_suffix("").parts))
header = data[:first].replace("/-! Kernel", "\n".join(imports) + "\n\n/-! Kernel")
write_utf8(
    cross,
    header + data[stop:dup_start]
    + split_clause_pairs(data[dup_start:dup_end], "OtherTargetsCheck")
    + data[dup_end:],
)

same = fan.with_name("RetainedAngularFanDirectSourceSameTargetCertificates")
for group in range(8):
    part = same / f"Group{group}.lean"
    data = read_utf8(part).replace("set_option maxRecDepth", "set_option Elab.async false\nset_option maxRecDepth")
    write_utf8(part, split_clause_pairs(data, "SameTargetCheck"))

override = {
    "version": manifest["version"],
    "packages": [{
        "name": package["name"], "type": "path", "dir": str(dest.resolve()),
        "scope": "", "inherited": False, "configFile": "lakefile.toml",
        "manifestFile": "lake-manifest.json",
    }],
}
write_utf8(Path(".lake/straight/packages.json"), json.dumps(override, indent=2) + "\n")
