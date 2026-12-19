"""Prepare a memory-saving Lake package override for the I-tromino proof.

Run from the root after fetching the pinned dependencies. The normal
checkout stays untouched. Lake recompiles all affected declarations.
"""

import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
package = next(p for p in manifest["packages"] if p["name"] == "lean_trominoes")
src = Path(manifest["packagesDir"]) / package["name"]
dest = Path(".lake/straight") / package["rev"]
dest.mkdir(parents=True, exist_ok=True)
archive = subprocess.check_output([
    "git", "-C", src, "archive", package["rev"],
    "LeanTrominoes", "LeanTrominoes.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
])
subprocess.run(["tar", "-x", "-C", dest], input=archive, check=True)

completion = dest / "LeanTrominoes/Tiling/Completion"
# The prescribed placements have strictly increasing offsets. Check adjacent
# pairs in the kernel, then use transitivity and List.Nodup.of_map.
dup = completion / "CompletionIGuardedDupData.lean"
data = dup.read_text()
old = "(↑prefillList : Multiset (Placement Unit)),by decide +kernel"
new = """(↑prefillList : Multiset (Placement Unit)),by
  exact List.Nodup.of_map Placement.offset
    (CompletionCellOrder.nodup (prefillList.map Placement.offset) (by decide +kernel))"""
if data.count(old) != 1:
    raise ValueError("Unexpected prefillSet definition")
dup.write_text(data.replace(old, new))

# Reuse the upstream sorted-merge proofs from the large clause gadget
# for each of the four smaller boundary gadgets. Their data, statements
# and exclusion certificates stay unchanged.
template = (completion / "CompletionIGuardedTftsat.lean").read_text()
for gadget, atom in [
    ("Eq", "equal"), ("Neg", "negate"),
    ("PlugTop", "plugTop"), ("PlugBot", "plugBottom"),
]:
    path = completion / f"CompletionIGuarded{gadget}Boundary.lean"
    source = path.read_text().replace(
        "noncomputable section",
        "import LeanTrominoes.Tiling.Completion.CompletionIRegionPartition\n"
        "noncomputable section",
    )
    for before, after, replacement in [
        ("fixed_eq", "residual_eq", "prefill_list_eq"),
        ("prefill_checked", "outside_disjoint", "prefill_checked"),
        ("solutions_checked", "rejections_checked", "solutions_merge"),
    ]:
        start = source.index("theorem " + before)
        stop = source.index("theorem " + after)
        proof = template[template.index("theorem " + replacement):template.index("theorem " + after)]
        source = source[:start] + proof.replace("IBricks.Atom.clause", "IBricks.Atom." + atom) + source[stop:]
    # As in the clause proof, let the kernel check a bounded prefix at
    # a time. check_of_prefix preserves all child indices in the suffix.
    count = (completion / f"CompletionIGuarded{gadget}BoundaryData.lean").read_text().count(
        "noncomputable def exclusion"
    )
    old_check = "TrominoFiniteListExclusion.check pattern.tromino certificate = true := by"
    source = source.replace(
        "noncomputable section",
        "import LeanTrominoes.Tiling.Tromino.TrominoFiniteListExclusionChunks\n"
        "noncomputable section",
    )
    source = source.replace(
        old_check + " decide +kernel",
        old_check + f"""
  iterate {(count - 1) // 12}
    apply TrominoFiniteListExclusion.check_of_prefix _ 12
    · decide +kernel
  decide +kernel""",
    )
    path.write_text(source)

# The first nodes carry the longest cell lists. Split the largest
# 16-node checks into pairs, without changing any prefix statement.
(completion / "Prefix.lean").write_text(Path("scripts/Prefix.lean").read_text())
split = "".join(
    f"  apply TrominoFiniteListExclusion.prefix_pair 2 {remaining}\n"
    "  · decide +kernel\n"
    for remaining in range(14, 0, -2)
)
for name in ["Dup", "Tftsat"]:
    for part in range(5):
        path = completion / f"CompletionIGuarded{name}Certificate/Part{part}.lean"
        source = path.read_text().replace(
            "noncomputable section",
            "import LeanTrominoes.Tiling.Completion.Prefix\n\nnoncomputable section",
        )
        path.write_text(source.replace(":= by decide +kernel", ":= by\n" + split + "  decide +kernel"))

# Prove the original wiring theorem in groups of nodes. Splitting a
# universal check does not change the circuit used by any lookup.
(completion / "Wiring.lean").write_text(Path("scripts/Wiring.lean").read_text())
wiring = completion / "CompletionCircuitWiring.lean"
proof = ["  cases kind with"]
for kind in [
    "blank", "horizontal", "vertical", "northwest", "southeast",
    "northeast", "southwest", "copy", "exactone",
]:
    data = completion / f"CompletionCircuit{kind.capitalize()}Data.lean"
    length = data.read_text().count("    ⟨(")
    proof.append(f"  | {kind} =>")
    proof.append("    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩")
    proof.extend(["    · decide +kernel"] * 3)
    for prep, size in [("", 32), ("apply Circuit.check_indices", 16),
                       ("unfold Circuit.SeamCheck", 8)]:
        proof.append(f"    · {prep}".rstrip())
        if length > size:
            proof.append(f"      iterate {(length - 1) // size}")
            proof.append(f"        refine Circuit.check_parts {size} ?_ ?_")
            proof.append("        · decide +kernel")
        proof.append("      decide +kernel")
    proof.append("    · decide +kernel")
wiring.write_text(wiring.read_text().replace(
    "noncomputable section",
    "import LeanTrominoes.Tiling.Completion.Wiring\n\nnoncomputable section",
).replace("  cases kind <;> decide +kernel", "\n".join(proof)))

# The I compiler uses the Boolean network, port coordinates and seam
# equations. Exclude the unrelated geometric realization by L trominoes.
# All retained definitions and proofs are copied verbatim.
network = completion / "CompletionSquareNetwork.lean"
text = network.read_text().replace(
    "import LeanTrominoes.Tiling.Completion.CompletionLBrickEquivalence",
    "import LeanTrominoes.Tiling.Completion.CompletionLBrickLogic",
)
network.write_text(
    text[:text.index("def AllBrickSeams ")]
    + text[text.index("def SquareNetwork "):text.index("/-- Relabeling ")]
    + text[text.index("end LeanTrominoes.CompletionPattern.LBricks"):]
)

# The 10,368 adjacent-route combinations share the same Boolean check.
# Enumerate the offset and first turn separately to bound kernel memory.
ribbon = dest / "LeanTrominoes/ThreeDM/Reduction/FromSAT/PeriodicPlanarOneInThreeToThreeDMRibbonMacrocellBounds.lean"
data = ribbon.read_text()
goal = "allOriginAdjacentRibbonMacrocellRoutesAvoid = true := by"
if data.count(goal + "\n  decide +kernel") != 1:
    raise ValueError("Unexpected adjacent-route check")
ribbon.write_text(data.replace(goal + "\n  decide +kernel", goal + """
  rw [allOriginAdjacentRibbonMacrocellRoutesAvoid, List.all_eq_true]
  intro offset mem
  simp only [adjacentRibbonMacrocellOffsets, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    rw [List.all_eq_true]
    intro turn ht
    simp only [legalRibbonTurns, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals decide +kernel"""))

# Check cached envelope tables one entry at a time. Comparing the tails
# at the end also covers any rows or columns beyond the first three.
fan = dest / "LeanTrominoes/SAT/Planar/OccurrenceSplit/AngularFan/Direct/RetainedAngularFanDirectSourceTailSeparation.lean"
data = fan.read_text()
start = data.index("private theorem envelopeTable_case0")
stop = data.index("private theorem cachedEnvelopeTable_eq_computed")
helper = """set_option Elab.async false

private theorem compare_entries {α : Type} [Inhabited α] {xs ys : List α}
    (empty : xs = [] ↔ ys = [])
    (head : xs.headD default = ys.headD default)
    (tail : xs.tail = ys.tail) : xs = ys := by
  cases xs <;> cases ys <;> simp_all

"""
tables = data[start:stop].replace("  decide +kernel", """  iterate 3
    refine compare_entries ?_ ?_ ?_
    · decide +kernel
    · iterate 3
        refine compare_entries ?_ ?_ ?_
        · decide +kernel
        · decide +kernel
      decide +kernel
  decide +kernel""")
fan.write_text(data[:start] + helper + tables + data[stop:])

# Prove both angular bounds for each direct clause separately.
bounds = fan.with_name("RetainedAngularFanDirectSourceEscapeAngularBounds.lean")
data = bounds.read_text()
if data.count("  decide +kernel") != 2:
    raise ValueError("Unexpected direct angular checks")
bounds.write_text(data.replace("  decide +kernel", """  intro kind
  cases kind with
  | crossover i => fin_cases i <;> decide +kernel
  | duplicator arm i => cases arm <;> fin_cases i <;> decide +kernel
  | routedClause => decide +kernel"""))

override = {
    "version": manifest["version"],
    "packages": [{
        "name": package["name"], "type": "path", "dir": str(dest.resolve()),
        "scope": "", "inherited": False, "configFile": "lakefile.toml",
        "manifestFile": "lake-manifest.json",
    }],
}
Path(".lake/straight/packages.json").write_text(json.dumps(override, indent=2) + "\n")
