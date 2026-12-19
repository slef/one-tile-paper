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

# Enumerate variable fan directions by count and first direction. The
# generic equality below covers every function from the three slots.
outer = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonVariableOuterFans.lean")
data = outer.read_text()
helper = """set_option Elab.async false

private def directionsOf (a b c : AxisDirection) : VariableSiteSlot → AxisDirection
  | .first => a
  | .second => b
  | .third => c

private theorem slot_cases (d : VariableSiteSlot → AxisDirection) :
    ∃ a b c, d = directionsOf a b c :=
  ⟨d .first, d .second, d .third, by funext s; cases s <;> rfl⟩

"""
split = """  rcases data with ⟨n,d⟩
  obtain ⟨a,b,c,rfl⟩ := slot_cases d
  have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn with rfl | rfl | rfl <;> cases a <;> decide +kernel +revert"""
start = data.index("/-- Every listed cyclic direction family")
body = data[start:].replace("  decide +kernel +revert", "  -- split fan")
body = body.replace("  decide +kernel", "  intro data\n  -- split fan")
outer.write_text(data[:start] + helper + body.replace("  -- split fan", split))

# The clause ends use a Boolean instead of a slot count and have the
# same three-way indexing, named top, left and right.
clause = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonClauseOuterFans.lean")
data = clause.read_text()
helper = (helper.replace("VariableSiteSlot", "X3CClauseTerminalGroup")
          .replace(".first", ".top").replace(".second", ".left").replace(".third", ".right"))
start = data.index("/-- Active clause groups correspond")
clause.write_text(data[:start] + helper + data[start:].replace("  decide +kernel", """  rintro ⟨right,d⟩
  obtain ⟨a,b,c,rfl⟩ := slot_cases d
  cases right <;> cases a <;> decide +kernel +revert"""))

# Check the interactions between the gates and all 28 templates one
# template at a time. The final goal checks the entire remaining list.
coordinated = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonVariableCoordinatedFans.lean")
data = coordinated.read_text()
start = data.index("private theorem localOuterAvoid_check")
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
stop = data.index("private theorem joinedLocalOuterSimple_check")
endpoint_checks = data[start:stop].replace("private theorem", "set_option maxHeartbeats 0 in\nprivate theorem")
endpoint_checks = endpoint_checks.replace("  decide +kernel", """  iterate 28
    refine check_one ?_ ?_
    · rw [finiteAll_eq_true]
      intro localSlot
      cases localSlot <;> rw [finiteAll_eq_true] <;> intro outerSlot <;>
        cases outerSlot <;> decide +kernel
  decide +kernel""")
join_checks = data[stop:].replace("  decide +kernel", """  iterate 28
    refine check_one ?_ ?_
    · decide +kernel
  decide +kernel""")
coordinated.write_text(data[:start] + helper + endpoint_checks + join_checks)

stub = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonSourceClauseCoreStubSeparation.lean")
data = stub.read_text()
start = data.index("private def firstTailContactCheck")
stub.write_text(data[:start] + helper + "set_option maxHeartbeats 0\nset_option maxRecDepth 10000\n" +
                data[start:].replace("    decide +kernel", """    iterate 28
      refine check_one ?_ ?_
      · as_aux_lemma => decide +kernel
    decide +kernel"""))

# Two neighboring outer fans have 28 x 28 template pairs. Leave the
# slots, colors and offsets for the kernel after choosing the pair.
for suffix in ["AdjacentVariableOuterFans", "AdjacentVariableFans", "AdjacentClauseFans",
               "VariableFanMacrocellSeparation"]:
    part = ribbon.with_name(f"PeriodicPlanarOneInThreeToThreeDMRibbon{suffix}.lean")
    data = part.read_text().replace("set_option maxHeartbeats 2000000", "set_option maxHeartbeats 0")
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
    part.write_text(data)

# At the variable core, separate counts and triples. For checks over a
# function on three slots, enumerate the three values by extensionality.
site = ribbon.with_name("PeriodicPlanarOneInThreeToThreeDMRibbonVariableCoreLocalGates.lean")
data = site.read_text().replace("set_option maxHeartbeats 2000000", "set_option maxHeartbeats 0\nset_option Elab.async false")
data = data.replace("import LeanTrominoes.", "import Mathlib.Tactic.FinCases\nimport LeanTrominoes.", 1)
site.write_text(data.replace("\n  decide +kernel\n", """
  rw [finiteAll_eq_true]
  intro count
  rw [finiteAll_eq_true]
  intro tripleOrSlot
  fin_cases count <;> fin_cases tripleOrSlot <;> as_aux_lemma => decide +kernel
"""))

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
    data = part.read_text().replace("import LeanTrominoes.", "import Mathlib.Tactic.FinCases\nimport LeanTrominoes.", 1)
    start = data.index("/--")
    data = data[:start] + kind_helper + data[start:]
    for limit in [2000000, 2500000]:
        data = data.replace(f"set_option maxHeartbeats {limit}", "set_option maxHeartbeats 0\nset_option Elab.async false")
    for indent in ["  ", "    "]:
        data = data.replace("\n" + indent + "decide +kernel\n",
                            "\n" + indent + check_kind.replace("\n  ", "\n" + indent) + "\n")
    part.write_text(data)

# The final Wang-to-orientation reduction only uses two definitions
# from GadgetReductionComputability. Extract them verbatim and leave out
# the *subsequent* corollary for periodic regions without a prefill.
lib = dest / "LeanTrominoes"
gadget = lib / "Tiling/Tromino/Gadgets/GadgetReductionComputability.lean"
data = gadget.read_text()
interface = data[data.index("/-! ## Complexity-theoretic reduction interface"):
                 data.index("/-- On normalized inputs")]
gadget.with_name("NormalizedInput.lean").write_text(
    data[:data.index("import ")]
    + """import LeanTrominoes.Graphs.Drawings.Orthogonal.OrthogonalDrawing
import LeanWang.CoRE

namespace LeanTrominoes.Gadget

""" + interface + "end LeanTrominoes.Gadget\n"
)
normal = lib / "Graphs/Orientation/Normalization/PeriodicThreeDMNormalizationReduction.lean"
normal.write_text(normal.read_text().replace(
    "import LeanTrominoes.Tiling.Tromino.Gadgets.GadgetReductionComputability",
    "import LeanTrominoes.Tiling.Tromino.Gadgets.NormalizedInput\nimport LeanWang.Final",
))
wang = lib / "ThreeDM/PeriodicWangPlanarThreeDMReduction.lean"
data = wang.read_text()
wang.write_text(data[:data.index("/-- The completed source reduction")]
                + data[data.index("end PeriodicWangPlanarThreeDMReduction"):])

# Check each pair in a separate kernel declaration. A separate module
# per first clause lets Lake keep the completed rows across retries.
def split_clause_pairs(source, check):
    crossover = "crossover" + check
    duplicator = "duplicator" + check
    count = source.count("theorem " + crossover + "_")
    if source.count("  decide +kernel") != count + source.count("theorem " + duplicator + "_"):
        raise ValueError(f"Unexpected {check} clause checks")
    return source.replace("  decide +kernel", f"""  rw [{crossover}, finiteAll_eq_true]
  intro second
  fin_cases second <;> as_aux_lemma => decide +kernel""", count).replace(
        "\n  decide +kernel", f"""
  rw [{duplicator}, finiteAll_eq_true]
  intro arm
  cases arm <;> rw [finiteAll_eq_true] <;> intro second
  all_goals fin_cases second <;> as_aux_lemma => decide +kernel""")


cross = fan.with_name("RetainedAngularFanDirectSourceCrossClauseCertificates.lean")
data = cross.read_text().replace("set_option maxRecDepth", "set_option Elab.async false\nset_option maxRecDepth")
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
    proof = split_clause_pairs(data[start:end], "OtherTargetsCheck")
    part.write_text(data[:first] + proof + "end LeanTrominoes.PeriodicEightOccurrenceSplit\n")
    imports.append("import " + ".".join(part.relative_to(dest).with_suffix("").parts))
header = data[:first].replace("/-! Kernel", "\n".join(imports) + "\n\n/-! Kernel")
cross.write_text(header + data[stop:dup_start]
                 + split_clause_pairs(data[dup_start:dup_end], "OtherTargetsCheck") + data[dup_end:])

same = fan.with_name("RetainedAngularFanDirectSourceSameTargetCertificates")
for group in range(8):
    part = same / f"Group{group}.lean"
    data = part.read_text().replace("set_option maxRecDepth", "set_option Elab.async false\nset_option maxRecDepth")
    part.write_text(split_clause_pairs(data, "SameTargetCheck"))

override = {
    "version": manifest["version"],
    "packages": [{
        "name": package["name"], "type": "path", "dir": str(dest.resolve()),
        "scope": "", "inherited": False, "configFile": "lakefile.toml",
        "manifestFile": "lake-manifest.json",
    }],
}
# The Robinson substitution check factors over the 104 parent tiles.
wang_package = next(p for p in manifest["packages"] if p["name"] == "lean_wang")
wang_dir = Path(".lake/straight") / wang_package["rev"]
wang_dir.mkdir(parents=True, exist_ok=True)
archive = subprocess.check_output([
    "git", "-C", Path(manifest["packagesDir"]) / "lean_wang", "archive", wang_package["rev"],
    "LeanWang", "LeanWang.lean", "lakefile.toml", "lake-manifest.json", "lean-toolchain",
])
subprocess.run(["tar", "-x", "-C", wang_dir], input=archive, check=True)
boards = wang_dir / "LeanWang/Robinson/Closed104/PlaneRedBoards.lean"
data = boards.read_text().replace("import LeanWang.Robinson", "import Mathlib.Tactic.FinCases\nimport LeanWang.Robinson")
if data.count("  decide +kernel") != 1:
    raise ValueError("Unexpected depth-two check")
boards.write_text(data.replace("  decide +kernel", """  intro parent
  fin_cases parent <;> decide +kernel"""))
# Check the decoder one parent at a time. A left inverse proves
# injectivity and hence distinctness of the quarter tiles.
quarters = boards.with_name("Quarters.lean")
data = quarters.read_text().replace(
    "import LeanWang.Robinson.Closed104.PlaneRedBoards",
    "import Mathlib.Data.List.Nodup\nimport LeanWang.Robinson.Closed104.PlaneRedBoards",
)
nodup = data.index("set_option maxRecDepth 20000 in")
length = data.index("@[simp]\ntheorem tileSet_length")
distinct = data.index("/- Both the corrected parent")
decoder = data.index("def candidates ")
finish = data.index("@[simp]\ntheorem decode_quarterTile")
quarters.write_text(
    data[:nodup] + data[length:distinct]
    + data[decoder:finish].replace("  decide +kernel", """  rintro ⟨parent, q⟩
  fin_cases parent <;> revert q <;> decide +kernel""")
    + data[distinct:decoder].replace("  decide +kernel", """  intro left right same
  exact (allDecodeCorrect left).symm.trans ((congrArg decode same).trans (allDecodeCorrect right))""")
    + data[nodup:length].replace("  decide +kernel", """  have h : all.Nodup :=
    (List.nodup_finRange 104).product (show Quadrant.all.Nodup by decide)
  exact h.map quarterTile_injective""")
    + data[finish:]
)
override["packages"].append({
    "name": "lean_wang", "type": "path", "dir": str(wang_dir.resolve()),
    "scope": "", "inherited": True, "configFile": "lakefile.toml",
    "manifestFile": "lake-manifest.json",
})
Path(".lake/straight/packages.json").write_text(json.dumps(override, indent=2) + "\n")
