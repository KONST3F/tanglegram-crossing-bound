import Tanglegrams
import Lean.Util.CollectAxioms

namespace Tanglegrams.Verification

private def left : PlaneTree :=
  .fork (.fork (.leaf 0) (.leaf 1)) (.fork (.leaf 2) (.leaf 3))

private def right : PlaneTree :=
  .fork (.fork (.leaf 0) (.leaf 2)) (.fork (.leaf 1) (.leaf 3))

private def test : Tanglegram where
  left := left
  right := right
  leftNodup := by decide
  rightNodup := by decide
  sameLabels := by decide

set_option maxRecDepth 8192 in
example : test.badQuartets.card = 1 := by decide

set_option maxRecDepth 8192 in
example : test.crossingNumber = 1 := by decide
example : test.left.restrictedFrontiers {0, 3} = test.right.restrictedFrontiers {0, 3} := by decide

example (T : Tanglegram) : T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2 := quadraticBound T

example : ∃ B : Nat → Nat, ∀ T : Tanglegram, T.crossingNumber ≤ B T.badQuartets.card :=
  boundedByBadQuartets

#print axioms Tanglegram.mem_badQuartets
#print axioms Tanglegram.crossingNumber_le_choose_bad
#print axioms PlaneTree.restrictedFrontiers_eq_prune
#print axioms PlaneTree.reroot_restriction_nonempty
#print axioms Tanglegram.planarOn_of_card_inter_dirty_le_three
#print axioms Tanglegram.quartetCompatible_of_clean
#print axioms ProtectedTree.fixed_order_all_bush_sides
#print axioms ProtectedTree.bush_exists_after_projection
#print axioms ProtectedPair.graph_projection
#print axioms Gaps.exists_shortest_obstructing_path
#print axioms Gaps.interior_pairs_of_shortest_path
#print axioms Tanglegram.common_frontiers_eq_or_reverse
#print axioms SplitAssembly.exists_orientation_of_projections
#print axioms Tanglegram.cleanLayout_of_equal_bush_gaps
#print axioms ProtectedPair.cleanLayout_from_common_order_and_gaps
#print axioms Tanglegram.crossingNumber_le_choose_bad_of_at_most_one_clean
#print axioms boundedByBadQuartets_of_splitGeometry
#print axioms quartetCriterion_of_singleton_root_case
#print axioms quartetCriterion
#print axioms ProtectedPair.irreducible_agreement
#print axioms Tanglegram.agreementOn_two_clean
#print axioms Tanglegram.crossingNumber_le_choose_bad_of_at_most_two_clean
#print axioms Tanglegram.crossingNumber_le_choose_bad_of_irreducible_protection
#print axioms Tanglegram.RootChange.clean_in_result
#print axioms ProtectedPair.graph_reroot
#print axioms ProtectedTree.reroot_attachment_away_side
#print axioms PortAngles.gap_eq_of_two_incident_ports
#print axioms PortAngles.crossesAt_reverse_iff
#print axioms Tanglegram.private_local_angle_unique
#print axioms Tanglegram.assembledOrder_common
#print axioms Tanglegram.assembledOrder_filter_common
#print axioms ProtectedPair.component_positions_lie_on_path
#print axioms ProtectedPair.assignment_of_coherent_split_paths
#print axioms ProtectedPair.agreement_from_assembled_routes
#print axioms ProtectedPair.projected_component_incident_directions
#print axioms ProtectedPair.local_component_corner
#print axioms ProtectedPair.clean_component_positions_lie_on_path
#print axioms ProtectedPair.clean_component_has_split_path
#print axioms ProtectedPair.assignment_of_contour_separations
#print axioms SplitAssembly.conflictProjection_of_two_clean
#print axioms boundedByBadQuartets_of_reducible_splitGeometry
#print axioms boundedByBadQuartets_of_reducible_geometry
#print axioms ProtectedPair.reference_routes_project_conflict
#print axioms Tanglegram.cleanLayout
#print axioms quadraticBound
#print axioms boundedByBadQuartets

open Lean Elab Command in
set_option maxHeartbeats 6000000 in
run_cmd do
  let env := (← getEnv).setExporting false
  let permitted := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut theorems : Nat := 0
  let mut definitions : Nat := 0
  for (name, info) in env.constants do
    if (`Tanglegrams).isPrefixOf (privateToUserName name) then
      match info with
      | .axiomInfo _ => throwError "Project axiom {name}"
      | .thmInfo _ => theorems := theorems + 1
      | .defnInfo _ | .opaqueInfo _ => definitions := definitions + 1
      | _ => continue
      for used in ← collectAxioms name do
        unless permitted.contains used do
          throwError "Unexpected axiom {used} in {name}"
  logInfo m!"Audited {theorems} theorems and {definitions} definitions. Only propext, Classical.choice and Quot.sound are permitted."

end Tanglegrams.Verification
