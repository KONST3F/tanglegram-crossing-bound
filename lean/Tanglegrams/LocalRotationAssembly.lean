import Tanglegrams.KuratowskiProof
import Tanglegrams.LocalCladeGrafts

namespace Tanglegrams

namespace Tanglegram

variable (T : Tanglegram)

abbrev LocalChild (C : Finset Nat) := {D : Finset Nat // D ∈ T.localChildren C}

/-- Choose the word of the unique child represented by a given port. -/
noncomputable def wordAtPort (C : Finset Nat) (words : T.LocalChild C → List Nat) (p : Nat) : List Nat :=
  if h : ∃ D : T.LocalChild C, Tanglegram.portRepresentative D.val = p then words (Classical.choose h) else []

theorem wordAtPort_representative {C : Finset Nat} (words : T.LocalChild C → List Nat) (D : T.LocalChild C) :
    T.wordAtPort C words (portRepresentative D.val) = words D := by
  classical
  let witness : ∃ E : T.LocalChild C, portRepresentative E.val = portRepresentative D.val := ⟨D, rfl⟩
  rw [wordAtPort, dite_eq_left witness]
  congr 1
  exact Subtype.ext (localPort_representatives_injective (Classical.choose witness).property D.property
    (Classical.choose_spec witness))

/-- Assemble the chosen local words recursively over the common clades. -/
noncomputable def assembledOrder (selected : Finset Nat → List Nat) (C : Finset Nat) : List Nat :=
  if 1 < C.card then (selected C).flatMap (T.wordAtPort C (fun D => assembledOrder selected D.val)) else C.toList
termination_by C.card
decreasing_by exact Finset.card_lt_card (mem_localChildren.mp D.property).2.1

theorem assembledOrder_eq_flatMap (selected : Finset Nat → List Nat) {C : Finset Nat} (large : 1 < C.card) :
    T.assembledOrder selected C = (selected C).flatMap (T.wordAtPort C (fun D => T.assembledOrder selected D.val)) := by
  rw [assembledOrder, ite_eq_left large]

private theorem projected_partition {side q : PlaneTree} {C : Finset Nat}
    (fromLeftOrRight : side = T.left ∨ side = T.right) (hC : C ∈ T.commonClades)
    (large : 1 < C.card) (hpr : side.prune C = some q) : q.CladePartition (T.localChildren C) := by
  have cladeOfSide {D : Finset Nat} (hD : D ∈ T.commonClades) : D ∈ side.clades := by
    rcases fromLeftOrRight with rfl | rfl
    · exact (Finset.mem_inter.mp hD).1
    · exact (Finset.mem_inter.mp hD).2
  have labels : q.leafLabels = C := (PlaneTree.leafLabels_prune_some hpr).trans
    (Finset.inter_eq_right.mpr (PlaneTree.subset_leafOrder_of_mem_clades (cladeOfSide hC)))
  refine ⟨?_, fun D d E e ne => localChildren_disjoint d e ne, ?_⟩
  · intro D d
    obtain ⟨common, proper, _⟩ := mem_localChildren.mp d
    apply (PlaneTree.mem_clades_prune_iff hpr).mpr
    have hD := cladeOfSide common
    exact ⟨D, hD, (Finset.inter_eq_left.mpr proper.le).symm, PlaneTree.nonempty_of_mem_clades hD⟩
  · intro a ha
    rw [labels] at ha
    exact localChildren_cover hC large ha

private theorem assemble_on_side (selected : Finset Nat → List Nat) {C : Finset Nat}
    (hC : C ∈ T.commonClades) (large : 1 < C.card) {t : PlaneTree}
    (side : t = T.left ∨ t = T.right) (unique : t.leafOrder.Nodup)
    (ordered : selected C ∈ t.restrictedFrontiers (T.localPorts C))
    (children : ∀ D ∈ T.localChildren C, T.assembledOrder selected D ∈ t.restrictedFrontiers D) :
    T.assembledOrder selected C ∈ t.restrictedFrontiers C := by
  have clade : C ∈ t.clades := by
    rcases side with rfl | rfl
    · exact (Finset.mem_inter.mp hC).1
    · exact (Finset.mem_inter.mp hC).2
  have inside := PlaneTree.subset_leafOrder_of_mem_clades clade
  have nonempty := PlaneTree.nonempty_of_mem_clades clade
  obtain ⟨q, into⟩ := PlaneTree.exists_prune_of_nonempty_subset inside nonempty
  have labels : q.leafLabels = C := (PlaneTree.leafLabels_prune_some into).trans (Finset.inter_eq_right.mpr inside)
  have pInside : T.localPorts C ⊆ q.leafLabels := labels.symm ▸ Tanglegram.localPorts_subset
  obtain ⟨projected, quotient⟩ := PlaneTree.exists_prune_of_nonempty_subset pInside (localPorts_nonempty hC large)
  have qFront : selected C ∈ projected.frontiers := by
    rw [← PlaneTree.restrictedFrontiers_prune_subset into Tanglegram.localPorts_subset,
      PlaneTree.restrictedFrontiers_eq_prune, quotient] at ordered
    exact ordered
  rw [PlaneTree.restrictedFrontiers_eq_prune, into]
  change T.assembledOrder selected C ∈ q.frontiers
  rw [T.assembledOrder_eq_flatMap selected large]
  apply PlaneTree.graft_frontiers_of_partition (PlaneTree.prune_leafOrder_nodup into unique)
    (T.projected_partition side hC large into) quotient _ qFront
  intro D hD s hs
  rw [T.wordAtPort_representative (fun E => T.assembledOrder selected E.val) ⟨D, hD⟩]
  have h := children D hD
  rw [← PlaneTree.restrictedFrontiers_prune_subset into (mem_localChildren.mp hD).2.1.le,
    PlaneTree.restrictedFrontiers_eq_prune, hs] at h
  exact h

/-- Independently chosen local common frontiers can all be assembled. The
result is admissible on each actual protected subtree of either side. -/
theorem assembledOrder_mem_restrictions (selected : Finset Nat → List Nat)
    (valid : ∀ C ∈ T.commonClades, 1 < C.card →
      selected C ∈ T.left.restrictedFrontiers (T.localPorts C) ∧
      selected C ∈ T.right.restrictedFrontiers (T.localPorts C))
    {C : Finset Nat} (hC : C ∈ T.commonClades) :
    T.assembledOrder selected C ∈ T.left.restrictedFrontiers C ∧
      T.assembledOrder selected C ∈ T.right.restrictedFrontiers C := by
  by_cases large : 1 < C.card
  · exact ⟨T.assemble_on_side selected hC large (Or.inl rfl) T.leftNodup (valid C hC large).1
        (fun D hD => (assembledOrder_mem_restrictions selected valid (mem_localChildren.mp hD).1).1),
      T.assemble_on_side selected hC large (Or.inr rfl) T.rightNodup (valid C hC large).2
        (fun D hD => (assembledOrder_mem_restrictions selected valid (mem_localChildren.mp hD).1).2)⟩
  · have both := Finset.mem_inter.mp hC
    have nonempty := PlaneTree.nonempty_of_mem_clades both.1
    have size : C.card = 1 := Nat.le_antisymm (Nat.le_of_not_gt large) (Finset.card_pos.mpr nonempty)
    obtain ⟨a, eq⟩ := Finset.card_eq_one.mp size
    have assembled : T.assembledOrder selected C = [a] := by simp [assembledOrder, large, eq]
    rw [assembled]
    have singleton {t : PlaneTree} (unique : t.leafOrder.Nodup) (inside : C ⊆ t.leafLabels) :
        [a] ∈ t.restrictedFrontiers C := by
      have fallback := Finset.mem_image_of_mem (fun l : List Nat => l.filter (fun x => decide (x ∈ C)))
        t.leafOrder_mem_frontiers
      have eqSingleton := PlaneTree.eq_singleton_of_restrictedFrontiers_inter unique
        ((Finset.inter_eq_right.mpr inside).trans eq) fallback
      exact eqSingleton ▸ fallback
    exact ⟨singleton T.leftNodup (PlaneTree.subset_leafOrder_of_mem_clades both.1),
      singleton T.rightNodup (PlaneTree.subset_leafOrder_of_mem_clades both.2)⟩
termination_by C.card
decreasing_by all_goals exact Finset.card_lt_card (mem_localChildren.mp hD).2.1

theorem assembledOrder_common (selected : Finset Nat → List Nat)
    (valid : ∀ C ∈ T.commonClades, 1 < C.card →
      selected C ∈ T.left.restrictedFrontiers (T.localPorts C) ∧
      selected C ∈ T.right.restrictedFrontiers (T.localPorts C)) :
    T.assembledOrder selected T.labels ∈ T.left.frontiers ∩ T.right.frontiers := by
  obtain ⟨hl, hr⟩ := T.assembledOrder_mem_restrictions selected valid T.labels_mem_commonClades
  rw [PlaneTree.restrictedFrontiers_eq_frontiers_of_covers (show T.left.leafLabels ⊆ T.labels from Finset.Subset.rfl)] at hl
  have right : T.right.leafLabels ⊆ T.labels := by
    change T.right.leafOrder.toFinset ⊆ T.left.leafOrder.toFinset
    rw [T.sameLabels]
  rw [PlaneTree.restrictedFrontiers_eq_frontiers_of_covers right] at hr
  exact Finset.mem_inter.mpr ⟨hl, hr⟩

end Tanglegram
end Tanglegrams
