import Tanglegrams.KuratowskiReduction
import Tanglegrams.RerootRestriction
import Tanglegrams.SplitTree
import Mathlib.Data.List.Perm.Basic

namespace Tanglegrams

namespace PlaneTree

private theorem fromSpine_leafOrder (a : Nat) (spine : List PlaneTree) :
    (fromSpine a spine).leafOrder = spine.flatMap leafOrder ++ [a] := by
  induction spine with
  | nil => rfl
  | cons _ rest ih => simp [fromSpine, leafOrder, ih, List.append_assoc]

theorem HasSpine.reference_permutation {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) : (fromSpine a spine).leafOrder.Perm t.leafOrder :=
  mem_frontiers_perm (h.frontiers_eq.symm ▸ (fromSpine a spine).leafOrder_mem_frontiers)

theorem HasSpine.anchor_mem {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) : a ∈ t.leafOrder :=
  h.reference_permutation.mem_iff.mp (anchor_mem_fromSpine a spine)

private theorem HasSpine.reference_labels {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) : t.leafOrder.toFinset = (fromSpine a spine).leafOrder.toFinset :=
  List.toFinset_eq_of_perm _ _ h.reference_permutation.symm

private theorem HasSpine.clade_in_sibling {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) {C : Finset Nat} (clade : C ∈ t.clades) (outside : a ∉ C) :
    ∃ sibling ∈ spine, C ∈ sibling.clades := by
  induction h with
  | leaf a => simp [clades] at clade; simp [clade] at outside
  | @left left right a spine h ih =>
    rcases Finset.mem_insert.mp clade with rfl | inChild
    · exact (outside (List.mem_toFinset.mpr (List.mem_append_left _ h.anchor_mem))).elim
    · rcases Finset.mem_union.mp inChild with l | r
      · obtain ⟨sibling, hs, hc⟩ := ih l outside
        exact ⟨sibling, List.mem_cons_of_mem _ hs, hc⟩
      · exact ⟨right, List.mem_cons_self .., r⟩
  | @right left right a spine h ih =>
    rcases Finset.mem_insert.mp clade with rfl | inChild
    · exact (outside (List.mem_toFinset.mpr (List.mem_append_right _ h.anchor_mem))).elim
    · rcases Finset.mem_union.mp inChild with l | r
      · exact ⟨left, List.mem_cons_self .., l⟩
      · obtain ⟨sibling, hs, hc⟩ := ih r outside
        exact ⟨sibling, List.mem_cons_of_mem _ hs, hc⟩

private theorem clade_of_spine_sibling {spine : List PlaneTree} {sibling : PlaneTree}
    (a : Nat) (s : sibling ∈ spine) {C : Finset Nat} (c : C ∈ sibling.clades) :
    C ∈ (fromSpine a spine).clades := by
  induction spine with
  | nil => simp at s
  | cons head rest ih =>
    apply Finset.mem_insert_of_mem
    apply Finset.mem_union.mpr
    rcases List.mem_cons.mp s with rfl | inRest
    · exact Or.inl c
    · exact Or.inr (ih inRest)

/-- A physical clade on the side away from the new root remains a clade. -/
theorem HasSpine.reroot_preserves_clade {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (oldRoot : Nat) {C : Finset Nat}
    (clade : C ∈ t.clades) (outside : a ∉ C) : C ∈ (fromSpine oldRoot spine.reverse).clades := by
  obtain ⟨sibling, isSibling, hc⟩ := h.clade_in_sibling clade outside
  exact clade_of_spine_sibling oldRoot (List.mem_reverse.mpr isSibling) hc

private theorem flatmap_reroot_perm (spine : List PlaneTree) (oldRoot : Nat) :
    (fromSpine oldRoot spine.reverse).leafOrder.Perm (oldRoot :: spine.flatMap leafOrder) := by
  rw [fromSpine_leafOrder]
  have perm : (spine.reverse.flatMap leafOrder).Perm (spine.flatMap leafOrder) :=
    (List.reverse_perm spine).flatMap (fun x _ => List.Perm.refl x.leafOrder)
  exact (perm.append_right _).trans (List.perm_append_comm)

private theorem HasSpine.reference_nd {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (nd : t.leafOrder.Nodup) :
    (spine.flatMap leafOrder ++ [a]).Nodup := by
  rw [← fromSpine_leafOrder]
  exact h.reference_permutation.nodup_iff.mpr nd

theorem HasSpine.reroot_leafOrder_nodup {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (nd : t.leafOrder.Nodup) {oldRoot : Nat}
    (fresh : oldRoot ∉ t.leafOrder) : (fromSpine oldRoot spine.reverse).leafOrder.Nodup := by
  apply (flatmap_reroot_perm spine oldRoot).nodup_iff.mpr
  apply List.nodup_cons.mpr
  refine ⟨fun present => fresh (h.reference_permutation.mem_iff.mp ?_),
    (List.nodup_append.mp (h.reference_nd nd)).1⟩
  rw [fromSpine_leafOrder]
  exact List.mem_append_left _ present

theorem HasSpine.reroot_leafLabels {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (nd : t.leafOrder.Nodup) (oldRoot : Nat) :
    (fromSpine oldRoot spine.reverse).leafOrder.toFinset = insert oldRoot (t.leafOrder.toFinset.erase a) := by
  have noAnchor : a ∉ spine.flatMap leafOrder := fun ha =>
    (List.nodup_append.mp (h.reference_nd nd)).2.2 a ha a (List.mem_cons_self ..) rfl
  ext x
  have orig : x ∈ t.leafOrder ↔ x ∈ spine.flatMap leafOrder ∨ x = a := by
    rw [← h.reference_permutation.mem_iff, fromSpine_leafOrder, List.mem_append, List.mem_singleton]
  simp only [List.mem_toFinset, Finset.mem_insert, Finset.mem_erase, (flatmap_reroot_perm spine oldRoot).mem_iff,
    List.mem_cons, orig]
  by_cases eq : x = a
  · subst x
    simp only [noAnchor, or_false]
    exact ⟨Or.inl, fun hd => hd.elim id (fun other => (other.1 rfl).elim)⟩
  · simp only [eq, or_false]
    exact ⟨fun hd => hd.imp_right (fun hs => ⟨eq, hs⟩), fun hd => hd.imp_right And.right⟩

private theorem HasSpine.clade_at_anchor {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (nd : t.leafOrder.Nodup) {C : Finset Nat}
    (clade : C ∈ t.clades) (contains : a ∈ C) :
    ∃ outer inner, spine = outer ++ inner ∧ C = (fromSpine a inner).leafOrder.toFinset := by
  induction h with
  | leaf a =>
    have eq : C = {a} := by simpa [clades] using clade
    exact ⟨[], [], rfl, by simpa [fromSpine, leafOrder] using eq⟩
  | @left left right a spine h ih =>
    obtain ⟨lNd, _, disjoint⟩ := List.nodup_append.mp nd
    rcases Finset.mem_insert.mp clade with rfl | inChild
    · exact ⟨[], right :: spine, rfl, HasSpine.reference_labels (.left h)⟩
    · rcases Finset.mem_union.mp inChild with l | r
      · obtain ⟨outer, inner, eq, body⟩ := ih lNd l contains
        exact ⟨right :: outer, inner, congrArg (right :: ·) eq, body⟩
      · have here := List.mem_toFinset.mp (subset_leafOrder_of_mem_clades r contains)
        exact (disjoint a h.anchor_mem a here rfl).elim
  | @right left right a spine h ih =>
    obtain ⟨_, rNd, disjoint⟩ := List.nodup_append.mp nd
    rcases Finset.mem_insert.mp clade with rfl | inChild
    · exact ⟨[], left :: spine, rfl, HasSpine.reference_labels (.right h)⟩
    · rcases Finset.mem_union.mp inChild with l | r
      · have here := List.mem_toFinset.mp (subset_leafOrder_of_mem_clades l contains)
        exact (disjoint a here a h.anchor_mem rfl).elim
      · obtain ⟨outer, inner, eq, body⟩ := ih rNd r contains
        exact ⟨left :: outer, inner, congrArg (left :: ·) eq, body⟩

private theorem fromSpine_tail_is_clade (a : Nat) (outer inner : List PlaneTree) :
    (fromSpine a inner).leafOrder.toFinset ∈ (fromSpine a (outer ++ inner)).clades := by
  induction outer with
  | nil => exact (fromSpine a inner).leafOrder_mem_clades
  | cons head more ih =>
    exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr ih))

/-- Cutting inside a clade makes the opposite side into a clade, with the old
root as a new leaf on that side. Together with reroot_preserves_clade this
transports both sides of a protected split. -/
theorem HasSpine.reroot_complement_clade {t : PlaneTree} {a : Nat} {spine : List PlaneTree}
    (h : HasSpine t a spine) (nd : t.leafOrder.Nodup) (oldRoot : Nat) {C : Finset Nat}
    (clade : C ∈ t.clades) (contains : a ∈ C) :
    insert oldRoot (t.leafOrder.toFinset \ C) ∈ (fromSpine oldRoot spine.reverse).clades := by
  obtain ⟨outer, inner, split, shape⟩ := h.clade_at_anchor nd clade contains
  have perm : t.leafOrder.Perm (outer.flatMap leafOrder ++ (fromSpine a inner).leafOrder) := by
    have eq : (fromSpine a spine).leafOrder = outer.flatMap leafOrder ++ (fromSpine a inner).leafOrder := by
      simp [split, fromSpine_leafOrder, List.flatMap_append, List.append_assoc]
    simpa only [eq] using h.reference_permutation.symm
  have disjoint := (List.nodup_append.mp (perm.nodup_iff.mp nd)).2.2
  have before : (outer.flatMap leafOrder).toFinset = t.leafOrder.toFinset \ C := by
    ext x
    rw [Finset.mem_sdiff, List.mem_toFinset, List.mem_toFinset, perm.mem_iff, List.mem_append,
      shape, List.mem_toFinset]
    exact ⟨fun hx => ⟨Or.inl hx, fun ha => disjoint x hx x ha rfl⟩,
      fun hx => hx.1.resolve_right hx.2⟩
  have inNew := fromSpine_tail_is_clade oldRoot inner.reverse outer.reverse
  have after : (fromSpine oldRoot outer.reverse).leafOrder.toFinset =
      insert oldRoot (outer.flatMap leafOrder).toFinset := by
    rw [List.toFinset_eq_of_perm _ _ (flatmap_reroot_perm outer oldRoot), List.toFinset_cons]
  rw [after, before, ← List.reverse_append, ← split] at inNew
  exact inNew

end PlaneTree

namespace Tanglegram

/-- The two root-to-anchor spines used to move the cut of the same cyclic order. -/
structure RootChange (T : Tanglegram) (anchor oldRoot : Nat) where
  left : List PlaneTree
  right : List PlaneTree
  leftSpine : T.left.HasSpine anchor left
  rightSpine : T.right.HasSpine anchor right
  fresh : oldRoot ∉ T.labels

namespace RootChange

variable {T : Tanglegram} {anchor oldRoot : Nat} (changeRoot : T.RootChange anchor oldRoot)

def result : Tanglegram where
  left := PlaneTree.fromSpine oldRoot changeRoot.left.reverse
  right := PlaneTree.fromSpine oldRoot changeRoot.right.reverse
  leftNodup := changeRoot.leftSpine.reroot_leafOrder_nodup T.leftNodup
    (fun h => changeRoot.fresh (List.mem_toFinset.mpr h))
  rightNodup := changeRoot.rightSpine.reroot_leafOrder_nodup T.rightNodup
    (fun h => changeRoot.fresh (show oldRoot ∈ T.left.leafOrder.toFinset from
      T.sameLabels.symm ▸ List.mem_toFinset.mpr h))
  sameLabels := by rw [changeRoot.leftSpine.reroot_leafLabels T.leftNodup,
    changeRoot.rightSpine.reroot_leafLabels T.rightNodup, T.sameLabels]

theorem result_labels : changeRoot.result.labels = insert oldRoot (T.labels.erase anchor) :=
  changeRoot.leftSpine.reroot_leafLabels T.leftNodup oldRoot

include changeRoot in
theorem anchor_present : anchor ∈ T.labels := List.mem_toFinset.mpr changeRoot.leftSpine.anchor_mem

theorem anchor_absent : anchor ∉ changeRoot.result.labels := by
  have different : anchor ≠ oldRoot := fun eq => changeRoot.fresh (eq ▸ changeRoot.anchor_present)
  rw [changeRoot.result_labels]
  simp [different]

end RootChange

theorem exists_rootChange (T : Tanglegram) {anchor oldRoot : Nat}
    (present : anchor ∈ T.labels) (fresh : oldRoot ∉ T.labels) : Nonempty (T.RootChange anchor oldRoot) := by
  change anchor ∈ T.left.leafOrder.toFinset at present
  obtain ⟨left, hl⟩ := T.left.exists_hasSpine (List.mem_toFinset.mp present)
  obtain ⟨right, hr⟩ := T.right.exists_hasSpine (List.mem_toFinset.mp (T.sameLabels ▸ present))
  exact ⟨⟨left, right, hl, hr, fresh⟩⟩

private theorem filter_twice {S Q : Finset Nat} (sub : Q ⊆ S) (order : List Nat) :
    (order.filter (fun a => decide (a ∈ S))).filter (fun a => decide (a ∈ Q)) =
      order.filter (fun a => decide (a ∈ Q)) := by
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases ha : a ∈ Q
  · simp [ha, sub ha]
  · simp [ha]

theorem planarOn_mono (T : Tanglegram) {S Q : Finset Nat} (sub : Q ⊆ S) (planar : T.planarOn S) :
    T.planarOn Q := by
  obtain ⟨order, both⟩ := planar
  obtain ⟨left, hl, leq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).1
  obtain ⟨right, hr, req⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).2
  refine ⟨order.filter (fun a => decide (a ∈ Q)), Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · exact Finset.mem_image.mpr ⟨left, hl, by rw [← leq, filter_twice sub]⟩
  · exact Finset.mem_image.mpr ⟨right, hr, by rw [← req, filter_twice sub]⟩

namespace RootChange

variable {T : Tanglegram} {anchor oldRoot : Nat} (changeRoot : T.RootChange anchor oldRoot)

/-- A planar restriction before rerooting gives a planar restriction after
rerooting, even if the old root is omitted from the new retained set. -/
theorem planarOn_result {Q : Finset Nat} (sub : Q ⊆ changeRoot.result.labels)
    (planar : T.planarOn (insert anchor (Q.erase oldRoot))) : changeRoot.result.planarOn Q := by
  let S := insert anchor (Q.erase oldRoot)
  have oldPlanar : ((PlaneTree.fromSpine anchor changeRoot.left).restrictedFrontiers S ∩
      (PlaneTree.fromSpine anchor changeRoot.right).restrictedFrontiers S).Nonempty := by
    simpa only [planarOn, PlaneTree.restrictedFrontiers, ← changeRoot.leftSpine.frontiers_eq,
      ← changeRoot.rightSpine.frontiers_eq] using planar
  have leftPerm := changeRoot.leftSpine.reference_permutation
  have rightPerm := changeRoot.rightSpine.reference_permutation
  have newPlanar := PlaneTree.reroot_restriction_nonempty changeRoot.left changeRoot.right S
    (Finset.mem_insert_self _ _)
    (leftPerm.nodup_iff.mpr T.leftNodup) (rightPerm.nodup_iff.mpr T.rightNodup)
    (fun h => changeRoot.fresh (List.mem_toFinset.mpr (leftPerm.mem_iff.mp h)))
    (fun h => changeRoot.fresh (show oldRoot ∈ T.left.leafOrder.toFinset from
      T.sameLabels.symm ▸ List.mem_toFinset.mpr (rightPerm.mem_iff.mp h))) oldPlanar
  apply changeRoot.result.planarOn_mono _ newPlanar
  intro x hx
  by_cases old : x = oldRoot
  · exact Finset.mem_insert.mpr (Or.inl old)
  · have notAnchor : x ≠ anchor := fun eq => changeRoot.anchor_absent (eq ▸ sub hx)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨notAnchor,
      Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨old, hx⟩)⟩)

/-- Under the quartet criterion, cutting at a clean anchor preserves every
retained clean label, including the fresh label placed at the old root. -/
theorem clean_in_result (criterion : QuartetCriterion) (cleanAnchor : anchor ∉ T.dirtyLabels)
    {z : Nat} (clean : z ∉ T.dirtyLabels) : z ∉ changeRoot.result.dirtyLabels := by
  intro dirty
  obtain ⟨Q, bad, hz⟩ := Finset.mem_biUnion.mp dirty
  change z ∈ Q at hz
  obtain ⟨sub, four, notPlanar⟩ := (changeRoot.result.mem_badQuartets Q).mp bad
  apply notPlanar
  apply changeRoot.planarOn_result sub
  apply T.planarOn_of_card_inter_dirty_le_three criterion
  · intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact changeRoot.anchor_present
    · have h := sub (Finset.mem_erase.mp hx).2
      rw [changeRoot.result_labels] at h
      exact (Finset.mem_erase.mp ((Finset.mem_insert.mp h).resolve_left (Finset.mem_erase.mp hx).1)).2
  · have few : (insert anchor (Q.erase oldRoot) ∩ T.dirtyLabels) ⊆ Q.erase z := by
      intro x hx
      obtain ⟨inS, badX⟩ := Finset.mem_inter.mp hx
      have h := (Finset.mem_insert.mp inS).resolve_left (fun eq => cleanAnchor (eq ▸ badX))
      exact Finset.mem_erase.mpr ⟨fun eq => clean (eq ▸ badX), (Finset.mem_erase.mp h).2⟩
    exact (Finset.card_le_card few).trans (by rw [Finset.card_erase_of_mem hz, four])

end RootChange
end Tanglegram
end Tanglegrams
