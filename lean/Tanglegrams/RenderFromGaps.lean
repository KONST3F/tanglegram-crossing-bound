import Tanglegrams.BushGraphOfTrees
import Tanglegrams.GapToLayout

/-! Realize a shared-gap assignment on the concrete graph of actual bushes. -/

namespace Tanglegrams
namespace ProtectedTree

/-- A gap is permitted if it is one of the boundaries of the bush's cluster. -/
def IsBoundary (tree : ProtectedTree) (branches : AttachmentAddress → Bool)
    (address : tree.BushAddress) (gap : Nat) : Prop :=
  ∃ bounds, tree.gapBounds branches address.val = some bounds ∧
    (gap = bounds.1 ∨ gap = bounds.2)

/-- Realize a prescribed boundary as a flip at its attachment. -/
noncomputable def sidesFromGaps (tree : ProtectedTree) (branches : AttachmentAddress → Bool)
    (gap : tree.BushAddress → Nat) (path : AttachmentAddress) : Bool := by
  classical
  exact if h : ∃ bush, tree.bushAt path = some bush then
    match tree.gapBounds branches path with
    | none => false
    | some (lo, _) => decide (gap ⟨path, h⟩ = lo)
  else false

theorem render_in_assigned_gap {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) (branches : AttachmentAddress → Bool)
    (gap : tree.BushAddress → Nat) (address : tree.BushAddress)
    (allowed : tree.IsBoundary branches address (gap address)) :
    BushInGap kept (tree.render branches (tree.sidesFromGaps branches gap))
      address.bush (gap address) := by
  classical
  obtain ⟨⟨lo, hi⟩, hbounds, heq⟩ := allowed
  have hside : tree.sidesFromGaps branches gap address.val = decide (gap address = lo) := by
    simp [sidesFromGaps, dite_eq_left address.property, hbounds]
  have place := render_places_bush valid address.found branches (tree.sidesFromGaps branches gap) hbounds
  rw [hside] at place
  rcases heq with heq | heq
  · simpa [heq] using place
  · by_cases hlo : gap address = lo
    · simpa [hlo] using place
    · change gap address = hi at heq
      have hhi : hi ≠ lo := fun h => hlo (heq.trans h)
      simpa [hhi, heq] using place

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat}

/-- On either side, the permitted gaps are the two boundaries of the bush's cluster. -/
def boundaryAllowed (pair : ProtectedPair T kept) (bl br : AttachmentAddress → Bool) :
    Sum pair.left.BushAddress pair.right.BushAddress → Nat → Prop
  | .inl a => pair.left.IsBoundary bl a
  | .inr a => pair.right.IsBoundary br a

/-- Reconstruct the full layout after solving the gaps for a chosen common
protected order. The branch bits choose that order on each side. -/
theorem agreementOn_from_common_order_and_gaps
    (pair : ProtectedPair T kept) (inside : kept ⊆ T.labels)
    (bl br : AttachmentAddress → Bool)
    (order : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (assignment : pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br)) :
    ∃ layout ∈ T.layouts, Tanglegram.AgreementOn layout kept T.labels := by
  obtain ⟨gap, permitted, agreement⟩ := assignment
  let gl := fun a => gap (Sum.inl a)
  let gr := fun a => gap (Sum.inr a)
  let sl := pair.left.sidesFromGaps bl gl
  let sr := pair.right.sidesFromGaps br gr
  apply T.agreementOn_of_equal_bush_gaps inside pair.left_spec.1 pair.right_spec.1 bl br sl sr
  · rw [ProtectedTree.render_filter pair.left_spec.2, ProtectedTree.render_filter pair.right_spec.2]
    exact order
  · intro x hx unprotected
    let a : Unprotected T kept := ⟨x, hx, unprotected⟩
    let lb := pair.graph.left a
    let rb := pair.graph.right a
    have hgap : gl lb = gr rb := agreement a
    refine ⟨lb.bush, rb.bush, gl lb, pair.graph_left_mem a, pair.graph_right_mem a,
      ProtectedTree.bushAt_not_kept pair.left_spec.2 lb.found,
      ProtectedTree.bushAt_not_kept pair.right_spec.2 rb.found, ?_, ?_⟩
    · exact ProtectedTree.render_in_assigned_gap pair.left_spec.2 bl gl lb (permitted (.inl lb))
    · rw [hgap]
      exact ProtectedTree.render_in_assigned_gap pair.right_spec.2 br gr rb (permitted (.inr rb))

theorem cleanLayout_from_common_order_and_gaps
    (pair : ProtectedPair T (T.labels \ T.dirtyLabels))
    (bl br : AttachmentAddress → Bool)
    (order : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (assignment : pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br)) :
    T.CleanLayout := by
  obtain ⟨layout, admissible, agreement⟩ :=
    pair.agreementOn_from_common_order_and_gaps Finset.sdiff_subset bl br order assignment
  exact ⟨layout, admissible, T.crossingsWithin_of_agreementOn layout agreement⟩

end ProtectedPair
end Tanglegrams
