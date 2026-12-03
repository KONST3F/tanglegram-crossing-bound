import Tanglegrams.SplitAssembly
import Tanglegrams.RenderFromGaps

/-!
# Assembly interface for the geometric part of the proof

The split-tree orientation and crossing bound follow from explicit data
for projecting a conflict and lifting consistent local angles. This file
states those remaining obligations rather than assuming them as axioms.
-/

namespace Tanglegrams

/-- The two geometric constructions needed by the final assembly:
project a conflicting pair of requests and find a common gap for each component
of the actual bush graph from compatible requests. -/
structure SplitGeometry (T : Tanglegram) where
  pair : ProtectedPair T (T.labels \ T.dirtyLabels)
  Vertex : Type
  splitTree : ParentTree Vertex
  request : Vertex → Sum pair.left.BushAddress pair.right.BushAddress → SplitAssembly.AnglePair → Prop
  project : ∀ v j k p q, v ≠ splitTree.root → request v j p → request v k q →
    p.agreeAtExactlyOneEnd q → Nonempty (SplitAssembly.ConflictProjection pair.graph j k)
  realize : ∀ (o : Vertex → Bool),
    (∀ v j p, v ≠ splitTree.root → request v j p →
      (o (splitTree.parent v) ^^ o v) = p.parity) →
    ∃ bl br : AttachmentAddress → Bool,
      pair.left.protectedOrder bl = pair.right.protectedOrder br ∧
      ∀ a, ∃ gap : Nat, ∀ b, pair.graph.Linked a b → pair.boundaryAllowed bl br b gap

theorem SplitGeometry.cleanLayout {T : Tanglegram} (geometry : SplitGeometry T) : T.CleanLayout := by
  obtain ⟨o, _, ho⟩ := SplitAssembly.exists_orientation_of_projections
    geometry.splitTree geometry.pair.graph geometry.request false geometry.project
  obtain ⟨bl, br, horder, hgaps⟩ := geometry.realize o ho
  apply geometry.pair.cleanLayout_from_common_order_and_gaps bl br horder
  exact (geometry.pair.graph.admitsAssignment_iff _).mpr hgaps

theorem Tanglegram.cleanLayout_of_no_clean (T : Tanglegram)
    (h : ¬ (T.labels \ T.dirtyLabels).Nonempty) : T.CleanLayout := by
  obtain ⟨layout, admissible⟩ := T.layouts_nonempty
  refine ⟨layout, admissible, ?_⟩
  intro pair hpair x hx
  by_contra hxd
  have hl := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hpair).1).1 hx
  exact h ⟨x, Finset.mem_sdiff.mpr ⟨hl, hxd⟩⟩

private theorem PlaneTree.exists_frontier_starting_with {tree : PlaneTree} {a : Nat}
    (hasLeaf : a ∈ tree.leafOrder) : ∃ rest : List Nat, a :: rest ∈ tree.frontiers := by
  induction tree with
  | leaf label =>
    have equal : a = label := by simpa [PlaneTree.leafOrder] using hasLeaf
    subst label
    exact ⟨[], by simp [PlaneTree.frontiers]⟩
  | fork left right leftIH rightIH =>
    rcases List.mem_append.mp hasLeaf with inLeft | inRight
    · obtain ⟨rest, order⟩ := leftIH inLeft
      exact ⟨rest ++ right.leafOrder, Finset.mem_union.mpr (Or.inl
        (Finset.mem_image.mpr ⟨(a :: rest, right.leafOrder),
          Finset.mem_product.mpr ⟨order, right.leafOrder_mem_frontiers⟩, rfl⟩))⟩
    · obtain ⟨rest, order⟩ := rightIH inRight
      exact ⟨rest ++ left.leafOrder, Finset.mem_union.mpr (Or.inr
        (Finset.mem_image.mpr ⟨(left.leafOrder, a :: rest),
          Finset.mem_product.mpr ⟨left.leafOrder_mem_frontiers, order⟩, rfl⟩))⟩

/-- When there is at most one clean label, moving it to the front suffices. -/
theorem Tanglegram.cleanLayout_of_at_most_one_clean (T : Tanglegram)
    (small : (T.labels \ T.dirtyLabels).card ≤ 1) : T.CleanLayout := by
  by_cases hasClean : (T.labels \ T.dirtyLabels).Nonempty
  · obtain ⟨a, ha⟩ := hasClean
    have present : a ∈ T.left.leafOrder.toFinset := (Finset.mem_sdiff.mp ha).1
    obtain ⟨left, hl⟩ := PlaneTree.exists_frontier_starting_with (List.mem_toFinset.mp present)
    obtain ⟨right, hr⟩ := PlaneTree.exists_frontier_starting_with
      (List.mem_toFinset.mp (T.sameLabels ▸ present))
    refine ⟨(a :: left, a :: right), Finset.mem_product.mpr ⟨hl, hr⟩, ?_⟩
    intro pair crossing x hx
    by_contra xdirty
    obtain ⟨valid, crossed⟩ := Finset.mem_filter.mp crossing
    have labels := (Finset.mem_powersetCard.mp valid).1
    have equal := Finset.card_le_one.mp small x (Finset.mem_sdiff.mpr ⟨labels hx, xdirty⟩) a ha
    subst x
    obtain ⟨u, hu, v, hv, orderLeft, orderRight⟩ := crossed
    have distinct : u ≠ v := fun eq => (Nat.lt_irrefl _) (by simpa only [eq] using orderLeft)
    have subset : {u, v} ⊆ pair := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hu
      · simpa only [Finset.mem_singleton.mp hy] using hv
    have pairEquals : {u, v} = pair := Finset.eq_of_subset_of_card_le subset
      (by rw [(Finset.mem_powersetCard.mp valid).2]; simp [distinct])
    rw [← pairEquals] at hx
    rcases Finset.mem_insert.mp hx with first | second
    · subst u
      simp at orderRight
    · have eq := Finset.mem_singleton.mp second
      subst v
      simp at orderLeft
  · exact T.cleanLayout_of_no_clean hasClean

theorem Tanglegram.crossingNumber_le_choose_bad_of_at_most_one_clean (T : Tanglegram)
    (small : (T.labels \ T.dirtyLabels).card ≤ 1) :
    T.crossingNumber ≤ (4 * T.badQuartets.card).choose 2 :=
  T.crossingNumber_le_choose_bad (T.cleanLayout_of_at_most_one_clean small)

theorem quadraticBound_of_splitGeometry
    (geometry : ∀ T : Tanglegram, (T.labels \ T.dirtyLabels).Nonempty →
      Nonempty (SplitGeometry T)) : QuadraticBound := by
  apply quadraticBound_of_cleanLayouts
  intro T
  by_cases h : (T.labels \ T.dirtyLabels).Nonempty
  · obtain ⟨data⟩ := geometry T h
    exact data.cleanLayout
  · exact T.cleanLayout_of_no_clean h

theorem boundedByBadQuartets_of_splitGeometry
    (geometry : ∀ T : Tanglegram, (T.labels \ T.dirtyLabels).Nonempty →
      Nonempty (SplitGeometry T)) : BoundedByBadQuartets :=
  boundedByBadQuartets_of_quadraticBound (quadraticBound_of_splitGeometry geometry)

end Tanglegrams
