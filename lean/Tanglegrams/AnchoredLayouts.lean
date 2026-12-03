import Mathlib.Data.Fintype.Basic
import Tanglegrams.Model
import Tanglegrams.Monotonicity

namespace Tanglegrams

namespace PlaneTree

/-- Depth of the lowest common ancestor of two present leaves, with the root at depth zero. -/
def depthFrom : PlaneTree → Nat → Nat → Nat
  | .leaf _, _, _ => 0
  | .fork left right, anchor, label =>
      if anchor ∈ left.leafOrder then
        if label ∈ left.leafOrder then left.depthFrom anchor label + 1 else 0
      else
        if label ∈ right.leafOrder then right.depthFrom anchor label + 1 else 0

private def AnchorPair (depthX depthY x y z : Nat) : Prop :=
  (depthX = depthY → (x < z ↔ y < z)) ∧
  (depthX < depthY → (x < z ↔ y < z) → (x < z → x < y) ∧ (¬ x < z → y < x))

private theorem AnchorPair.shift {depthX depthY x y z : Nat}
    (h : AnchorPair depthX depthY x y z) (offset : Nat) :
    AnchorPair (depthX + 1) (depthY + 1) (x + offset) (y + offset) (z + offset) := by
  simp only [AnchorPair, Nat.add_right_cancel_iff, Nat.add_lt_add_iff_right] at *
  exact h

private theorem anchorPair_same_block {x y z : Nat} (h : x < z ↔ y < z) :
    AnchorPair 0 0 x y z := by
  exact ⟨fun _ => h, fun impossible => (Nat.lt_irrefl _ impossible).elim⟩

private theorem anchorPair_higher_first {depthX depthY x y z : Nat} (h : depthY < depthX) :
    AnchorPair depthX depthY x y z := by
  constructor
  · intro equality
    omega
  · intro opposite
    omega

private theorem anchorPair_separate {depthY x y z : Nat}
    (deeper : 0 < depthY) (h : (x < y ∧ x < z) ∨ (y < x ∧ z < x)) :
    AnchorPair 0 depthY x y z := by
  constructor
  · intro equality
    omega
  · intro _ _
    rcases h with ⟨xy, xz⟩ | ⟨yx, zx⟩
    · exact ⟨fun _ => xy, fun after => (after xz).elim⟩
    · exact ⟨fun before => (Nat.not_lt_of_ge (Nat.le_of_lt zx) before).elim, fun _ => yx⟩

/-- The two anchored comparisons for a block concatenation at the root of an oriented tree. -/
private theorem anchored_join (inner outer : List Nat) (flipped : Bool)
    (innerDepth : Nat → Nat) (x y z : Nat) (hz : z ∈ inner) (disjoint : inner.Disjoint outer)
    (hx : x ∈ inner ∨ x ∈ outer) (hy : y ∈ inner ∨ y ∈ outer)
    (localPair : x ∈ inner → y ∈ inner →
      AnchorPair (innerDepth x) (innerDepth y) (inner.idxOf x) (inner.idxOf y) (inner.idxOf z)) :
    let order := if flipped then outer ++ inner else inner ++ outer
    AnchorPair (if x ∈ inner then innerDepth x + 1 else 0)
      (if y ∈ inner then innerDepth y + 1 else 0)
      (order.idxOf x) (order.idxOf y) (order.idxOf z) := by
  let order := if flipped then outer ++ inner else inner ++ outer
  let offset := if flipped then outer.length else 0
  have innerRank : ∀ {a : Nat}, a ∈ inner → order.idxOf a = inner.idxOf a + offset := by
    intro a ha
    cases flipped
    · simp [order, offset, ha, List.idxOf_append_of_mem]
    · have ha' : a ∉ outer := fun h => List.disjoint_left.mp disjoint ha h
      simp [order, offset, ha', List.idxOf_append_of_notMem, Nat.add_comm]
  have orderedBlocks :
      (∀ a ∈ inner, ∀ b ∈ outer, order.idxOf a < order.idxOf b) ∨
      (∀ a ∈ inner, ∀ b ∈ outer, order.idxOf b < order.idxOf a) := by
    cases flipped
    · left
      intro a ha b hb
      have hb' : b ∉ inner := fun h => List.disjoint_left.mp disjoint h hb
      have lengthBound := List.idxOf_lt_length_of_mem ha
      rw [innerRank ha]
      change inner.idxOf a + 0 < (inner ++ outer).idxOf b
      rw [List.idxOf_append_of_notMem hb']
      omega
    · right
      intro a ha b hb
      have lengthBound := List.idxOf_lt_length_of_mem hb
      rw [innerRank ha]
      change (outer ++ inner).idxOf b < inner.idxOf a + outer.length
      rw [List.idxOf_append_of_mem hb]
      omega
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · simpa [order, hx, hy, innerRank hx, innerRank hy, innerRank hz] using (localPair hx hy).shift offset
  · have hy' : y ∉ inner := fun h => List.disjoint_left.mp disjoint h hy
    simp [hx, hy']
    exact anchorPair_higher_first (by omega)
  · have hx' : x ∉ inner := fun h => List.disjoint_left.mp disjoint h hx
    simp [hx', hy]
    apply anchorPair_separate (by omega)
    rcases orderedBlocks with order₁ | order₂
    · exact Or.inr ⟨order₁ y hy x hx, order₁ z hz x hx⟩
    · exact Or.inl ⟨order₂ y hy x hx, order₂ z hz x hx⟩
  · have hx' : x ∉ inner := fun h => List.disjoint_left.mp disjoint h hx
    have hy' : y ∉ inner := fun h => List.disjoint_left.mp disjoint h hy
    simp [hx', hy']
    apply anchorPair_same_block
    rcases orderedBlocks with order₁ | order₂
    · have zx := order₁ z hz x hx
      have zy := order₁ z hz y hy
      exact iff_of_false (Nat.not_lt_of_ge (Nat.le_of_lt zx)) (Nat.not_lt_of_ge (Nat.le_of_lt zy))
    · exact iff_of_true (order₂ z hz x hx) (order₂ z hz y hy)

private theorem anchorPair_of_frontier {tree : PlaneTree} {order : List Nat}
    (layout : order ∈ tree.frontiers) (uniqueLabels : tree.leafOrder.Nodup)
    {x y z : Nat} (hx : x ∈ order) (hy : y ∈ order) (hz : z ∈ order)
    (differentX : x ≠ z) :
    AnchorPair (tree.depthFrom z x) (tree.depthFrom z y)
      (order.idxOf x) (order.idxOf y) (order.idxOf z) := by
  induction tree generalizing order with
  | leaf a =>
      have equal : order = [a] := by simpa [frontiers] using layout
      subst order
      simp at hx hz
      exact (differentX (hx.trans hz.symm)).elim
  | fork left right ihl ihr =>
      change (left.leafOrder ++ right.leafOrder).Nodup at uniqueLabels
      have unique := List.nodup_append.mp uniqueLabels
      change order ∈
        ((left.frontiers ×ˢ right.frontiers).image (fun p => p.1 ++ p.2) ∪
          (left.frontiers ×ˢ right.frontiers).image (fun p => p.2 ++ p.1)) at layout
      obtain ⟨a, b, ha, hb, flipped, equality⟩ : ∃ (a b : List Nat),
          a ∈ left.frontiers ∧ b ∈ right.frontiers ∧
          ∃ flipped : Bool, order = if flipped then b ++ a else a ++ b := by
        rcases Finset.mem_union.mp layout with h | h
        · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hmem, rfl⟩
          rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
          exact ⟨a, b, ha, hb, false, rfl⟩
        · rcases Finset.mem_image.mp h with ⟨⟨a, b⟩, hmem, rfl⟩
          rcases Finset.mem_product.mp hmem with ⟨ha, hb⟩
          exact ⟨a, b, ha, hb, true, rfl⟩
      subst order
      have leftMembership {i : Nat} : i ∈ a ↔ i ∈ left.leafOrder :=
        (mem_frontiers_perm ha).mem_iff
      have rightMembership {i : Nat} : i ∈ b ↔ i ∈ right.leafOrder :=
        (mem_frontiers_perm hb).mem_iff
      have disjoint : a.Disjoint b := by
        rw [List.disjoint_left]
        intro i ia ib
        exact unique.2.2 i (leftMembership.mp ia) i (rightMembership.mp ib) rfl
      have membership : ∀ {i : Nat}, i ∈ (if flipped then b ++ a else a ++ b) → i ∈ a ∨ i ∈ b := by
        cases flipped <;> simp [List.mem_append, or_comm]
      by_cases zLeft : z ∈ a
      · have result := anchored_join a b flipped (left.depthFrom z) x y z zLeft disjoint
          (membership hx) (membership hy)
          (fun mx my => ihl ha unique.1 mx my zLeft)
        simpa [depthFrom, zLeft, leftMembership.mp zLeft, ← leftMembership] using result
      · have zRight := (membership hz).resolve_left zLeft
        have result := anchored_join b a (!flipped) (right.depthFrom z) x y z zRight disjoint.symm
          (Or.comm.mp (membership hx)) (Or.comm.mp (membership hy))
          (fun mx my => ihr hb unique.2.1 mx my zRight)
        have absentLeft : z ∉ left.leafOrder := fun h => zLeft (leftMembership.mpr h)
        cases flipped <;> simpa [depthFrom, absentLeft, ← rightMembership] using result

theorem filter_preserves_idxOf_lt (keep : Nat → Bool) (x y : Nat)
    (order : List Nat) (hx : x ∈ order.filter keep) (hy : y ∈ order.filter keep) :
    (order.filter keep).idxOf x < (order.filter keep).idxOf y ↔ order.idxOf x < order.idxOf y := by
  induction order with
  | nil => simp at hx
  | cons a rest ih =>
      have kx := (List.mem_filter.mp hx).2
      have ky := (List.mem_filter.mp hy).2
      cases kept : keep a
      · have nax : a ≠ x := fun equal => by simp [equal, kx] at kept
        have nay : a ≠ y := fun equal => by simp [equal, ky] at kept
        simp only [List.filter_cons, kept, Bool.false_eq_true, ite_false] at hx hy ⊢
        rw [List.idxOf_cons_ne _ nax, List.idxOf_cons_ne _ nay, ih hx hy]
        exact Nat.succ_lt_succ_iff.symm
      · simp only [List.filter_cons, kept, ite_true] at hx hy ⊢
        by_cases equalX : a = x
        · subst x
          by_cases equalY : a = y
          · subst y
            simp
          · rw [List.idxOf_cons_self, List.idxOf_cons_self,
              List.idxOf_cons_ne _ equalY, List.idxOf_cons_ne _ equalY]
            omega
        · by_cases equalY : a = y
          · subst y
            simp [List.idxOf_cons_ne _ equalX]
          · have xRest : x ∈ rest.filter keep := (List.mem_cons.mp hx).resolve_left (Ne.symm equalX)
            have yRest : y ∈ rest.filter keep := (List.mem_cons.mp hy).resolve_left (Ne.symm equalY)
            simpa [List.idxOf_cons_ne _ equalX, List.idxOf_cons_ne _ equalY] using ih xRest yRest

private theorem anchorPair_of_restricted_frontier {tree : PlaneTree} {order : List Nat}
    {retained : Finset Nat} (layout : order ∈ tree.restrictedFrontiers retained)
    (uniqueLabels : tree.leafOrder.Nodup) {x y z : Nat}
    (hx : x ∈ order) (hy : y ∈ order) (hz : z ∈ order) (differentX : x ≠ z) :
    AnchorPair (tree.depthFrom z x) (tree.depthFrom z y)
      (order.idxOf x) (order.idxOf y) (order.idxOf z) := by
  obtain ⟨full, fullLayout, rfl⟩ := Finset.mem_image.mp layout
  have pair := anchorPair_of_frontier fullLayout uniqueLabels
    (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 (List.mem_filter.mp hz).1 differentX
  have xz := filter_preserves_idxOf_lt _ x z full hx hz
  have yz := filter_preserves_idxOf_lt _ y z full hy hz
  have xy := filter_preserves_idxOf_lt _ x y full hx hy
  have yx := filter_preserves_idxOf_lt _ y x full hy hx
  simpa only [AnchorPair, xz, yz, xy, yx] using pair

end PlaneTree

namespace Tanglegram

def depthPoints (T : Tanglegram) (anchor : Nat) (labels : Fin 3 → Nat) : Fin 3 → DepthPoint :=
  fun i => (T.left.depthFrom anchor (labels i), T.right.depthFrom anchor (labels i))

/-- Restriction to a common leaf order gives a depth certificate in the original trees. -/
theorem quartetCompatible_of_planarOn (T : Tanglegram) {retained : Finset Nat}
    (planar : T.planarOn retained) (inTree : retained ⊆ T.labels) (anchor : Nat)
    (labels : Fin 3 → Nat) (anchorRetained : anchor ∈ retained)
    (labelsRetained : ∀ i, labels i ∈ retained) (different : ∀ i, labels i ≠ anchor) :
    QuartetCompatible (T.depthPoints anchor labels) := by
  obtain ⟨order, both⟩ := planar
  obtain ⟨leftLayout, rightLayout⟩ := Finset.mem_inter.mp both
  have includes : ∀ a ∈ retained, a ∈ order := by
    obtain ⟨full, fullLayout, rfl⟩ := Finset.mem_image.mp leftLayout
    intro a ha
    have inLeft : a ∈ T.left.leafOrder := List.mem_toFinset.mp (inTree ha)
    have inFull := (PlaneTree.mem_frontiers_perm fullLayout).mem_iff.mpr inLeft
    exact List.mem_filter.mpr ⟨inFull, by simpa using ha⟩
  have bothAxes (axis : DepthAxis) (i j : Fin 3) :
      PlaneTree.AnchorPair (axis.coord (T.depthPoints anchor labels i))
        (axis.coord (T.depthPoints anchor labels j)) (order.idxOf (labels i)) (order.idxOf (labels j))
        (order.idxOf anchor) := by
    cases axis
    · exact PlaneTree.anchorPair_of_restricted_frontier leftLayout T.leftNodup
        (includes _ (labelsRetained i)) (includes _ (labelsRetained j)) (includes _ anchorRetained)
        (different i)
    · exact PlaneTree.anchorPair_of_restricted_frontier rightLayout T.rightNodup
        (includes _ (labelsRetained i)) (includes _ (labelsRetained j)) (includes _ anchorRetained)
        (different i)
  exact ⟨(fun i => order.idxOf (labels i)), order.idxOf anchor,
    ⟨fun axis i j => (bothAxes axis i j).1, fun axis i j => (bothAxes axis i j).2⟩⟩

/-- Three distinct labels and an anchor outside all bad quartets satisfy the local depth rules. -/
theorem quartetCompatible_of_clean (T : Tanglegram) (anchor : Nat) (labels : Fin 3 → Nat)
    (anchorPresent : anchor ∈ T.labels) (labelsPresent : ∀ i, labels i ∈ T.labels)
    (different : ∀ i, labels i ≠ anchor) (distinct : Function.Injective labels)
    (clean : anchor ∉ T.dirtyLabels) : QuartetCompatible (T.depthPoints anchor labels) := by
  let others := Finset.univ.image labels
  let retained := insert anchor others
  have absent : anchor ∉ others := by
    intro appears
    obtain ⟨i, _, equal⟩ := Finset.mem_image.mp appears
    exact different i equal
  have four : retained.card = 4 := by
    rw [Finset.card_insert_of_notMem absent, Finset.card_image_of_injective _ distinct]
    decide
  have inTree : retained ⊆ T.labels := by
    intro a ha
    rcases Finset.mem_insert.mp ha with equal | other
    · simpa [equal] using anchorPresent
    · obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp other
      exact labelsPresent i
  have anchorRetained : anchor ∈ retained := Finset.mem_insert_self _ _
  have planar : T.planarOn retained := by
    by_contra notPlanar
    have bad := (T.mem_badQuartets retained).mpr ⟨inTree, four, notPlanar⟩
    exact clean (Finset.mem_biUnion.mpr ⟨retained, bad, anchorRetained⟩)
  exact T.quartetCompatible_of_planarOn planar inTree anchor labels anchorRetained
    (fun i => Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)) different

/-- A finite alternating route through the actual LCA-depth graph with a clean anchor. -/
def depthWalk (T : Tanglegram) (anchor : Nat) (labels : Nat → Nat) (axes : Nat → DepthAxis)
    (length : Nat) (anchorPresent : anchor ∈ T.labels) (clean : anchor ∉ T.dirtyLabels)
    (labelsPresent : ∀ i, i ≤ length → labels i ∈ T.labels)
    (different : ∀ i, i ≤ length → labels i ≠ anchor)
    (distinct : ∀ i, i + 1 < length → Function.Injective (fun j : Fin 3 => labels (i + j.val)))
    (moves : ∀ i, i < length → MovesOn (axes i)
      (T.left.depthFrom anchor (labels i), T.right.depthFrom anchor (labels i))
      (T.left.depthFrom anchor (labels (i + 1)), T.right.depthFrom anchor (labels (i + 1))))
    (alternates : ∀ i, i + 1 < length → axes (i + 1) = (axes i).other) : DepthWalk length where
  points i := (T.left.depthFrom anchor (labels i), T.right.depthFrom anchor (labels i))
  axes := axes
  moves := moves
  alternates := alternates
  compatible i inside := T.quartetCompatible_of_clean anchor (fun j => labels (i + j.val))
    anchorPresent (fun j => labelsPresent _ (by have bound := j.isLt; omega))
    (fun j => different _ (by have bound := j.isLt; omega)) (distinct i inside) clean

end Tanglegram
end Tanglegrams
