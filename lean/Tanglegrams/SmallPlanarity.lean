import Tanglegrams.Restriction

namespace Tanglegrams

namespace PlaneTree

private theorem size_pos (t : PlaneTree) : 0 < t.leafOrder.length := by
  induction t with
  | leaf a => simp [leafOrder]
  | fork left right ihl ihr => simp only [leafOrder, List.length_append]; omega

private theorem exists_leaf_of_size_one {t : PlaneTree} (size : t.leafOrder.length = 1) :
    ∃ a, t = .leaf a := by
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | fork left right =>
      simp only [leafOrder, List.length_append] at size
      have h₁ := size_pos left
      have h₂ := size_pos right
      omega

private def pairTree (a b : Nat) : PlaneTree := .fork (.leaf a) (.leaf b)

private theorem exists_pair_of_size_two {t : PlaneTree} (size : t.leafOrder.length = 2) :
    ∃ a b, t = pairTree a b := by
  cases t with
  | leaf a => simp [leafOrder] at size
  | fork left right =>
      simp only [leafOrder, List.length_append] at size
      have h₁ := size_pos left
      have h₂ := size_pos right
      have sizeRight : right.leafOrder.length = 1 := by omega
      obtain ⟨a, rfl⟩ := exists_leaf_of_size_one (t := left) (by omega)
      obtain ⟨b, rfl⟩ := exists_leaf_of_size_one sizeRight
      exact ⟨a, b, rfl⟩

private def CherryShape (tree : PlaneTree) (a b c : Nat) : Prop :=
  tree = .fork (pairTree a b) (.leaf c) ∨ tree = .fork (.leaf c) (pairTree a b)

private theorem exists_cherry_of_size_three {t : PlaneTree} (size : t.leafOrder.length = 3) :
    ∃ a b c, CherryShape t a b c := by
  cases t with
  | leaf a => simp [leafOrder] at size
  | fork left right =>
      simp only [leafOrder, List.length_append] at size
      have h₁ := size_pos left
      have h₂ := size_pos right
      by_cases oneLeft : left.leafOrder.length = 1
      · have sizeRight : right.leafOrder.length = 2 := by omega
        obtain ⟨c, rfl⟩ := exists_leaf_of_size_one oneLeft
        obtain ⟨a, b, rfl⟩ := exists_pair_of_size_two sizeRight
        exact ⟨a, b, c, Or.inr rfl⟩
      · have sizeLeft : left.leafOrder.length = 2 := by omega
        obtain ⟨c, rfl⟩ := exists_leaf_of_size_one (t := right) (by omega)
        obtain ⟨a, b, rfl⟩ := exists_pair_of_size_two sizeLeft
        exact ⟨a, b, c, Or.inl rfl⟩

private theorem join_frontiers {left right : PlaneTree} {a b : List Nat}
    (ha : a ∈ left.frontiers) (hb : b ∈ right.frontiers) :
    a ++ b ∈ (PlaneTree.fork left right).frontiers ∧
      b ++ a ∈ (PlaneTree.fork left right).frontiers := by
  have pair : (a, b) ∈ left.frontiers ×ˢ right.frontiers := Finset.mem_product.mpr ⟨ha, hb⟩
  exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr ⟨(a, b), pair, rfl⟩)),
    Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr ⟨(a, b), pair, rfl⟩))⟩

private theorem pair_perm_cases {a b x y : Nat} (perm : [a, b].Perm [x, y]) :
    (a = x ∧ b = y) ∨ (a = y ∧ b = x) := by
  have xMem : x = a ∨ x = b := by
    have present := perm.mem_iff.mpr (show x ∈ [x, y] by simp)
    simpa using present
  rcases xMem with ha | hb
  · subst x
    have rest := List.Perm.cons_inv perm
    exact Or.inl ⟨rfl, by simpa using rest⟩
  · subst x
    have rest := List.Perm.cons_inv ((List.Perm.swap a b []).trans perm)
    exact Or.inr ⟨by simpa using rest, rfl⟩

private theorem pair_frontier {a b x y : Nat} (perm : [a, b].Perm [x, y]) :
    [a, b] ∈ (pairTree x y).frontiers := by
  rcases pair_perm_cases perm with ⟨ea, eb⟩ | ⟨ea, eb⟩
  · subst a
    subst b
    exact (join_frontiers (PlaneTree.leaf x).leafOrder_mem_frontiers
      (PlaneTree.leaf y).leafOrder_mem_frontiers).1
  · subst a
    subst b
    exact (join_frontiers (PlaneTree.leaf x).leafOrder_mem_frontiers
      (PlaneTree.leaf y).leafOrder_mem_frontiers).2

private theorem cherry_order_perm {tree : PlaneTree} {a b c : Nat} (shape : CherryShape tree a b c) :
    [a, b, c].Perm tree.leafOrder := by
  rcases shape with rfl | rfl
  · exact List.Perm.refl _
  · exact List.perm_append_comm (l₁ := [a, b]) (l₂ := [c])

private theorem cherry_frontiers {tree : PlaneTree} {a b c x y z : Nat}
    (shape : CherryShape tree x y z) (perm : [a, b, c].Perm [x, y, z])
    (endpoint : z = a ∨ z = c) : [a, b, c] ∈ tree.frontiers := by
  rcases endpoint with first | last
  · subst z
    have rotated : [a, b, c].Perm [a, x, y] :=
      perm.trans (List.perm_append_comm (l₁ := [x, y]) (l₂ := [a]))
    have inner := pair_frontier (List.Perm.cons_inv rotated)
    rcases shape with rfl | rfl
    · exact (join_frontiers inner (PlaneTree.leaf a).leafOrder_mem_frontiers).2
    · exact (join_frontiers (PlaneTree.leaf a).leafOrder_mem_frontiers inner).1
  · subst z
    have rotated : [c, a, b].Perm [c, x, y] := (List.perm_append_comm (l₁ := [c])
        (l₂ := [a, b])).trans (perm.trans (List.perm_append_comm (l₁ := [x, y]) (l₂ := [c])))
    have inner := pair_frontier (List.Perm.cons_inv rotated)
    rcases shape with rfl | rfl
    · exact (join_frontiers inner (PlaneTree.leaf c).leafOrder_mem_frontiers).1
    · exact (join_frontiers (PlaneTree.leaf c).leafOrder_mem_frontiers inner).2

theorem common_frontier_of_length_le_three {left right : PlaneTree}
    (same : left.leafOrder.Perm right.leafOrder) (size : left.leafOrder.length ≤ 3) :
    (left.frontiers ∩ right.frontiers).Nonempty := by
  have counts := same.length_eq
  have pos := size_pos left
  by_cases one : left.leafOrder.length = 1
  · have rightOne : right.leafOrder.length = 1 := by omega
    obtain ⟨a, rfl⟩ := exists_leaf_of_size_one one
    obtain ⟨b, rfl⟩ := exists_leaf_of_size_one rightOne
    have eq : a = b := by simpa [leafOrder] using same
    subst b
    exact ⟨[a], Finset.mem_inter.mpr ⟨(PlaneTree.leaf a).leafOrder_mem_frontiers,
      (PlaneTree.leaf a).leafOrder_mem_frontiers⟩⟩
  by_cases two : left.leafOrder.length = 2
  · have rightTwo : right.leafOrder.length = 2 := by omega
    obtain ⟨a, b, rfl⟩ := exists_pair_of_size_two two
    obtain ⟨x, y, rfl⟩ := exists_pair_of_size_two rightTwo
    exact ⟨[a, b], Finset.mem_inter.mpr ⟨(pairTree a b).leafOrder_mem_frontiers, pair_frontier same⟩⟩
  obtain ⟨a, b, c, leftShape⟩ := exists_cherry_of_size_three (t := left) (by omega)
  obtain ⟨x, y, z, rightShape⟩ := exists_cherry_of_size_three (t := right) (by omega)
  have normal := (cherry_order_perm leftShape).trans (same.trans (cherry_order_perm rightShape).symm)
  have zMem : z = a ∨ z = b ∨ z = c := by
    have member := normal.mem_iff.mpr (show z ∈ [x, y, z] by simp)
    simpa using member
  rcases zMem with za | zb | zc
  · exact ⟨[a, b, c], Finset.mem_inter.mpr
      ⟨cherry_frontiers leftShape (List.Perm.refl _) (Or.inr rfl),
        cherry_frontiers rightShape normal (Or.inl za)⟩⟩
  · exact ⟨[b, a, c], Finset.mem_inter.mpr
      ⟨cherry_frontiers leftShape (List.Perm.swap a b [c]) (Or.inr rfl),
        cherry_frontiers rightShape ((List.Perm.swap a b [c]).trans normal) (Or.inl zb)⟩⟩
  · exact ⟨[a, b, c], Finset.mem_inter.mpr
      ⟨cherry_frontiers leftShape (List.Perm.refl _) (Or.inr rfl),
        cherry_frontiers rightShape normal (Or.inr zc)⟩⟩

end PlaneTree

namespace Tanglegram

/-- Restricting a tanglegram to at most three matched leaves always gives a planar restriction. -/
theorem planarOn_of_card_le_three (T : Tanglegram) {retained : Finset Nat}
    (subset : retained ⊆ T.labels) (size : retained.card ≤ 3) : T.planarOn retained := by
  let filter (a : Nat) := decide (a ∈ retained)
  have leftSet : (T.left.leafOrder.filter filter).toFinset = retained := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (subset h), h⟩⟩
  have rightSet : (T.right.leafOrder.filter filter).toFinset = retained := by
    ext a
    simp only [List.mem_toFinset, List.mem_filter, filter, decide_eq_true_eq]
    exact ⟨fun h => h.2, fun h => ⟨List.mem_toFinset.mp (T.sameLabels ▸ subset h), h⟩⟩
  change (T.left.restrictedFrontiers retained ∩ T.right.restrictedFrontiers retained).Nonempty
  rw [PlaneTree.restrictedFrontiers_eq_prune, PlaneTree.restrictedFrontiers_eq_prune]
  cases l : T.left.prune retained <;> cases r : T.right.prune retained
  · exact ⟨[], by simp [PlaneTree.emptyOrFrontiers]⟩
  · rename_i right
    have leftEq := T.left.leafOrder_prune retained
    have rightEq := T.right.leafOrder_prune retained
    rw [l] at leftEq
    rw [r] at rightEq
    change [] = T.left.leafOrder.filter filter at leftEq
    change right.leafOrder = T.right.leafOrder.filter filter at rightEq
    have empty : retained = ∅ := by rw [← leftSet, ← leftEq]; rfl
    have impossible := PlaneTree.size_pos right
    rw [empty] at rightSet
    have rightEmpty : right.leafOrder = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a mem
      have h := List.mem_toFinset.mpr (rightEq ▸ mem)
      simp [rightSet] at h
    rw [rightEmpty] at impossible
    simp at impossible
  · rename_i left
    have leftEq := T.left.leafOrder_prune retained
    have rightEq := T.right.leafOrder_prune retained
    rw [l] at leftEq
    rw [r] at rightEq
    change left.leafOrder = T.left.leafOrder.filter filter at leftEq
    change [] = T.right.leafOrder.filter filter at rightEq
    have empty : retained = ∅ := by rw [← rightSet, ← rightEq]; rfl
    have impossible := PlaneTree.size_pos left
    rw [empty] at leftSet
    have leftEmpty : left.leafOrder = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro a mem
      have h := List.mem_toFinset.mpr (leftEq ▸ mem)
      simp [leftSet] at h
    rw [leftEmpty] at impossible
    simp at impossible
  · rename_i left right
    have leftEq := T.left.leafOrder_prune retained
    have rightEq := T.right.leafOrder_prune retained
    rw [l] at leftEq
    rw [r] at rightEq
    change left.leafOrder = T.left.leafOrder.filter filter at leftEq
    change right.leafOrder = T.right.leafOrder.filter filter at rightEq
    have ld : left.leafOrder.Nodup := leftEq.symm ▸ (T.leftNodup.filter filter)
    have rd : right.leafOrder.Nodup := rightEq.symm ▸ (T.rightNodup.filter filter)
    have perm : left.leafOrder.Perm right.leafOrder := by
      apply (List.perm_ext_iff_of_nodup ld rd).mpr
      intro a
      rw [← List.mem_toFinset, ← List.mem_toFinset, leftEq, rightEq, leftSet, rightSet]
    have le : left.leafOrder.length ≤ 3 := by
      have eq : left.leafOrder.toFinset = retained := leftEq.symm ▸ leftSet
      rw [← List.toFinset_card_of_nodup ld, eq]
      exact size
    exact PlaneTree.common_frontier_of_length_le_three perm le

/-- A restriction of at most four leaves that contains a clean label is planar. -/
theorem planarOn_of_card_le_four_of_clean (T : Tanglegram) {retained : Finset Nat}
    (subset : retained ⊆ T.labels) (size : retained.card ≤ 4)
    {z : Nat} (present : z ∈ retained) (clean : z ∉ T.dirtyLabels) : T.planarOn retained := by
  classical
  by_cases small : retained.card ≤ 3
  · exact T.planarOn_of_card_le_three subset small
  · by_contra notPlanar
    have bad : retained ∈ T.badQuartets := (T.mem_badQuartets retained).mpr
      ⟨subset, by omega, notPlanar⟩
    exact clean (Finset.mem_biUnion.mpr ⟨retained, bad, present⟩)

end Tanglegram
end Tanglegrams
