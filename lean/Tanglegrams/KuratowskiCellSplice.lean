import Tanglegrams.KuratowskiProof

namespace Tanglegrams

namespace PlaneTree

/-- When a frontier orders all A-leaves before all B-leaves, neither restriction can
straddle both children of a cut that also splits the other restriction. -/
theorem no_doubleMixed_of_frontier_append {tree : PlaneTree} {u v : List Nat}
    (unique : tree.leafOrder.Nodup) (frontier : u ++ v ∈ tree.frontiers) :
    ∀ cut ∈ tree.forkCuts, ¬ (Mixed u.toFinset v.toFinset cut.1 ∧ Mixed u.toFinset v.toFinset cut.2) := by
  intro cut found mixed
  have nodup := (mem_frontiers_perm frontier).nodup_iff.mpr unique
  obtain ⟨a₁, aMem₁⟩ := mixed.1.1
  obtain ⟨b₁, bMem₁⟩ := mixed.1.2
  obtain ⟨a₂, aMem₂⟩ := mixed.2.1
  obtain ⟨b₂, bMem₂⟩ := mixed.2.2
  obtain ⟨aLeft, aPrefix⟩ := Finset.mem_inter.mp aMem₁
  obtain ⟨bLeft, bSuffix⟩ := Finset.mem_inter.mp bMem₁
  obtain ⟨aRight, aPrefix'⟩ := Finset.mem_inter.mp aMem₂
  obtain ⟨bRight, bSuffix'⟩ := Finset.mem_inter.mp bMem₂
  rcases frontier_orientation_at_cut frontier found with forward | backward
  · exact Before.asymm nodup (forward b₁ bLeft a₂ aRight)
      (Before.of_append (List.mem_toFinset.mp aPrefix') (List.mem_toFinset.mp bSuffix))
  · exact Before.asymm nodup (backward a₁ aLeft b₂ bRight)
      (Before.of_append (List.mem_toFinset.mp aPrefix) (List.mem_toFinset.mp bSuffix'))

/-- Once a split occurs as an endpoint boundary of a frontier, two anchor leaves suffice
to splice orders on either side of that boundary. The anchors depend only on the split. -/
theorem exists_frontier_splice_anchors {tree : PlaneTree} {u v : List Nat}
    (unique : tree.leafOrder.Nodup) (frontier : u ++ v ∈ tree.frontiers)
    (leftNonempty : u ≠ []) (rightNonempty : v ≠ []) :
    ∃ a ∈ u, ∃ b ∈ v, ∀ U V : List Nat,
      U ++ [b] ∈ tree.restrictedFrontiers (insert b u.toFinset) →
      [a] ++ V ∈ tree.restrictedFrontiers (insert a v.toFinset) → U ++ V ∈ tree.frontiers := by
  have permutation := mem_frontiers_perm frontier
  have disjoint : Disjoint u.toFinset v.toFinset := by
    apply Finset.disjoint_left.mpr
    intro x left right
    exact (List.nodup_append.mp (permutation.nodup_iff.mpr unique)).2.2
      x (List.mem_toFinset.mp left) x (List.mem_toFinset.mp right) rfl
  have cover : tree.leafLabels ⊆ u.toFinset ∪ v.toFinset := by
    intro x hx
    have here := permutation.mem_iff.mpr (List.mem_toFinset.mp hx)
    simpa using here
  have mixed : Mixed u.toFinset v.toFinset tree.leafLabels := by
    obtain ⟨a, aMem⟩ := List.exists_mem_of_ne_nil u leftNonempty
    obtain ⟨b, bMem⟩ := List.exists_mem_of_ne_nil v rightNonempty
    exact ⟨⟨a, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (permutation.mem_iff.mp
      (List.mem_append_left v aMem)), List.mem_toFinset.mpr aMem⟩⟩,
      ⟨b, Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (permutation.mem_iff.mp
        (List.mem_append_right u bMem)), List.mem_toFinset.mpr bMem⟩⟩⟩
  obtain ⟨a, aMem, b, bMem, glue⟩ := exists_anchors_for_frontier_append tree unique disjoint cover mixed
    (no_doubleMixed_of_frontier_append unique frontier)
  exact ⟨a, List.mem_toFinset.mp (Finset.mem_inter.mp aMem).2, b,
    List.mem_toFinset.mp (Finset.mem_inter.mp bMem).2, glue⟩

private theorem filter_insert_other_block {u v : List Nat} (nodup : (u ++ v).Nodup)
    {b : Nat} (present : b ∈ v) :
    v.filter (fun x => decide (x ∈ insert b u.toFinset)) = [b] := by
  have split := List.nodup_append.mp nodup
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (split.2.1.filter _) (by simp)).mpr
  intro x
  simp only [List.mem_filter, decide_eq_true_eq, Finset.mem_insert, List.mem_toFinset, List.mem_singleton]
  constructor
  · rintro ⟨here, eq | elsewhere⟩
    · exact eq
    · exact (split.2.2 x elsewhere x here rfl).elim
  · rintro rfl
    exact ⟨present, Or.inl rfl⟩

/-- Retaining the initial block and one leaf of the final block preserves the initial order. -/
theorem restrict_frontier_append_left_anchor {tree : PlaneTree} {u v : List Nat} {b : Nat}
    (unique : tree.leafOrder.Nodup) (frontier : u ++ v ∈ tree.frontiers) (anchor : b ∈ v) :
    u ++ [b] ∈ tree.restrictedFrontiers (insert b u.toFinset) := by
  have nodup := (mem_frontiers_perm frontier).nodup_iff.mpr unique
  have whole : u.filter (fun x => decide (x ∈ insert b u.toFinset)) = u := by
    apply List.filter_eq_self.mpr
    intro x mem
    simp [mem]
  refine Finset.mem_image.mpr ⟨u ++ v, frontier, ?_⟩
  simp only [List.filter_append, whole, filter_insert_other_block nodup anchor]

/-- Retaining one leaf of the initial block and the final block preserves the final order. -/
theorem restrict_frontier_append_right_anchor {tree : PlaneTree} {u v : List Nat} {a : Nat}
    (unique : tree.leafOrder.Nodup) (frontier : u ++ v ∈ tree.frontiers) (anchor : a ∈ u) :
    [a] ++ v ∈ tree.restrictedFrontiers (insert a v.toFinset) := by
  have nodup := (mem_frontiers_perm frontier).nodup_iff.mpr unique
  have whole : v.filter (fun x => decide (x ∈ insert a v.toFinset)) = v := by
    apply List.filter_eq_self.mpr
    intro x mem
    simp [mem]
  refine Finset.mem_image.mpr ⟨u ++ v, frontier, ?_⟩
  simp only [List.filter_append, whole, filter_insert_other_block (List.nodup_append_comm.mp nodup) anchor]

/-- Both ordered endpoint blocks can be replaced at once, using one retained anchor for
each. The middle block is carried through unchanged. -/
theorem replace_two_endpoint_blocks {tree : PlaneTree} {u middle v : List Nat}
    (unique : tree.leafOrder.Nodup) (frontier : u ++ middle ++ v ∈ tree.frontiers)
    (leftNonempty : u ≠ []) (rightNonempty : v ≠ []) :
    ∃ b ∈ middle ++ v, ∃ a ∈ u ++ middle, ∀ U V : List Nat,
      U.toFinset = u.toFinset →
      U ++ [b] ∈ tree.restrictedFrontiers (insert b u.toFinset) →
      [a] ++ V ∈ tree.restrictedFrontiers (insert a v.toFinset) → U ++ middle ++ V ∈ tree.frontiers := by
  have rest₁ : middle ++ v ≠ [] := by simp [rightNonempty]
  have rest₂ : u ++ middle ≠ [] := by simp [leftNonempty]
  have onLeft : u ++ (middle ++ v) ∈ tree.frontiers := by simpa [List.append_assoc] using frontier
  have onRight : (u ++ middle) ++ v ∈ tree.frontiers := by simpa [List.append_assoc] using frontier
  obtain ⟨a₁, aMem₁, b₁, bMem₁, glue₁⟩ := exists_frontier_splice_anchors unique onLeft leftNonempty rest₁
  obtain ⟨a₂, aMem₂, b₂, bMem₂, glue₂⟩ := exists_frontier_splice_anchors unique onRight rest₂ rightNonempty
  refine ⟨b₁, bMem₁, a₂, aMem₂, fun U V labels left right => ?_⟩
  have keepRest := restrict_frontier_append_right_anchor unique onLeft aMem₁
  have update₁ := glue₁ U (middle ++ v) left keepRest
  have update₁' : (U ++ middle) ++ v ∈ tree.frontiers := by simpa [List.append_assoc] using update₁
  have keepPrefix := restrict_frontier_append_left_anchor unique update₁' bMem₂
  rw [List.toFinset_append, labels, ← List.toFinset_append] at keepPrefix
  simpa [List.append_assoc] using glue₂ (U ++ middle) V keepPrefix right

/-- A cut places the anchor on one side and every other selected leaf on the other. -/
def Isolates (cut : ForkCut) (S : Finset Nat) (anchor : Nat) : Prop :=
  (anchor ∈ cut.1 ∧ S.erase anchor ⊆ cut.2) ∨ (anchor ∈ cut.2 ∧ S.erase anchor ⊆ cut.1)

private theorem first_of_before_all {order : List Nat} {anchor : Nat} (unique : order.Nodup)
    (present : anchor ∈ order) (first : ∀ x ∈ order, x ≠ anchor → Before order anchor x) :
    ∃ tail, order = anchor :: tail := by
  cases order with
  | nil => simp at present
  | cons head tail =>
      by_cases comparison : head = anchor
      · exact ⟨tail, by rw [comparison]⟩
      · have anchorTail := (List.mem_cons.mp present).resolve_left (fun h => comparison h.symm)
        have backward : Before ([head] ++ tail) head anchor := Before.of_append (by simp) anchorTail
        exact (Before.asymm unique backward (first head (by simp) comparison)).elim

theorem end_of_isolated_cut {tree : PlaneTree} {cut : ForkCut} {S : Finset Nat} {anchor : Nat}
    (unique : tree.leafOrder.Nodup) (found : cut ∈ tree.forkCuts)
    (isolated : Isolates cut S anchor) (retained : anchor ∈ S)
    {order : List Nat} (frontier : order ∈ tree.restrictedFrontiers S) :
    (∃ tail, order = anchor :: tail) ∨ (∃ pre, order = pre ++ [anchor]) := by
  have nodup := nodup_of_mem_restrictedFrontiers unique frontier
  have anchorInOrder : anchor ∈ order := (mem_of_restricted_frontier frontier).mpr ⟨
    forkCut_subset found (isolated.elim (fun h => Finset.mem_union_left _ h.1)
      (fun h => Finset.mem_union_right _ h.1)), retained⟩
  have allBefore : (∀ x ∈ order, x ≠ anchor → Before order anchor x) ∨
      (∀ x ∈ order, x ≠ anchor → Before order x anchor) := by
    have isolateMem (x : Nat) (hx : x ∈ order) (hne : x ≠ anchor) : x ∈ S.erase anchor :=
      Finset.mem_erase.mpr ⟨hne, ((mem_of_restricted_frontier frontier).mp hx).2⟩
    rcases restricted_orientation_at_cut frontier found with forward | backward
    · rcases isolated with ⟨left, rest⟩ | ⟨right, rest⟩
      · exact Or.inl (fun x hx neq => forward anchor (Finset.mem_inter.mpr ⟨left, retained⟩) x
          (Finset.mem_inter.mpr ⟨rest (isolateMem x hx neq), ((mem_of_restricted_frontier frontier).mp hx).2⟩))
      · exact Or.inr (fun x hx neq => forward x
          (Finset.mem_inter.mpr ⟨rest (isolateMem x hx neq), ((mem_of_restricted_frontier frontier).mp hx).2⟩)
          anchor (Finset.mem_inter.mpr ⟨right, retained⟩))
    · rcases isolated with ⟨left, rest⟩ | ⟨right, rest⟩
      · exact Or.inr (fun x hx neq => backward anchor (Finset.mem_inter.mpr ⟨left, retained⟩) x
          (Finset.mem_inter.mpr ⟨rest (isolateMem x hx neq), ((mem_of_restricted_frontier frontier).mp hx).2⟩))
      · exact Or.inl (fun x hx neq => backward x
          (Finset.mem_inter.mpr ⟨rest (isolateMem x hx neq), ((mem_of_restricted_frontier frontier).mp hx).2⟩)
          anchor (Finset.mem_inter.mpr ⟨right, retained⟩))
  rcases allBefore with first | last
  · exact Or.inl (first_of_before_all nodup anchorInOrder first)
  · obtain ⟨tail, equality⟩ := first_of_before_all (List.nodup_reverse.mpr nodup)
      (List.mem_reverse.mpr anchorInOrder) (fun x hx neq =>
        (last x (List.mem_reverse.mp hx) neq).reverse)
    exact Or.inr ⟨tail.reverse, by simpa using congrArg List.reverse equality⟩

end PlaneTree

namespace Tanglegram

/-- With two different isolated anchor labels, a common order can be reflected so the
first anchor precedes the whole cell and the second anchor follows it. -/
theorem exists_common_order_between_cuts (T : Tanglegram) {S : Finset Nat} {a d : Nat}
    (different : a ≠ d) (aMem : a ∈ S) (dMem : d ∈ S)
    {leftCut rightCut : PlaneTree.ForkCut} (leftFound : leftCut ∈ T.left.forkCuts)
    (rightFound : rightCut ∈ T.right.forkCuts)
    (leftIsolated : PlaneTree.Isolates leftCut S d) (rightIsolated : PlaneTree.Isolates rightCut S a)
    (planar : T.planarOn S) :
    ∃ middle, ([a] ++ middle ++ [d]) ∈ T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S := by
  obtain ⟨order, both⟩ := planar
  obtain ⟨left, right⟩ := Finset.mem_inter.mp both
  have join {order : List Nat} (proof : order ∈ T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S)
      {fromA toD : List Nat} (first : order = a :: fromA) (last : order = toD ++ [d]) :
      ∃ middle, ([a] ++ middle ++ [d]) ∈ T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S := by
    cases toD with
    | nil => exact (different (List.cons.inj (first.symm.trans last)).1).elim
    | cons h tail =>
        have equal : a :: fromA = h :: (tail ++ [d]) := first.symm.trans last
        have headEq := (List.cons.inj equal).1
        subst h
        rw [last] at proof
        exact ⟨tail, by simpa [List.append_assoc] using proof⟩
  rcases PlaneTree.end_of_isolated_cut T.rightNodup rightFound rightIsolated aMem right with ⟨tailA, firstA⟩ | ⟨preA, lastA⟩
  · rcases PlaneTree.end_of_isolated_cut T.leftNodup leftFound leftIsolated dMem left with ⟨tailD, firstD⟩ | ⟨preD, lastD⟩
    · exact (different (List.cons.inj (firstA.symm.trans firstD)).1).elim
    · exact join both firstA lastD
  · rcases PlaneTree.end_of_isolated_cut T.leftNodup leftFound leftIsolated dMem left with ⟨tailD, firstD⟩ | ⟨preD, lastD⟩
    · have mirrored : order.reverse ∈ T.left.restrictedFrontiers S ∩ T.right.restrictedFrontiers S :=
        Finset.mem_inter.mpr ⟨PlaneTree.reverse_mem_restrictedFrontiers left, PlaneTree.reverse_mem_restrictedFrontiers right⟩
      have firstRev : order.reverse = a :: preA.reverse := by simp [lastA, List.reverse_append]
      have lastRev : order.reverse = tailD.reverse ++ [d] := by simp [firstD]
      exact join mirrored firstRev lastRev
    · have endpoints := congrArg List.getLast? (lastA.symm.trans lastD)
      exact (different (by simpa using endpoints)).elim

end Tanglegram
end Tanglegrams
