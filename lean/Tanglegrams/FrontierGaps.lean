import Tanglegrams.RenderFromGaps

namespace Tanglegrams

/-- The gap occupied by a particular occurrence in a frontier. -/
def AtGap (kept : Finset Nat) (order : List Nat) (x gap : Nat) : Prop :=
  ∃ pre post, order = pre ++ x :: post ∧
    (pre.filter (fun a => decide (a ∈ kept))).length = gap

namespace AtGap

theorem append {kept : Finset Nat} {order : List Nat} {x gap : Nat}
    (h : AtGap kept order x gap) (after : List Nat) : AtGap kept (order ++ after) x gap := by
  obtain ⟨pre, post, rfl, size⟩ := h
  exact ⟨pre, post ++ after, by simp [List.append_assoc], size⟩

theorem prepend {kept : Finset Nat} {order : List Nat} {x gap : Nat}
    (h : AtGap kept order x gap) (before : List Nat) :
    AtGap kept (before ++ order) x ((before.filter (fun a => decide (a ∈ kept))).length + gap) := by
  obtain ⟨pre, post, rfl, size⟩ := h
  exact ⟨before ++ pre, post, by simp [List.append_assoc], by simp [List.filter_append, size]⟩

theorem of_mem_without_kept {kept : Finset Nat} {order : List Nat} {x : Nat}
    (present : x ∈ order) (noneKept : ∀ a ∈ order, a ∉ kept) : AtGap kept order x 0 := by
  obtain ⟨pre, post, rfl⟩ := List.append_of_mem present
  refine ⟨pre, post, rfl, ?_⟩
  rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
  intro a ha
  simp [noneKept a (List.mem_append_left _ ha)]

theorem filter {kept retained : Finset Nat} {order : List Nat} {x gap : Nat}
    (h : AtGap kept order x gap) (subset : kept ⊆ retained) (present : x ∈ retained) :
    AtGap kept (order.filter (fun a => decide (a ∈ retained))) x gap := by
  obtain ⟨pre, post, rfl, size⟩ := h
  let keep := fun a => decide (a ∈ retained)
  refine ⟨pre.filter keep, post.filter keep, by simp [keep, List.filter_append, present], ?_⟩
  have both : (fun a => decide (a ∈ kept) && keep a) = (fun a => decide (a ∈ kept)) := by
    funext a
    by_cases ha : a ∈ kept
    · simp [keep, ha, subset ha]
    · simp [ha]
  rwa [List.filter_filter, both]

theorem unique {kept : Finset Nat} {order : List Nat} {x a b : Nat}
    (nd : order.Nodup) (first : AtGap kept order x a) (second : AtGap kept order x b) : a = b := by
  have length_before {g : Nat} (h : AtGap kept order x g) :
      ((order.take (order.idxOf x)).filter (fun a => decide (a ∈ kept))).length = g := by
    obtain ⟨pre, post, rfl, size⟩ := h
    have notBefore : x ∉ pre := fun hx =>
      (List.nodup_append.mp nd).2.2 x hx x (List.mem_cons_self ..) rfl
    rw [List.idxOf_append_of_notMem notBefore, List.idxOf_cons_self, Nat.add_zero, List.take_left]
    exact size
  exact (length_before first).symm.trans (length_before second)

end AtGap

namespace ProtectedTree

private theorem pick_attachment_cluster {tree : ProtectedTree} {path : AttachmentAddress} {bush : PlaneTree}
    (found : tree.bushAt path = some bush) :
    ∃ cluster, tree.attachmentAt path = some (bush, cluster) := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [bushAt] at found
  | branch left right hl hr =>
    cases path with
    | nil => simp [bushAt] at found
    | cons side tail => cases side <;> first | exact hl found | exact hr found
  | attach before stored main ih =>
    cases path with
    | nil =>
      have eq : stored = bush := Option.some.inj found
      exact ⟨main.skeleton, by simp [attachmentAt, eq]⟩
    | cons side tail =>
      cases side
      · exact ih found
      · simp [bushAt] at found

private theorem ClusterAtBounds.lower_bound {order : List Nat} {cluster : PlaneTree}
    {bounds : Nat × Nat} (placement : ClusterAtBounds order cluster bounds)
    (nd : order.Nodup) {x : Nat} (present : x ∈ cluster.leafOrder) :
    bounds.1 ≤ order.idxOf x := by
  obtain ⟨pre, middle, post, rfl, pm, rfl⟩ := placement
  have inMiddle := pm.mem_iff.mpr present
  have nd' : (pre ++ (middle ++ post)).Nodup := by simpa [List.append_assoc] using nd
  have noPre : x ∉ pre := fun hx => (List.nodup_append.mp nd').2.2 x hx x
    (List.mem_append_left _ inMiddle) rfl
  rw [List.append_assoc, List.idxOf_append_of_notMem noPre, List.idxOf_append_of_mem inMiddle]
  exact Nat.le_add_right _ _

private theorem ClusterAtBounds.attains_lower_bound {order : List Nat} {cluster : PlaneTree}
    {bounds : Nat × Nat} (placement : ClusterAtBounds order cluster bounds) (nd : order.Nodup) :
    ∃ x ∈ cluster.leafOrder, order.idxOf x = bounds.1 := by
  have nonempty : cluster.leafOrder ≠ [] := by
    clear placement
    induction cluster with
    | leaf a => simp [PlaneTree.leafOrder]
    | fork left right hl hr => simp [PlaneTree.leafOrder, hl]
  obtain ⟨pre, middle, post, rfl, pm, rfl⟩ := placement
  cases middle with
  | nil => exact (nonempty (List.perm_nil.mp pm.symm)).elim
  | cons x tail =>
    have nd' : (pre ++ x :: (tail ++ post)).Nodup := by simpa [List.append_assoc] using nd
    have noPre : x ∉ pre := fun hx => (List.nodup_append.mp nd').2.2 x hx x
      (List.mem_cons_self ..) rfl
    refine ⟨x, pm.mem_iff.mp (List.mem_cons_self ..), ?_⟩
    rw [List.append_assoc, List.cons_append, List.idxOf_append_of_notMem noPre,
      List.idxOf_cons_self, Nat.add_zero]

private theorem ClusterAtBounds.width {order : List Nat} {cluster : PlaneTree}
    {bounds : Nat × Nat} (placement : ClusterAtBounds order cluster bounds) :
    bounds.2 = bounds.1 + cluster.leafOrder.length := by
  obtain ⟨_, _, _, _, pm, rfl⟩ := placement
  simp [pm.length_eq]

private theorem ClusterAtBounds.bounds_unique {order : List Nat} {cluster : PlaneTree}
    {a b : Nat × Nat} (first : ClusterAtBounds order cluster a)
    (second : ClusterAtBounds order cluster b) (nd : order.Nodup) : a = b := by
  obtain ⟨x, hx, firstIndex⟩ := first.attains_lower_bound nd
  obtain ⟨y, hy, secondIndex⟩ := second.attains_lower_bound nd
  have ab := first.lower_bound nd hy
  have ba := second.lower_bound nd hx
  have sameStart : a.1 = b.1 := by omega
  exact Prod.ext sameStart (by rw [first.width, second.width, sameStart])

private theorem ClusterAtBounds.cluster_nodup {order : List Nat} {cluster : PlaneTree}
    {bounds : Nat × Nat} (placement : ClusterAtBounds order cluster bounds)
    (nd : order.Nodup) : cluster.leafOrder.Nodup := by
  obtain ⟨pre, middle, post, eq, perm, _⟩ := placement
  have joined : (pre ++ (middle ++ post)).Nodup := by
    simpa [eq, List.append_assoc] using nd
  exact perm.nodup_iff.mp (List.nodup_append.mp (List.nodup_append.mp joined).2.1).1

/-- In the same protected order, clusters with the same labels have the same endpoints. -/
theorem ClusterAtBounds.bounds_eq_of_cluster_labels_eq {order : List Nat}
    {cluster₁ cluster₂ : PlaneTree} {a b : Nat × Nat}
    (first : ClusterAtBounds order cluster₁ a) (second : ClusterAtBounds order cluster₂ b)
    (nd : order.Nodup) (labels : cluster₁.leafOrder.toFinset = cluster₂.leafOrder.toFinset) : a = b := by
  have perm : cluster₂.leafOrder.Perm cluster₁.leafOrder := by
    apply (List.perm_ext_iff_of_nodup (second.cluster_nodup nd) (first.cluster_nodup nd)).mpr
    intro x
    rw [← List.mem_toFinset, ← List.mem_toFinset, labels]
  have secondSame : ClusterAtBounds order cluster₁ b := by
    obtain ⟨pre, middle, post, eq, middlePerm, boundaries⟩ := second
    exact ⟨pre, middle, post, eq, middlePerm.trans perm, boundaries⟩
  exact first.bounds_unique secondSame nd

/-- The gap pair depends only on the protected order and the actual cluster. -/
theorem isBoundary_congr {tree : ProtectedTree} {bits other : AttachmentAddress → Bool}
    (same : tree.protectedOrder bits = tree.protectedOrder other)
    (nd : (tree.protectedOrder bits).Nodup) (address : tree.BushAddress) (gap : Nat) :
    tree.IsBoundary bits address gap ↔ tree.IsBoundary other address gap := by
  obtain ⟨cluster, attachment⟩ := pick_attachment_cluster address.found
  obtain ⟨a, aBounds, _⟩ := gapBounds_exists address.found bits
  obtain ⟨b, bBounds, _⟩ := gapBounds_exists address.found other
  have ca := cluster_at_gap_bounds attachment bits aBounds
  have cb := cluster_at_gap_bounds attachment other bBounds
  rw [← same] at cb
  have eq := ca.bounds_unique cb nd
  simp [IsBoundary, aBounds, bBounds, eq]

private def bitsAt (root : Bool) (left right : AttachmentAddress → Bool) :
    AttachmentAddress → Bool
  | [] => root
  | false :: tail => left tail
  | true :: tail => right tail

@[simp] private theorem childBits_bitsAt_left (root : Bool) (left right : AttachmentAddress → Bool) :
    childBits (bitsAt root left right) false = left := rfl

@[simp] private theorem childBits_bitsAt_right (root : Bool) (left right : AttachmentAddress → Bool) :
    childBits (bitsAt root left right) true = right := rfl

private theorem splitFrontier {left right : PlaneTree} {order : List Nat}
    (h : order ∈ (PlaneTree.fork left right).frontiers) :
    ∃ a ∈ left.frontiers, ∃ b ∈ right.frontiers, order = a ++ b ∨ order = b ++ a := by
  change order ∈ Finset.image _ (left.frontiers ×ˢ right.frontiers) ∪
    Finset.image _ (left.frontiers ×ˢ right.frontiers) at h
  rcases Finset.mem_union.mp h with h | h <;>
    obtain ⟨⟨a, b⟩, both, rfl⟩ := Finset.mem_image.mp h <;>
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp both
  · exact ⟨a, ha, b, hb, Or.inl rfl⟩
  · exact ⟨a, ha, b, hb, Or.inr rfl⟩

private def RecordsGaps (tree : ProtectedTree) (kept : Finset Nat) (order : List Nat)
    (bits : AttachmentAddress → Bool) : Prop :=
  tree.protectedOrder bits = order.filter (fun a => decide (a ∈ kept)) ∧
    ∀ path bush (h : tree.bushAt path = some bush),
      ∃ gap, tree.IsBoundary bits ⟨path, bush, h⟩ gap ∧
        ∀ x ∈ bush.leafOrder, AtGap kept order x gap

private theorem RecordsGaps.ordered_branch {left right : ProtectedTree} {kept : Finset Nat}
    {a b : List Nat} {al br : AttachmentAddress → Bool}
    (hl : RecordsGaps left kept a al) (hr : RecordsGaps right kept b br) (flip : Bool) :
    RecordsGaps (.branch left right) kept (if flip then b ++ a else a ++ b) (bitsAt flip al br) := by
  have leftSize := left.protectedOrder_length al
  have rightSize := right.protectedOrder_length br
  rw [hl.1] at leftSize
  rw [hr.1] at rightSize
  constructor
  · cases flip <;> simp [protectedOrder, bitsAt, hl.1, hr.1, List.filter_append]
  intro path bush bushAt
  cases path with
  | nil => simp [ProtectedTree.bushAt] at bushAt
  | cons side tail =>
    cases side
    · obtain ⟨gap, ⟨⟨lo, hi⟩, bounds, allowed⟩, located⟩ :=
        hl.2 tail bush bushAt
      cases flip
      · exact ⟨gap, ⟨(lo, hi), by simp [gapBounds, bitsAt, bounds], allowed⟩,
          fun x hx => (located x hx).append b⟩
      · let offset := right.skeleton.leafOrder.length
        refine ⟨offset + gap, ⟨(offset + lo, offset + hi), ?_, ?_⟩, ?_⟩
        · simp [gapBounds, bitsAt, bounds, offset]
        · rcases allowed with eq | eq
          · exact Or.inl (congrArg (offset + ·) eq)
          · exact Or.inr (congrArg (offset + ·) eq)
        · intro x hx
          simpa [rightSize, offset] using (located x hx).prepend b
    · obtain ⟨gap, ⟨⟨lo, hi⟩, bounds, allowed⟩, located⟩ :=
        hr.2 tail bush bushAt
      cases flip
      · let offset := left.skeleton.leafOrder.length
        refine ⟨offset + gap, ⟨(offset + lo, offset + hi), ?_, ?_⟩, ?_⟩
        · simp [gapBounds, bitsAt, bounds, offset]
        · rcases allowed with eq | eq
          · exact Or.inl (congrArg (offset + ·) eq)
          · exact Or.inr (congrArg (offset + ·) eq)
        · intro x hx
          simpa [leftSize, offset] using (located x hx).prepend a
      · exact ⟨gap, ⟨(lo, hi), by simp [gapBounds, bitsAt, bounds], allowed⟩,
          fun x hx => (located x hx).append a⟩

private theorem RecordsGaps.ordered_attachment {main : ProtectedTree} {stored : PlaneTree}
    {kept : Finset Nat} {inside outside : List Nat} {bits : AttachmentAddress → Bool}
    (h : RecordsGaps main kept inside bits) (admissible : outside ∈ stored.frontiers)
    (noneKept : ∀ a ∈ stored.leafOrder, a ∉ kept) (refOrder flip : Bool) :
    RecordsGaps (.attach refOrder stored main) kept (if flip then outside ++ inside else inside ++ outside)
      (bitsAt false bits (fun _ => false)) := by
  have perm := PlaneTree.mem_frontiers_perm admissible
  have outsideNone : ∀ a ∈ outside, a ∉ kept := fun a ha => noneKept a (perm.mem_iff.mp ha)
  have outsideEmpty : outside.filter (fun a => decide (a ∈ kept)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro a ha
    simp [outsideNone a ha]
  have insideSize := main.protectedOrder_length bits
  rw [h.1] at insideSize
  constructor
  · cases flip <;> simp [protectedOrder, h.1, List.filter_append, outsideEmpty]
  intro path bush bushAt
  cases path with
  | nil =>
    have eq : stored = bush := Option.some.inj bushAt
    subst bush
    have loc : ∀ x ∈ stored.leafOrder, AtGap kept outside x 0 :=
      fun x present => AtGap.of_mem_without_kept (perm.mem_iff.mpr present) outsideNone
    cases flip
    · exact ⟨main.skeleton.leafOrder.length, ⟨(0, main.skeleton.leafOrder.length), rfl, Or.inr rfl⟩,
        fun x hx => by simpa [insideSize] using (loc x hx).prepend inside⟩
    · exact ⟨0, ⟨(0, main.skeleton.leafOrder.length), rfl, Or.inl rfl⟩,
        fun x hx => (loc x hx).append inside⟩
  | cons side tail =>
    cases side
    · obtain ⟨gap, ⟨bounds, found, allowed⟩, located⟩ := h.2 tail bush bushAt
      have boundary : (.attach refOrder stored main : ProtectedTree).IsBoundary
          (bitsAt false bits (fun _ => false)) ⟨false :: tail, bush, bushAt⟩ gap :=
        ⟨bounds, by simpa [gapBounds], allowed⟩
      cases flip
      · exact ⟨gap, boundary, fun x hx => (located x hx).append outside⟩
      · exact ⟨gap, boundary, fun x hx => by simpa [outsideEmpty] using (located x hx).prepend outside⟩
    · simp [ProtectedTree.bushAt] at bushAt

/-- Every admissible full frontier uses a boundary of its cluster for every bush. -/
theorem exists_frontier_gaps {tree : ProtectedTree} {kept : Finset Nat} (valid : tree.Valid kept)
    {order : List Nat} (frontier : order ∈ tree.tree.frontiers) :
    ∃ bits : AttachmentAddress → Bool,
      tree.protectedOrder bits = order.filter (fun a => decide (a ∈ kept)) ∧
      ∀ address : tree.BushAddress, ∃ gap, tree.IsBoundary bits address gap ∧
        ∀ x ∈ address.bush.leafOrder, AtGap kept order x gap := by
  suffices record : ∃ bits, RecordsGaps tree kept order bits by
    obtain ⟨bits, eq, gaps⟩ := record
    exact ⟨bits, eq, fun address => gaps address.val address.bush address.found⟩
  induction tree generalizing order with
  | leaf a =>
    have eq : order = [a] := by simpa [tree, PlaneTree.frontiers] using frontier
    subst order
    have keptA : a ∈ kept := valid
    refine ⟨fun _ => false, by simp [protectedOrder, keptA], ?_⟩
    intro path bush found
    cases path <;> simp [bushAt] at found
  | branch left right hl hr =>
    obtain ⟨a, ha, b, hb, rfl | rfl⟩ := splitFrontier frontier <;>
      obtain ⟨al, hla⟩ := hl valid.1 ha <;> obtain ⟨br, hrb⟩ := hr valid.2 hb
    · exact ⟨_, .ordered_branch hla hrb false⟩
    · exact ⟨_, .ordered_branch hla hrb true⟩
  | attach refOrder stored main ih =>
    cases refOrder
    · obtain ⟨inside, hi, outside, ho, rfl | rfl⟩ := splitFrontier frontier <;>
        obtain ⟨bits, h⟩ := ih valid.2 hi
      · exact ⟨_, .ordered_attachment h ho valid.1 false false⟩
      · exact ⟨_, .ordered_attachment h ho valid.1 false true⟩
    · obtain ⟨outside, ho, inside, hi, rfl | rfl⟩ := splitFrontier frontier <;>
        obtain ⟨bits, h⟩ := ih valid.2 hi
      · exact ⟨_, .ordered_attachment h ho valid.1 true true⟩
      · exact ⟨_, .ordered_attachment h ho valid.1 true false⟩

end ProtectedTree
end Tanglegrams
