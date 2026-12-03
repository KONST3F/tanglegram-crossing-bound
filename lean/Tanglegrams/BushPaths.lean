import Tanglegrams.FrontierGaps
import Tanglegrams.Gaps
import Tanglegrams.KuratowskiReduction
import Tanglegrams.UniqueFrontier

namespace Tanglegrams

private theorem filter_retained_then_kept {kept retained : Finset Nat} (sub : kept ⊆ retained)
    (order : List Nat) :
    (order.filter (fun a => decide (a ∈ retained))).filter (fun a => decide (a ∈ kept)) =
      order.filter (fun a => decide (a ∈ kept)) := by
  rw [List.filter_filter]
  congr 1
  funext a
  by_cases ha : a ∈ kept
  · simp [ha, sub ha]
  · simp [ha]

namespace BushGraph

variable {Label L R : Type} (G : BushGraph Label L R)

/-- Either orientation of the edge associated to a matching label. -/
def EdgeLabel (u v : Sum L R) (a : Label) : Prop :=
  (u = .inl (G.left a) ∧ v = .inr (G.right a)) ∨
  (v = .inl (G.left a) ∧ u = .inr (G.right a))

/-- The simple graph obtained by identifying parallel matching edges. -/
def simple : SimpleGraph (Sum L R) where
  Adj u v := ∃ a : Label, G.EdgeLabel u v a
  symm.symm _ _ := fun ⟨a, edge⟩ => ⟨a, edge.symm⟩
  loopless := ⟨fun u ⟨a, edge⟩ => by
    rcases edge with ⟨left, right⟩ | ⟨left, right⟩ <;>
      have impossible := left.symm.trans right <;> cases impossible⟩

theorem simple_adj_iff {a b : Sum L R} : G.simple.Adj a b ↔ ∃ x, G.EdgeLabel a b x := Iff.rfl

theorem reachable_iff_linked {u v : Sum L R} : G.simple.Reachable u v ↔ G.Linked u v := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact .refl _
    | cons h _ ih =>
      obtain ⟨x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := G.simple_adj_iff.mp h
      · exact .trans (.ofLabel x) ih
      · exact .trans (.symm (.ofLabel x)) ih
  · intro linked
    induction linked with
    | refl => exact SimpleGraph.Reachable.rfl
    | ofLabel x => exact (G.simple_adj_iff.mpr ⟨x, Or.inl ⟨rfl, rfl⟩⟩).reachable
    | symm _ ih => exact ih.symm
    | trans _ _ first second => exact first.trans second

theorem edge_gap_eq {gap : Sum L R → Nat} {u v : Sum L R} {x : Label}
    (edge : G.EdgeLabel u v x) (agree : gap (.inl (G.left x)) = gap (.inr (G.right x))) :
    gap u = gap v := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := edge
  · exact agree
  · exact agree.symm

/-- Choose one witness label per step of a walk. Agreement for those labels
makes every vertex of that walk use one gap. -/
theorem walk_label_set {V : Type} {H : SimpleGraph V} (embed : V → Sum L R)
    (witness : ∀ {u v}, H.Adj u v → ∃ x, G.EdgeLabel (embed u) (embed v) x)
    {u v : V} (p : H.Walk u v) : ∃ S : Finset Label, S.card ≤ p.length ∧
      ∀ gap : Sum L R → Nat,
        (∀ x ∈ S, gap (.inl (G.left x)) = gap (.inr (G.right x))) →
        ∀ w ∈ p.support, gap (embed w) = gap (embed u) := by
  classical
  induction p with
  | nil => exact ⟨∅, by simp, fun gap _ w hw => congrArg (gap ∘ embed) (by simpa using hw)⟩
  | @cons u mid v edge tail ih =>
    obtain ⟨x, hx⟩ := witness edge
    obtain ⟨S, size, constant⟩ := ih
    refine ⟨insert x S, ?_, ?_⟩
    · have insertion := Finset.card_insert_le x S
      simp only [SimpleGraph.Walk.length_cons]
      omega
    · intro gap agree w onPath
      rcases List.mem_cons.mp onPath with rfl | inTail
      · rfl
      · have midEq := G.edge_gap_eq hx (agree x (Finset.mem_insert_self _ _))
        exact (constant gap (fun a ha => agree a (Finset.mem_insert_of_mem ha)) w inTail).trans midEq.symm

end BushGraph

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

private def treeBoundaries (tree : ProtectedTree) (bits : AttachmentAddress → Bool)
    (address : tree.BushAddress) : Finset Nat :=
  match tree.gapBounds bits address.val with
  | none => ∅
  | some (lo, hi) => {lo, hi}

private theorem mem_treeBoundaries_iff {tree : ProtectedTree} {bits : AttachmentAddress → Bool}
    {address : tree.BushAddress} {g : Nat} :
    g ∈ treeBoundaries tree bits address ↔ tree.IsBoundary bits address g := by
  obtain ⟨⟨lo, hi⟩, bounds, _⟩ := ProtectedTree.gapBounds_exists address.found bits
  simp [treeBoundaries, ProtectedTree.IsBoundary, bounds]

private theorem card_treeBoundaries (tree : ProtectedTree) (bits : AttachmentAddress → Bool)
    (address : tree.BushAddress) : (treeBoundaries tree bits address).card = 2 := by
  obtain ⟨⟨lo, hi⟩, bounds, lt⟩ := ProtectedTree.gapBounds_exists address.found bits
  simp [treeBoundaries, bounds, Nat.ne_of_lt lt]

/-- The two permitted gaps of an original bush in a fixed protected order. -/
def boundarySet (bl br : AttachmentAddress → Bool) :
    Sum pair.left.BushAddress pair.right.BushAddress → Finset Nat
  | .inl a => treeBoundaries pair.left bl a
  | .inr a => treeBoundaries pair.right br a

@[simp] theorem card_boundarySet (bl br : AttachmentAddress → Bool)
    (a : Sum pair.left.BushAddress pair.right.BushAddress) : (pair.boundarySet bl br a).card = 2 := by
  cases a <;> apply card_treeBoundaries

theorem mem_boundarySet_iff (bl br : AttachmentAddress → Bool)
    (a : Sum pair.left.BushAddress pair.right.BushAddress) (g : Nat) :
    g ∈ pair.boundarySet bl br a ↔ pair.boundaryAllowed bl br a g := by
  cases a <;> apply mem_treeBoundaries_iff

/-! A planar restriction to retained labels determines one gap per original
bush, with agreement required only along the retained matching edges. -/
theorem gaps_for_retained_matches {retained : Finset Nat} (sub : kept ⊆ retained)
    (planar : T.planarOn retained) (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (rigid : ∀ q ∈ pair.left.skeleton.frontiers, q ∈ pair.right.skeleton.frontiers →
      q = pair.left.protectedOrder bl ∨ q.reverse = pair.left.protectedOrder bl) :
    ∃ gap : Sum pair.left.BushAddress pair.right.BushAddress → Nat,
      (∀ a, pair.boundaryAllowed bl br a (gap a)) ∧
      ∀ x : Unprotected T kept, x.val ∈ retained →
        gap (.inl (pair.graph.left x)) = gap (.inr (pair.graph.right x)) := by
  classical
  let filterKept := fun order : List Nat => order.filter (fun a => decide (a ∈ kept))
  let filterRetained := fun order : List Nat => order.filter (fun a => decide (a ∈ retained))
  have twoFilters (order : List Nat) : filterKept (filterRetained order) = filterKept order :=
    filter_retained_then_kept sub order
  obtain ⟨restrictedOrder, both⟩ := planar
  obtain ⟨left, hl, leftEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).1
  obtain ⟨right, hr, rightEq⟩ := Finset.mem_image.mp (Finset.mem_inter.mp both).2
  have sameRetained : filterRetained left = filterRetained right := leftEq.trans rightEq.symm
  have sameKept : filterKept left = filterKept right := by
    rw [← twoFilters left, ← twoFilters right, sameRetained]
  rw [← pair.left_spec.1] at hl
  rw [← pair.right_spec.1] at hr
  have orient : ∃ l ∈ pair.left.tree.frontiers, ∃ r ∈ pair.right.tree.frontiers,
      filterRetained l = filterRetained r ∧
      filterKept l = pair.left.protectedOrder bl ∧ filterKept r = pair.right.protectedOrder br := by
    obtain ⟨sl, ql, _⟩ := ProtectedTree.exists_frontier_gaps pair.left_spec.2 hl
    obtain ⟨sr, qr, _⟩ := ProtectedTree.exists_frontier_gaps pair.right_spec.2 hr
    have qinL : filterKept left ∈ pair.left.skeleton.frontiers := by
      change pair.left.protectedOrder sl = filterKept left at ql
      exact ql ▸ pair.left.protectedOrder_mem_frontiers sl
    have qinR : filterKept right ∈ pair.right.skeleton.frontiers := by
      change pair.right.protectedOrder sr = filterKept right at qr
      exact qr ▸ pair.right.protectedOrder_mem_frontiers sr
    rcases rigid _ qinL (sameKept.symm ▸ qinR) with plain | rev
    · exact ⟨left, hl, right, hr, sameRetained, plain, sameKept.symm.trans (plain.trans common)⟩
    · refine ⟨left.reverse, PlaneTree.reverse_mem_frontiers hl,
        right.reverse, PlaneTree.reverse_mem_frontiers hr, ?_, ?_, ?_⟩
      · simpa only [filterRetained, List.filter_reverse] using congrArg List.reverse sameRetained
      · simpa only [filterKept, List.filter_reverse] using rev
      · have keptRightReverse := (congrArg List.reverse sameKept).symm.trans (rev.trans common)
        simpa only [filterKept, List.filter_reverse] using keptRightReverse
  obtain ⟨l, inL, r, inR, commonRetained, keptL, keptR⟩ := orient
  have nodupL := (PlaneTree.mem_frontiers_perm inL).nodup_iff.mpr
    (by simpa only [pair.left_spec.1] using T.leftNodup)
  have nodupR := (PlaneTree.mem_frontiers_perm inR).nodup_iff.mpr
    (by simpa only [pair.right_spec.1] using T.rightNodup)
  obtain ⟨leftBits, leftOrder, leftGaps⟩ := ProtectedTree.exists_frontier_gaps pair.left_spec.2 inL
  obtain ⟨rightBits, rightOrder, rightGaps⟩ := ProtectedTree.exists_frontier_gaps pair.right_spec.2 inR
  let gapL := fun a => Classical.choose (leftGaps a)
  let gapR := fun a => Classical.choose (rightGaps a)
  refine ⟨Sum.elim gapL gapR, ?_, ?_⟩
  · intro a
    cases a with
    | inl address =>
      have nd : (pair.left.protectedOrder leftBits).Nodup := by
        rw [leftOrder]
        exact nodupL.filter _
      exact (ProtectedTree.isBoundary_congr (leftOrder.trans keptL) nd address _).mp
        (Classical.choose_spec (leftGaps address)).1
    | inr address =>
      have nd : (pair.right.protectedOrder rightBits).Nodup := by
        rw [rightOrder]
        exact nodupR.filter _
      exact (ProtectedTree.isBoundary_congr (rightOrder.trans keptR) nd address _).mp
        (Classical.choose_spec (rightGaps address)).1
  · intro x hx
    have atLeft := (Classical.choose_spec (leftGaps (pair.graph.left x))).2 _ (pair.graph_left_mem x)
    have atRight := (Classical.choose_spec (rightGaps (pair.graph.right x))).2 _ (pair.graph_right_mem x)
    have atLeft' : AtGap kept (filterRetained l) x.val (gapL (pair.graph.left x)) := atLeft.filter sub hx
    have atRight' : AtGap kept (filterRetained r) x.val (gapR (pair.graph.right x)) := atRight.filter sub hx
    rw [← commonRetained] at atRight'
    exact AtGap.unique (nodupL.filter _) atLeft' atRight'

theorem planarOn_kept_with_two_labels (criterion : QuartetCriterion)
    (inside : kept ⊆ T.labels) (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels)
    (S : Finset (Unprotected T kept)) (size : S.card ≤ 2) :
    T.planarOn (kept ∪ S.image Subtype.val) := by
  apply T.planarOn_of_card_inter_dirty_le_three criterion
  · intro a ha
    rcases Finset.mem_union.mp ha with hk | hS
    · exact inside hk
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hS
      exact x.property.1
  · have contained : ((kept ∪ S.image Subtype.val) ∩ T.dirtyLabels) ⊆ S.image Subtype.val := by
      intro a ha
      obtain ⟨h, dirty⟩ := Finset.mem_inter.mp ha
      exact (Finset.mem_union.mp h).resolve_left (fun hk => clean a hk dirty)
    exact ((Finset.card_le_card contained).trans (Finset.card_image_le.trans size)).trans (by decide)

/-- A walk of length at most two cannot obstruct a protected order unique up to
reversal, provided the restriction to its two witnessing labels is planar. -/
theorem common_gap_of_short_walk {V : Type} {H : SimpleGraph V}
    (embed : V → Sum pair.left.BushAddress pair.right.BushAddress)
    (witness : ∀ {u v}, H.Adj u v → ∃ x, pair.graph.EdgeLabel (embed u) (embed v) x)
    {u v : V} (p : H.Walk u v) (short : p.length ≤ 2)
    (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (rigid : ∀ q ∈ pair.left.skeleton.frontiers, q ∈ pair.right.skeleton.frontiers →
      q = pair.left.protectedOrder bl ∨ q.reverse = pair.left.protectedOrder bl)
    (smallPlanar : ∀ S : Finset (Unprotected T kept), S.card ≤ 2 →
      T.planarOn (kept ∪ S.image Subtype.val)) :
    ∃ g, ∀ w ∈ p.support, g ∈ pair.boundarySet bl br (embed w) := by
  obtain ⟨S, size, constant⟩ := pair.graph.walk_label_set embed witness p
  obtain ⟨gap, boundaries, agree⟩ := pair.gaps_for_retained_matches Finset.subset_union_left
    (smallPlanar S (size.trans short)) bl br common rigid
  have onPath := constant gap (fun x hx =>
    agree x (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hx)))
  refine ⟨gap (embed u), fun w hw => ?_⟩
  rw [← onPath w hw]
  exact (pair.mem_boundarySet_iff bl br (embed w) (gap (embed w))).mpr (boundaries (embed w))

end ProtectedPair
end Tanglegrams
