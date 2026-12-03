import Tanglegrams.KuratowskiReduction
import Tanglegrams.Restriction
import Tanglegrams.Reroot
import Tanglegrams.SmallPlanarity
import Tanglegrams.UniqueFrontier

/-!
# Rooted obstructions for the tanglegram Kuratowski criterion

The four-cell obstruction is the first case in the proof of Theorem 4 of
Czabarka, Székely and Wagner, arXiv:1708.00309. Here the two conflicting
cuts may occur anywhere in their trees. The orientation contradiction is
proved directly for the filtered frontiers of the concrete tree model.
-/

namespace Tanglegrams

open scoped List

namespace PlaneTree

/-- Comparisons of two retained labels survive restriction of a frontier. -/
theorem before_filter_of_mem {o : List Nat} {S : Finset Nat} {a b : Nat}
    (before : Before o a b) (ha : a ∈ S) (hb : b ∈ S) :
    Before (o.filter (fun x => decide (x ∈ S))) a b := by
  have h := (show [a, b] <+ o from before).filter (fun x => decide (x ∈ S))
  simpa [Before, ha, hb] using h

theorem nodup_of_mem_restrictedFrontiers {t : PlaneTree} {S : Finset Nat}
    (ht : t.leafOrder.Nodup) {o : List Nat} (h : o ∈ t.restrictedFrontiers S) :
    o.Nodup := by
  obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
  exact ((mem_frontiers_perm horiginal).nodup_iff.mpr ht).filter _

/-- A cut still has one uniform direction when only selected leaves remain. -/
theorem restricted_orientation_at_cut {t : PlaneTree} {S : Finset Nat}
    {o : List Nat} {cut : ForkCut} (h : o ∈ t.restrictedFrontiers S)
    (hcut : cut ∈ t.forkCuts) :
    (∀ a ∈ cut.1 ∩ S, ∀ b ∈ cut.2 ∩ S, Before o a b) ∨
      ∀ a ∈ cut.1 ∩ S, ∀ b ∈ cut.2 ∩ S, Before o b a := by
  obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
  rcases frontier_orientation_at_cut horiginal hcut with forward | backward
  · refine Or.inl (fun a ha b hb => ?_)
    obtain ⟨ha', haS⟩ := Finset.mem_inter.mp ha
    obtain ⟨hb', hbS⟩ := Finset.mem_inter.mp hb
    exact before_filter_of_mem (forward a ha' b hb') haS hbS
  · refine Or.inr (fun a ha b hb => ?_)
    obtain ⟨ha', haS⟩ := Finset.mem_inter.mp ha
    obtain ⟨hb', hbS⟩ := Finset.mem_inter.mp hb
    exact before_filter_of_mem (backward a ha' b hb') hbS haS

/-- A partition whose comparisons all point the same way is a concatenation
of the two corresponding filtered lists. -/
theorem eq_filter_append_of_before {o : List Nat} (hn : o.Nodup) {A B : Finset Nat}
    (disj : Disjoint A B) (covers : ∀ a ∈ o, a ∈ A ∨ a ∈ B)
    (forward : ∀ a ∈ A, ∀ b ∈ B, Before o a b) :
    o = o.filter (fun a => decide (a ∈ A)) ++ o.filter (fun b => decide (b ∈ B)) := by
  let l := o.filter (fun a => decide (a ∈ A))
  let r := o.filter (fun b => decide (b ∈ B))
  have hl {a : Nat} : a ∈ l ↔ a ∈ o ∧ a ∈ A := by simp [l]
  have hr {b : Nat} : b ∈ r ↔ b ∈ o ∧ b ∈ B := by simp [r]
  have hn' : (l ++ r).Nodup := by
    refine List.nodup_append.mpr ⟨hn.filter _, hn.filter _, ?_⟩
    rintro a ha _ hb rfl
    exact Finset.disjoint_left.mp disj (hl.mp ha).2 (hr.mp hb).2
  have hp : o.Perm (l ++ r) := by
    apply (List.perm_ext_iff_of_nodup hn hn').mpr
    intro x
    simp only [List.mem_append, hl, hr]
    exact ⟨fun h => (covers x h).imp (fun hx => ⟨h, hx⟩) (fun hx => ⟨h, hx⟩),
      fun h => h.elim And.left And.left⟩
  apply Before.eq_of_perm hp hn'
  intro a b hab
  rcases covers a hab.mem_left with ha | ha <;> rcases covers b hab.mem_right with hb | hb
  · exact (before_filter_of_mem hab ha hb).mono (List.sublist_append_left l r)
  · exact Before.of_append (hl.mpr ⟨hab.mem_left, ha⟩) (hr.mpr ⟨hab.mem_right, hb⟩)
  · exact (Before.asymm hn hab (forward b hb a ha)).elim
  · exact (before_filter_of_mem hab ha hb).mono (List.sublist_append_right l r)

/-- Uniform cut orientations characterize frontiers among permutations of
the labelled leaves. -/
theorem mem_frontiers_of_uniform_cuts {t : PlaneTree} (unique : t.leafOrder.Nodup)
    {o : List Nat} (permutation : o.Perm t.leafOrder)
    (oriented : ∀ cut ∈ t.forkCuts, ForwardAt o cut ∨ BackwardAt o cut) :
    o ∈ t.frontiers := by
  induction t generalizing o with
  | leaf a =>
      have h : o = [a] := List.perm_singleton.mp permutation
      simp [frontiers, h]
  | fork left right ihL ihR =>
      have hn := permutation.nodup_iff.mpr unique
      have uniqueChildren := List.nodup_append.mp unique
      let L := left.leafLabels
      let R := right.leafLabels
      let l := o.filter (fun a => decide (a ∈ L))
      let r := o.filter (fun a => decide (a ∈ R))
      have cutMem : (L, R) ∈ (PlaneTree.fork left right).forkCuts :=
        mem_forkCuts_fork.mpr (Or.inl rfl)
      have disj : Disjoint L R := forkCut_children_disjoint unique cutMem
      have covers : ∀ a ∈ o, a ∈ L ∨ a ∈ R := by
        intro a ha
        simpa [leafOrder, L, R, leafLabels] using permutation.mem_iff.mp ha
      have permLeft : l.Perm left.leafOrder := by
        apply (List.perm_ext_iff_of_nodup (hn.filter _) uniqueChildren.1).mpr
        intro a
        constructor
        · intro h
          simpa [L, leafLabels] using (List.mem_filter.mp h).2
        · intro h
          refine List.mem_filter.mpr ⟨permutation.mem_iff.mpr (List.mem_append_left _ h), ?_⟩
          simpa [L, leafLabels]
      have permRight : r.Perm right.leafOrder := by
        apply (List.perm_ext_iff_of_nodup (hn.filter _) uniqueChildren.2.1).mpr
        intro a
        constructor
        · intro h
          simpa [R, leafLabels] using (List.mem_filter.mp h).2
        · intro h
          refine List.mem_filter.mpr ⟨permutation.mem_iff.mpr (List.mem_append_right _ h), ?_⟩
          simpa [R, leafLabels]
      have lift {S : Finset Nat} {sub : PlaneTree} (hsub : sub.leafLabels ⊆ S)
          (hCuts : sub.forkCuts ⊆ (PlaneTree.fork left right).forkCuts) :
          ∀ cut ∈ sub.forkCuts, ForwardAt (o.filter (fun a => decide (a ∈ S))) cut ∨
            BackwardAt (o.filter (fun a => decide (a ∈ S))) cut := by
        intro cut hcut
        have hle := forkCut_subset hcut
        have h₁ : cut.1 ⊆ S := fun _ h => hsub (hle (Finset.mem_union.mpr (Or.inl h)))
        have h₂ : cut.2 ⊆ S := fun _ h => hsub (hle (Finset.mem_union.mpr (Or.inr h)))
        exact (oriented cut (hCuts hcut)).imp
          (fun f a ha b hb => before_filter_of_mem (f a ha b hb) (h₁ ha) (h₂ hb))
          (fun f a ha b hb => before_filter_of_mem (f a ha b hb) (h₂ hb) (h₁ ha))
      have lowerL : l ∈ left.frontiers :=
        ihL uniqueChildren.1 permLeft
          (lift (fun _ h => h) (fun _ h => mem_forkCuts_fork.mpr (Or.inr (Or.inl h))))
      have lowerR : r ∈ right.frontiers :=
        ihR uniqueChildren.2.1 permRight
          (lift (fun _ h => h) (fun _ h => mem_forkCuts_fork.mpr (Or.inr (Or.inr h))))
      apply mem_frontiers_fork.mpr
      refine ⟨l, lowerL, r, lowerR, ?_⟩
      rcases oriented (L, R) cutMem with h | h
      · exact Or.inl (eq_filter_append_of_before hn disj covers h).symm
      · exact Or.inr (eq_filter_append_of_before hn disj.symm
          (fun a ha => (covers a ha).symm) (fun b hb a ha => h a ha b hb)).symm

/-- A set contains labels on both sides of a prescribed partition. -/
def Mixed (A B C : Finset Nat) : Prop := (C ∩ A).Nonempty ∧ (C ∩ B).Nonempty

theorem Mixed.mono {A B C D : Finset Nat} (h : Mixed A B C) (incl : C ⊆ D) :
    Mixed A B D :=
  ⟨h.1.mono fun _ hx => Finset.mem_inter.mpr ⟨incl (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩,
    h.2.mono fun _ hx => Finset.mem_inter.mpr ⟨incl (Finset.mem_inter.mp hx).1,
      (Finset.mem_inter.mp hx).2⟩⟩

/-- In the absence of a fork with two mixed children, the mixed nodes form
one chain. Two leaves chosen at its bottom belong to every mixed node. -/
theorem exists_mixed_chain_anchors (t : PlaneTree) (A B : Finset Nat)
    (mixed : Mixed A B t.leafLabels)
    (noTwo : ∀ cut ∈ t.forkCuts, ¬ (Mixed A B cut.1 ∧ Mixed A B cut.2)) :
    ∃ a ∈ t.leafLabels ∩ A, ∃ b ∈ t.leafLabels ∩ B,
      ∀ cut ∈ t.forkCuts, Mixed A B (cut.1 ∪ cut.2) →
        a ∈ cut.1 ∪ cut.2 ∧ b ∈ cut.1 ∪ cut.2 := by
  induction t with
  | leaf a =>
      obtain ⟨x, hx⟩ := mixed.1
      obtain ⟨y, hy⟩ := mixed.2
      exact ⟨x, hx, y, hy, fun _ h => (show False from by simp [forkCuts] at h).elim⟩
  | fork left right ihL ihR =>
      let L := left.leafLabels
      let R := right.leafLabels
      have hroot : (L, R) ∈ (PlaneTree.fork left right).forkCuts :=
        mem_forkCuts_fork.mpr (Or.inl rfl)
      have mixedChildL {cut : ForkCut} (hc : cut ∈ left.forkCuts)
          (m : Mixed A B (cut.1 ∪ cut.2)) : Mixed A B L := m.mono (forkCut_subset hc)
      have mixedChildR {cut : ForkCut} (hc : cut ∈ right.forkCuts)
          (m : Mixed A B (cut.1 ∪ cut.2)) : Mixed A B R := m.mono (forkCut_subset hc)
      by_cases hl : Mixed A B L
      · have hr : ¬ Mixed A B R := fun h => noTwo _ hroot ⟨hl, h⟩
        obtain ⟨a, ha, b, hb, anchor⟩ := ihL hl
          (fun cut h => noTwo cut (mem_forkCuts_fork.mpr (Or.inr (Or.inl h))))
        refine ⟨a, ?_, b, ?_, ?_⟩
        · exact Finset.mem_inter.mpr ⟨by simpa [L, R] using
            (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp ha).1) : a ∈ L ∪ R),
            (Finset.mem_inter.mp ha).2⟩
        · exact Finset.mem_inter.mpr ⟨by simpa [L, R] using
            (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hb).1) : b ∈ L ∪ R),
            (Finset.mem_inter.mp hb).2⟩
        · intro cut hcut hm
          rcases mem_forkCuts_fork.mp hcut with rfl | hleft | hright
          · exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp ha).1),
              Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hb).1)⟩
          · exact anchor cut hleft hm
          · exact (hr (mixedChildR hright hm)).elim
      · by_cases hr : Mixed A B R
        · obtain ⟨a, ha, b, hb, anchor⟩ := ihR hr
            (fun cut h => noTwo cut (mem_forkCuts_fork.mpr (Or.inr (Or.inr h))))
          refine ⟨a, ?_, b, ?_, ?_⟩
          · exact Finset.mem_inter.mpr ⟨by simpa [L, R] using
              (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp ha).1) : a ∈ L ∪ R),
              (Finset.mem_inter.mp ha).2⟩
          · exact Finset.mem_inter.mpr ⟨by simpa [L, R] using
              (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hb).1) : b ∈ L ∪ R),
              (Finset.mem_inter.mp hb).2⟩
          · intro cut hcut hm
            rcases mem_forkCuts_fork.mp hcut with rfl | hleft | hright
            · exact ⟨Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp ha).1),
                Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hb).1)⟩
            · exact (hl (mixedChildL hleft hm)).elim
            · exact anchor cut hright hm
        · obtain ⟨a, ha⟩ := mixed.1
          obtain ⟨b, hb⟩ := mixed.2
          refine ⟨a, ha, b, hb, ?_⟩
          intro cut hcut hm
          rcases mem_forkCuts_fork.mp hcut with rfl | hleft | hright
          · exact ⟨by simpa using (Finset.mem_inter.mp ha).1,
              by simpa using (Finset.mem_inter.mp hb).1⟩
          · exact (hl (mixedChildL hleft hm)).elim
          · exact (hr (mixedChildR hright hm)).elim

theorem mem_of_restricted_frontier {t : PlaneTree} {S : Finset Nat}
    {o : List Nat} (h : o ∈ t.restrictedFrontiers S) {a : Nat} :
    a ∈ o ↔ a ∈ t.leafLabels ∧ a ∈ S := by
  obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
  simp [leafLabels, (mem_frontiers_perm horiginal).mem_iff]

private theorem subset_color_of_not_mixed {A B C : Finset Nat} (cover : C ⊆ A ∪ B)
    (notMixed : ¬ Mixed A B C) : C ⊆ A ∨ C ⊆ B := by
  by_cases left : (C ∩ A).Nonempty
  · refine Or.inl (fun x hx => ?_)
    rcases Finset.mem_union.mp (cover hx) with ha | hb
    · exact ha
    · exact (notMixed ⟨left, ⟨x, Finset.mem_inter.mpr ⟨hx, hb⟩⟩⟩).elim
  · refine Or.inr (fun x hx => ?_)
    rcases Finset.mem_union.mp (cover hx) with ha | hb
    · exact (left ⟨x, Finset.mem_inter.mpr ⟨hx, ha⟩⟩).elim
    · exact hb

/-- In a tree with no fork having two mixed children, the two selected
anchors suffice to prescribe an order with all A-leaves before all B-leaves. -/
theorem exists_anchors_for_frontier_append (t : PlaneTree) (unique : t.leafOrder.Nodup)
    {A B : Finset Nat} (disj : Disjoint A B) (cover : t.leafLabels ⊆ A ∪ B)
    (mixed : Mixed A B t.leafLabels)
    (noTwo : ∀ cut ∈ t.forkCuts, ¬ (Mixed A B cut.1 ∧ Mixed A B cut.2)) :
    ∃ a ∈ t.leafLabels ∩ A, ∃ b ∈ t.leafLabels ∩ B, ∀ u v : List Nat,
      (u ++ [b]) ∈ t.restrictedFrontiers (insert b A) →
      ([a] ++ v) ∈ t.restrictedFrontiers (insert a B) →
      (u ++ v) ∈ t.frontiers := by
  obtain ⟨a, aMem, b, bMem, anchors⟩ := exists_mixed_chain_anchors t A B mixed noTwo
  refine ⟨a, aMem, b, bMem, ?_⟩
  intro u v hU hV
  have aA := (Finset.mem_inter.mp aMem).2
  have bB := (Finset.mem_inter.mp bMem).2
  have bNotA : b ∉ A := fun h => Finset.disjoint_left.mp disj h bB
  have aNotB : a ∉ B := fun h => Finset.disjoint_left.mp disj aA h
  have nU := nodup_of_mem_restrictedFrontiers unique hU
  have nV := nodup_of_mem_restrictedFrontiers unique hV
  have bNotU : b ∉ u := by
    intro hb
    exact (List.nodup_append.mp nU).2.2 b hb b (by simp) rfl
  have aNotV : a ∉ v := by
    intro ha
    exact (List.nodup_append.mp nV).2.2 a (by simp) a ha rfl
  have memU {x : Nat} : x ∈ u ↔ x ∈ t.leafLabels ∧ x ∈ A := by
    constructor
    · intro huo
      obtain ⟨hx, hx'⟩ := (mem_of_restricted_frontier hU).mp (List.mem_append_left _ huo)
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact (bNotU huo).elim
      · exact ⟨hx, hx'⟩
    · rintro ⟨hx, hxA⟩
      have h := (mem_of_restricted_frontier hU).mpr
        ⟨hx, Finset.mem_insert.mpr (Or.inr hxA)⟩
      rcases List.mem_append.mp h with hu | hu
      · exact hu
      · have : x = b := by simpa using hu
        exact (bNotA (this ▸ hxA)).elim
  have memV {x : Nat} : x ∈ v ↔ x ∈ t.leafLabels ∧ x ∈ B := by
    constructor
    · intro hvo
      obtain ⟨hx, hx'⟩ := (mem_of_restricted_frontier hV).mp (List.mem_append_right _ hvo)
      rcases Finset.mem_insert.mp hx' with rfl | hx'
      · exact (aNotV hvo).elim
      · exact ⟨hx, hx'⟩
    · rintro ⟨hx, hxB⟩
      have h := (mem_of_restricted_frontier hV).mpr
        ⟨hx, Finset.mem_insert.mpr (Or.inr hxB)⟩
      rcases List.mem_append.mp h with hu | hu
      · have : x = a := by simpa using hu
        exact (aNotB (this ▸ hxB)).elim
      · exact hu
  have outputNodup : (u ++ v).Nodup := by
    refine List.nodup_append.mpr ⟨(List.nodup_append.mp nU).1,
      (List.nodup_append.mp nV).2.1, ?_⟩
    rintro x hx _ hy rfl
    exact Finset.disjoint_left.mp disj (memU.mp hx).2 (memV.mp hy).2
  have outputPerm : (u ++ v).Perm t.leafOrder := by
    apply (List.perm_ext_iff_of_nodup outputNodup unique).mpr
    intro x
    simp only [List.mem_append, memU, memV, leafLabels, List.mem_toFinset]
    refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
    exact (Finset.mem_union.mp (cover (List.mem_toFinset.mpr hx))).imp
      (fun h => ⟨hx, h⟩) (fun h => ⟨hx, h⟩)
  have filterU : (u ++ [b]).filter (fun x => decide (x ∈ A)) = u := by
    have allU : u.filter (fun x => decide (x ∈ A)) = u :=
      List.filter_eq_self.mpr (fun x h => by simpa using (memU.mp h).2)
    simp [List.filter_append, allU, bNotA]
  have filterV : ([a] ++ v).filter (fun x => decide (x ∈ B)) = v := by
    have allV : v.filter (fun x => decide (x ∈ B)) = v :=
      List.filter_eq_self.mpr (fun x h => by simpa using (memV.mp h).2)
    simp [allV, aNotB]
  have liftA {x y : Nat} (h : Before (u ++ [b]) x y) (hx : x ∈ A) (hy : y ∈ A) :
      Before (u ++ v) x y := by
    have filtered := before_filter_of_mem h hx hy
    rw [filterU] at filtered
    exact filtered.mono (List.sublist_append_left u v)
  have liftB {x y : Nat} (h : Before ([a] ++ v) x y) (hx : x ∈ B) (hy : y ∈ B) :
      Before (u ++ v) x y := by
    have filtered := before_filter_of_mem h hx hy
    rw [filterV] at filtered
    exact filtered.mono (List.sublist_append_right u v)
  apply mem_frontiers_of_uniform_cuts unique outputPerm
  intro cut hcut
  have below := forkCut_subset hcut
  have leavesL : cut.1 ⊆ t.leafLabels :=
    fun _ h => below (Finset.mem_union.mpr (Or.inl h))
  have leavesR : cut.2 ⊆ t.leafLabels :=
    fun _ h => below (Finset.mem_union.mpr (Or.inr h))
  have iu {x : Nat} {C : Finset Nat} (h : x ∈ C) (hx : x ∈ A) :
      x ∈ C ∩ insert b A := Finset.mem_inter.mpr ⟨h, Finset.mem_insert.mpr (Or.inr hx)⟩
  have iv {x : Nat} {C : Finset Nat} (h : x ∈ C) (hx : x ∈ B) :
      x ∈ C ∩ insert a B := Finset.mem_inter.mpr ⟨h, Finset.mem_insert.mpr (Or.inr hx)⟩
  have dirU := restricted_orientation_at_cut hU hcut
  have dirV := restricted_orientation_at_cut hV hcut
  have bothNonempty := forkCut_children_nonempty hcut
  by_cases m : Mixed A B (cut.1 ∪ cut.2)
  · obtain ⟨aCut, bCut⟩ := anchors cut hcut m
    have forceA (pure : cut.1 ⊆ A) : ForwardAt (u ++ v) cut := by
      obtain ⟨x, hx⟩ := bothNonempty.1
      have bR := (Finset.mem_union.mp bCut).resolve_left (fun h => bNotA (pure h))
      have anchorR : b ∈ cut.2 ∩ insert b A := by simp [bR]
      have forward := dirU.resolve_right (fun backward => Before.asymm nU
        (Before.of_append (memU.mpr ⟨leavesL hx, pure hx⟩) (by simp))
        (backward x (iu hx (pure hx)) b anchorR))
      intro x hx y hy
      rcases Finset.mem_union.mp (cover (leavesR hy)) with hyA | hyB
      · exact liftA (forward x (iu hx (pure hx)) y (iu hy hyA)) (pure hx) hyA
      · exact Before.of_append (memU.mpr ⟨leavesL hx, pure hx⟩) (memV.mpr ⟨leavesR hy, hyB⟩)
    have forceB (pure : cut.1 ⊆ B) : BackwardAt (u ++ v) cut := by
      obtain ⟨x, hx⟩ := bothNonempty.1
      have aR := (Finset.mem_union.mp aCut).resolve_left (fun h => aNotB (pure h))
      have anchorR : a ∈ cut.2 ∩ insert a B := by simp [aR]
      have backward := dirV.resolve_left (fun forward => Before.asymm nV
        (Before.of_append (by simp) (memV.mpr ⟨leavesL hx, pure hx⟩))
        (forward x (iv hx (pure hx)) a anchorR))
      intro x hx y hy
      rcases Finset.mem_union.mp (cover (leavesR hy)) with hyA | hyB
      · exact Before.of_append (memU.mpr ⟨leavesR hy, hyA⟩) (memV.mpr ⟨leavesL hx, pure hx⟩)
      · exact liftB (backward x (iv hx (pure hx)) y (iv hy hyB)) hyB (pure hx)
    have forceRightA (pure : cut.2 ⊆ A) : BackwardAt (u ++ v) cut := by
      obtain ⟨y, hy⟩ := bothNonempty.2
      have bL := (Finset.mem_union.mp bCut).resolve_right (fun h => bNotA (pure h))
      have anchorL : b ∈ cut.1 ∩ insert b A := by simp [bL]
      have backward := dirU.resolve_left (fun forward => Before.asymm nU
        (Before.of_append (memU.mpr ⟨leavesR hy, pure hy⟩) (by simp))
        (forward b anchorL y (iu hy (pure hy))))
      intro x hx y hy
      rcases Finset.mem_union.mp (cover (leavesL hx)) with hxA | hxB
      · exact liftA (backward x (iu hx hxA) y (iu hy (pure hy))) (pure hy) hxA
      · exact Before.of_append (memU.mpr ⟨leavesR hy, pure hy⟩) (memV.mpr ⟨leavesL hx, hxB⟩)
    have forceRightB (pure : cut.2 ⊆ B) : ForwardAt (u ++ v) cut := by
      obtain ⟨y, hy⟩ := bothNonempty.2
      have aL := (Finset.mem_union.mp aCut).resolve_right (fun h => aNotB (pure h))
      have anchorL : a ∈ cut.1 ∩ insert a B := by simp [aL]
      have forward := dirV.resolve_right (fun backward => Before.asymm nV
        (Before.of_append (by simp) (memV.mpr ⟨leavesR hy, pure hy⟩))
        (backward a anchorL y (iv hy (pure hy))))
      intro x hx y hy
      rcases Finset.mem_union.mp (cover (leavesL hx)) with hxA | hxB
      · exact Before.of_append (memU.mpr ⟨leavesL hx, hxA⟩) (memV.mpr ⟨leavesR hy, pure hy⟩)
      · exact liftB (forward x (iv hx hxB) y (iv hy (pure hy))) hxB (pure hy)
    by_cases mm : Mixed A B cut.1
    · exact (subset_color_of_not_mixed (fun _ h => cover (leavesR h))
        (fun mr => noTwo cut hcut ⟨mm, mr⟩)).elim (fun h => Or.inr (forceRightA h))
          (fun h => Or.inl (forceRightB h))
    · exact (subset_color_of_not_mixed (fun _ h => cover (leavesL h)) mm).elim
        (fun h => Or.inl (forceA h)) (fun h => Or.inr (forceB h))
  · have allCut : cut.1 ∪ cut.2 ⊆ A ∪ B := fun _ h => cover (below h)
    rcases subset_color_of_not_mixed allCut m with pure | pure
    · have hL : cut.1 ⊆ A := fun _ h => pure (Finset.mem_union.mpr (Or.inl h))
      have hR : cut.2 ⊆ A := fun _ h => pure (Finset.mem_union.mpr (Or.inr h))
      exact dirU.imp (fun f x hx y hy => liftA (f x (iu hx (hL hx)) y (iu hy (hR hy))) (hL hx) (hR hy))
        (fun r x hx y hy => liftA (r x (iu hx (hL hx)) y (iu hy (hR hy))) (hR hy) (hL hx))
    · have hL : cut.1 ⊆ B := fun _ h => pure (Finset.mem_union.mpr (Or.inl h))
      have hR : cut.2 ⊆ B := fun _ h => pure (Finset.mem_union.mpr (Or.inr h))
      exact dirV.imp (fun f x hx y hy => liftB (f x (iv hx (hL hx)) y (iv hy (hR hy))) (hL hx) (hR hy))
        (fun r x hx y hy => liftB (r x (iv hx (hL hx)) y (iv hy (hR hy))) (hR hy) (hL hx))

theorem mem_restrictedFrontiers_fork {left right : PlaneTree} {S : Finset Nat}
    {o : List Nat} :
    o ∈ (PlaneTree.fork left right).restrictedFrontiers S ↔
      ∃ l ∈ left.restrictedFrontiers S, ∃ r ∈ right.restrictedFrontiers S,
        l ++ r = o ∨ r ++ l = o := by
  constructor
  · intro h
    obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨l, hl, r, hr, horder⟩ := mem_frontiers_fork.mp horiginal
    refine ⟨_, Finset.mem_image_of_mem _ hl, _, Finset.mem_image_of_mem _ hr, ?_⟩
    exact horder.imp (fun h => by simp [← h, List.filter_append])
      (fun h => by simp [← h, List.filter_append])
  · rintro ⟨l, hl, r, hr, horder⟩
    obtain ⟨ll, hll, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨rr, hrr, rfl⟩ := Finset.mem_image.mp hr
    rcases horder with h | h
    · exact Finset.mem_image.mpr ⟨ll ++ rr, mem_frontiers_fork.mpr
        ⟨ll, hll, rr, hrr, Or.inl rfl⟩, by simpa only [List.filter_append] using h⟩
    · exact Finset.mem_image.mpr ⟨rr ++ ll, mem_frontiers_fork.mpr
        ⟨ll, hll, rr, hrr, Or.inr rfl⟩, by simpa only [List.filter_append] using h⟩

theorem filter_mem_restrictedFrontiers_of_subset {t : PlaneTree} {S Q : Finset Nat}
    (subset : Q ⊆ S) {o : List Nat} (h : o ∈ t.restrictedFrontiers S) :
    o.filter (fun a => decide (a ∈ Q)) ∈ t.restrictedFrontiers Q := by
  obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨original, horiginal, ?_⟩
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  by_cases ha : a ∈ Q
  · simp [ha, subset ha]
  · simp [ha]

theorem restrictedFrontiers_eq_frontiers_of_covers {t : PlaneTree} {S : Finset Nat}
    (covers : t.leafLabels ⊆ S) : t.restrictedFrontiers S = t.frontiers := by
  ext a
  have filterEq {o : List Nat} (ho : o ∈ t.frontiers) :
      o.filter (fun x => decide (x ∈ S)) = o := by
    refine List.filter_eq_self.mpr fun x hx => ?_
    exact decide_eq_true (covers (List.mem_toFinset.mpr ((mem_frontiers_perm ho).mem_iff.mp hx)))
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
    simpa [filterEq ho] using ho
  · exact fun h => Finset.mem_image.mpr ⟨a, h, filterEq h⟩

theorem eq_nil_of_restrictedFrontiers_disjoint {t : PlaneTree} {S : Finset Nat}
    (disj : Disjoint t.leafLabels S) {o : List Nat} (h : o ∈ t.restrictedFrontiers S) :
    o = [] := by
  cases o with
  | nil => rfl
  | cons a rest =>
      have ha := (mem_of_restricted_frontier h).mp (show a ∈ a :: rest by simp)
      exact (Finset.disjoint_left.mp disj ha.1 ha.2).elim

theorem eq_singleton_of_restrictedFrontiers_inter {t : PlaneTree} {S : Finset Nat}
    (unique : t.leafOrder.Nodup) {x : Nat} (only : t.leafLabels ∩ S = {x})
    {o : List Nat} (h : o ∈ t.restrictedFrontiers S) : o = [x] := by
  apply List.perm_singleton.mp
  apply (List.perm_ext_iff_of_nodup (nodup_of_mem_restrictedFrontiers unique h) (by simp)).mpr
  intro y
  rw [mem_of_restricted_frontier h, ← Finset.mem_inter, only]
  simp

theorem reverse_mem_restrictedFrontiers {t : PlaneTree} {S : Finset Nat}
    {o : List Nat} (h : o ∈ t.restrictedFrontiers S) :
    o.reverse ∈ t.restrictedFrontiers S := by
  obtain ⟨original, horiginal, rfl⟩ := Finset.mem_image.mp h
  refine Finset.mem_image.mpr ⟨_, reverse_mem_frontiers horiginal, ?_⟩
  exact List.filter_reverse

/-- Restriction to retained leaves can be performed before choosing a frontier. -/
theorem restrictedFrontiers_prune_subset {t pruned : PlaneTree} {S Q : Finset Nat}
    (hprune : t.prune S = some pruned) (incl : Q ⊆ S) :
    pruned.restrictedFrontiers Q = t.restrictedFrontiers Q := by
  have frontierEq : t.restrictedFrontiers S = pruned.frontiers := by
    rw [restrictedFrontiers_eq_prune, hprune]
    rfl
  ext order
  constructor
  · intro h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    rw [← frontierEq] at hl
    exact filter_mem_restrictedFrontiers_of_subset incl hl
  · intro h
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp h
    have hs : l.filter (fun a => decide (a ∈ S)) ∈ t.restrictedFrontiers S :=
      Finset.mem_image_of_mem _ hl
    rw [frontierEq] at hs
    refine Finset.mem_image.mpr ⟨_, hs, ?_⟩
    rw [List.filter_filter]
    apply List.filter_congr
    intro a _
    by_cases ha : a ∈ Q
    · simp [ha, incl ha]
    · simp [ha]

theorem exists_prune_of_nonempty_subset {t : PlaneTree} {S : Finset Nat}
    (included : S ⊆ t.leafLabels) (nonempty : S.Nonempty) :
    ∃ pruned, t.prune S = some pruned := by
  cases heq : t.prune S with
  | some t' => exact ⟨t', rfl⟩
  | none =>
      obtain ⟨a, ha⟩ := nonempty
      have retained : a ∈ t.leafOrder.filter (fun x => decide (x ∈ S)) :=
        List.mem_filter.mpr ⟨List.mem_toFinset.mp (included ha), decide_eq_true ha⟩
      rw [← leafOrder_prune, heq] at retained
      simp [emptyOrLeaves] at retained

theorem leafLabels_prune_of_subset {t pruned : PlaneTree} {S : Finset Nat}
    (included : S ⊆ t.leafLabels) (hprune : t.prune S = some pruned) :
    pruned.leafLabels = S := by
  have leafEq := leafOrder_prune t S
  rw [hprune] at leafEq
  change pruned.leafOrder = _ at leafEq
  ext a
  change a ∈ pruned.leafOrder.toFinset ↔ a ∈ S
  rw [leafEq]
  simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
  exact ⟨And.right, fun ha => ⟨List.mem_toFinset.mp (included ha), ha⟩⟩

theorem nodup_prune {t pruned : PlaneTree} {S : Finset Nat}
    (unique : t.leafOrder.Nodup) (hprune : t.prune S = some pruned) :
    pruned.leafOrder.Nodup := by
  have leafEq := leafOrder_prune t S
  rw [hprune] at leafEq
  change pruned.leafOrder = _ at leafEq
  rw [leafEq]
  exact unique.filter _

theorem restrictedFrontiers_congr_on_labels {t : PlaneTree} {S Q : Finset Nat}
    (same : ∀ a ∈ t.leafLabels, a ∈ S ↔ a ∈ Q) :
    t.restrictedFrontiers S = t.restrictedFrontiers Q := by
  have filters {o : List Nat} (h : o ∈ t.frontiers) :
      o.filter (fun a => decide (a ∈ S)) = o.filter (fun a => decide (a ∈ Q)) := by
    apply List.filter_congr
    intro a ha
    have aT : a ∈ t.leafLabels := List.mem_toFinset.mpr ((mem_frontiers_perm h).mem_iff.mp ha)
    by_cases hS : a ∈ S
    · simp [hS, (same a aT).mp hS]
    · have hQ : a ∉ Q := fun h => hS ((same a aT).mpr h)
      simp [hS, hQ]
  ext order
  constructor
  · intro h
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨o, ho, (filters ho).symm⟩
  · intro h
    obtain ⟨o, ho, rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_image.mpr ⟨o, ho, filters ho⟩

theorem mem_left_restricted_of_fork {left right : PlaneTree} {S : Finset Nat}
    (disj : Disjoint right.leafLabels S) {o : List Nat}
    (h : o ∈ (PlaneTree.fork left right).restrictedFrontiers S) : o ∈ left.restrictedFrontiers S := by
  obtain ⟨l, hl, r, hr, horder⟩ := mem_restrictedFrontiers_fork.mp h
  have nilEq := eq_nil_of_restrictedFrontiers_disjoint disj hr
  have : l = o := horder.elim (fun h => by simpa [nilEq] using h) (fun h => by simpa [nilEq] using h)
  exact this ▸ hl

theorem mem_right_restricted_of_fork {left right : PlaneTree} {S : Finset Nat}
    (disj : Disjoint left.leafLabels S) {o : List Nat}
    (h : o ∈ (PlaneTree.fork left right).restrictedFrontiers S) : o ∈ right.restrictedFrontiers S := by
  obtain ⟨l, hl, r, hr, horder⟩ := mem_restrictedFrontiers_fork.mp h
  have nilEq := eq_nil_of_restrictedFrontiers_disjoint disj hl
  have : r = o := horder.elim (fun h => by simpa [nilEq] using h) (fun h => by simpa [nilEq] using h)
  exact this ▸ hr

/-- A restriction occupying only one root branch on each side is planar
exactly when the restriction of those two branches is planar. -/
theorem restrictedFrontiers_fork_eq_left {left right : PlaneTree} {S : Finset Nat}
    (disj : Disjoint right.leafLabels S) :
    (PlaneTree.fork left right).restrictedFrontiers S = left.restrictedFrontiers S := by
  ext o
  refine ⟨mem_left_restricted_of_fork disj, fun h => ?_⟩
  have hr : right.leafOrder.filter (fun x => decide (x ∈ S)) ∈ right.restrictedFrontiers S :=
    Finset.mem_image_of_mem _ right.leafOrder_mem_frontiers
  have nilEq := eq_nil_of_restrictedFrontiers_disjoint disj hr
  exact mem_restrictedFrontiers_fork.mpr ⟨o, h, _, hr, Or.inl (by simp [nilEq])⟩

theorem restrictedFrontiers_fork_eq_right {left right : PlaneTree} {S : Finset Nat}
    (disj : Disjoint left.leafLabels S) :
    (PlaneTree.fork left right).restrictedFrontiers S = right.restrictedFrontiers S := by
  ext o
  refine ⟨mem_right_restricted_of_fork disj, fun h => ?_⟩
  have hl : left.leafOrder.filter (fun x => decide (x ∈ S)) ∈ left.restrictedFrontiers S :=
    Finset.mem_image_of_mem _ left.leafOrder_mem_frontiers
  have nilEq := eq_nil_of_restrictedFrontiers_disjoint disj hl
  exact mem_restrictedFrontiers_fork.mpr ⟨_, hl, o, h, Or.inl (by simp [nilEq])⟩

/-- In the first corner restriction, the single leaf in the second branch
can be placed after the whole frontier of the first branch. -/
theorem exists_corner_order_last {left right other : PlaneTree} {S : Finset Nat}
    (unique : right.leafOrder.Nodup) {b : Nat} (exactOne : right.leafLabels ∩ S = {b})
    (cover : left.leafLabels ⊆ S)
    (common : ((PlaneTree.fork left right).restrictedFrontiers S ∩
      other.restrictedFrontiers S).Nonempty) :
    ∃ u ∈ left.frontiers, u ++ [b] ∈ other.restrictedFrontiers S := by
  obtain ⟨o, ho⟩ := common
  obtain ⟨hoL, hoR⟩ := Finset.mem_inter.mp ho
  obtain ⟨l, hl, r, hr, horder⟩ := mem_restrictedFrontiers_fork.mp hoL
  rw [restrictedFrontiers_eq_frontiers_of_covers cover] at hl
  have one := eq_singleton_of_restrictedFrontiers_inter unique exactOne hr
  subst r
  rcases horder with h | h
  · exact ⟨l, hl, h ▸ hoR⟩
  · exact ⟨l.reverse, reverse_mem_frontiers hl, by
      simpa [← h, List.reverse_append] using reverse_mem_restrictedFrontiers hoR⟩

theorem exists_corner_order_first {left right other : PlaneTree} {S : Finset Nat}
    (unique : left.leafOrder.Nodup) {a : Nat} (exactOne : left.leafLabels ∩ S = {a})
    (cover : right.leafLabels ⊆ S)
    (common : ((PlaneTree.fork left right).restrictedFrontiers S ∩
      other.restrictedFrontiers S).Nonempty) :
    ∃ v ∈ right.frontiers, [a] ++ v ∈ other.restrictedFrontiers S := by
  obtain ⟨o, ho⟩ := common
  obtain ⟨hoL, hoR⟩ := Finset.mem_inter.mp ho
  obtain ⟨l, hl, r, hr, horder⟩ := mem_restrictedFrontiers_fork.mp hoL
  rw [restrictedFrontiers_eq_frontiers_of_covers cover] at hr
  have one := eq_singleton_of_restrictedFrontiers_inter unique exactOne hl
  subst l
  rcases horder with h | h
  · exact ⟨r, hr, h ▸ hoR⟩
  · exact ⟨r.reverse, reverse_mem_frontiers hr, by
      simpa [← h, List.reverse_append] using reverse_mem_restrictedFrontiers hoR⟩

private theorem split_between_distinct_ends {a d : Nat} (hne : a ≠ d)
    {l r : List Nat} (together : [a] ++ l = r ++ [d]) :
    ∃ w, l = w ++ [d] ∧ r = [a] ++ w := by
  cases r with
  | nil => exact (hne (List.cons.inj (by simpa using together)).1).elim
  | cons b r =>
      have h := List.cons.inj (show a :: l = b :: (r ++ [d]) from together)
      exact ⟨r, h.2, by simp [h.1]⟩

/-- The two singleton anchors are at opposite ends of a common middle
restriction, so mirroring puts them in the specified order. -/
theorem exists_middle_anchored_order {lA lMD rAM rD : PlaneTree} {S : Finset Nat}
    (uniqueL : lA.leafOrder.Nodup) (uniqueR : rD.leafOrder.Nodup) {a d : Nat} (hne : a ≠ d)
    (oneL : lA.leafLabels ∩ S = {a}) (oneR : rD.leafLabels ∩ S = {d})
    (common : ((PlaneTree.fork lA lMD).restrictedFrontiers S ∩
      (PlaneTree.fork rAM rD).restrictedFrontiers S).Nonempty) :
    ∃ w, w ++ [d] ∈ lMD.restrictedFrontiers S ∧ [a] ++ w ∈ rAM.restrictedFrontiers S := by
  obtain ⟨o, ho⟩ := common
  obtain ⟨hoL, hoR⟩ := Finset.mem_inter.mp ho
  obtain ⟨l, hl, middleL, hmL, orderL⟩ := mem_restrictedFrontiers_fork.mp hoL
  obtain ⟨middleR, hmR, r, hr, orderR⟩ := mem_restrictedFrontiers_fork.mp hoR
  have lEq := eq_singleton_of_restrictedFrontiers_inter uniqueL oneL hl
  have rEq := eq_singleton_of_restrictedFrontiers_inter uniqueR oneR hr
  subst l
  subst r
  rcases orderL with startA | endA <;> rcases orderR with endD | startD
  · obtain ⟨w, hwL, hwR⟩ := split_between_distinct_ends hne (startA.trans endD.symm)
    exact ⟨w, hwL ▸ hmL, hwR ▸ hmR⟩
  · exact (hne (List.cons.inj (startA.trans startD.symm)).1).elim
  · have eq := congrArg List.getLast? (endA.trans endD.symm)
    exact (hne (by simpa using eq)).elim
  · have eq := congrArg List.reverse (endA.trans startD.symm)
    have revEq : [a] ++ middleL.reverse = middleR.reverse ++ [d] := by
      simpa [List.reverse_append] using eq
    obtain ⟨w, hwL, hwR⟩ := split_between_distinct_ends hne revEq
    exact ⟨w, hwL ▸ reverse_mem_restrictedFrontiers hmL,
      hwR ▸ reverse_mem_restrictedFrontiers hmR⟩

/-- Reversing just the top reference fork preserves the available layouts. -/
def flipTop : PlaneTree → Bool → PlaneTree
  | .fork l r, true => .fork r l
  | t, _ => t

theorem frontiers_flipTop (t : PlaneTree) (flip : Bool) :
    (t.flipTop flip).frontiers = t.frontiers := by
  cases flip with
  | false => cases t <;> rfl
  | true =>
    cases t with
    | leaf a => rfl
    | fork l r =>
      change (PlaneTree.fork r l).frontiers = (PlaneTree.fork l r).frontiers
      ext order
      rw [mem_frontiers_fork, mem_frontiers_fork]
      constructor <;> rintro ⟨a, ha, b, hb, eq⟩ <;> exact ⟨b, hb, a, ha, eq.symm⟩

theorem leafOrder_perm_flipTop (t : PlaneTree) (flip : Bool) :
    (t.flipTop flip).leafOrder.Perm t.leafOrder := by
  apply mem_frontiers_perm
  rw [← t.frontiers_flipTop flip]
  exact leafOrder_mem_frontiers _

end PlaneTree

namespace Tanglegram

/-- Change the root reference directions without changing the tanglegram's orders. -/
def flipTop (T : Tanglegram) (left right : Bool) : Tanglegram where
  left := T.left.flipTop left
  right := T.right.flipTop right
  leftNodup := (T.left.leafOrder_perm_flipTop left).nodup_iff.mpr T.leftNodup
  rightNodup := (T.right.leafOrder_perm_flipTop right).nodup_iff.mpr T.rightNodup
  sameLabels := (List.toFinset_eq_of_perm _ _ (T.left.leafOrder_perm_flipTop left)).trans
    (T.sameLabels.trans (List.toFinset_eq_of_perm _ _ (T.right.leafOrder_perm_flipTop right)).symm)

theorem labels_flipTop (T : Tanglegram) (left right : Bool) :
    (T.flipTop left right).labels = T.labels :=
  List.toFinset_eq_of_perm _ _ (T.left.leafOrder_perm_flipTop left)

theorem planarOn_flipTop (T : Tanglegram) (left right : Bool) (S : Finset Nat) :
    (T.flipTop left right).planarOn S ↔ T.planarOn S := by
  simp [planarOn, flipTop, PlaneTree.restrictedFrontiers, PlaneTree.frontiers_flipTop]

theorem badQuartets_flipTop (T : Tanglegram) (left right : Bool) :
    (T.flipTop left right).badQuartets = T.badQuartets := by
  ext S
  rw [mem_badQuartets, mem_badQuartets, labels_flipTop, planarOn_flipTop]

/-- A nonempty restriction has a concrete pair of pruned trees, and all
further restrictions have the same frontier compatibility. -/
theorem exists_induced_tanglegram (T : Tanglegram) {S : Finset Nat}
    (included : S ⊆ T.labels) (nonempty : S.Nonempty) :
    ∃ U : Tanglegram, U.labels = S ∧ ∀ Q ⊆ S, U.planarOn Q ↔ T.planarOn Q := by
  have inclL : S ⊆ T.left.leafLabels := included
  have inclR : S ⊆ T.right.leafLabels := by simpa [PlaneTree.leafLabels, ← T.sameLabels] using inclL
  obtain ⟨l, hl⟩ := PlaneTree.exists_prune_of_nonempty_subset inclL nonempty
  obtain ⟨r, hr⟩ := PlaneTree.exists_prune_of_nonempty_subset inclR nonempty
  have labelsL := PlaneTree.leafLabels_prune_of_subset inclL hl
  have labelsR := PlaneTree.leafLabels_prune_of_subset inclR hr
  let U : Tanglegram := ⟨l, r, PlaneTree.nodup_prune T.leftNodup hl,
    PlaneTree.nodup_prune T.rightNodup hr, labelsL.trans labelsR.symm⟩
  refine ⟨U, labelsL, fun Q incl => ?_⟩
  unfold planarOn
  change (l.restrictedFrontiers Q ∩ r.restrictedFrontiers Q).Nonempty ↔ _
  rw [PlaneTree.restrictedFrontiers_prune_subset hl incl, PlaneTree.restrictedFrontiers_prune_subset hr incl]

/-- One leaf in each of the four intersections of two fork cuts gives a
nonplanar four-leaf restriction. -/
theorem badQuartet_of_crossed_forkCuts (T : Tanglegram)
    {lc rc : PlaneTree.ForkCut} (hl : lc ∈ T.left.forkCuts) (hr : rc ∈ T.right.forkCuts)
    {a b c d : Nat} (ha : a ∈ lc.1 ∩ rc.1) (hb : b ∈ lc.1 ∩ rc.2)
    (hc : c ∈ lc.2 ∩ rc.1) (hd : d ∈ lc.2 ∩ rc.2) :
    ({a, b, c, d} : Finset Nat) ∈ T.badQuartets := by
  let S : Finset Nat := {a, b, c, d}
  have dl := PlaneTree.forkCut_children_disjoint T.leftNodup hl
  have dr := PlaneTree.forkCut_children_disjoint T.rightNodup hr
  have hab : a ≠ b := fun e => (Finset.disjoint_left.mp dr)
    (Finset.mem_inter.mp ha).2 (e ▸ (Finset.mem_inter.mp hb).2)
  have hac : a ≠ c := fun e => (Finset.disjoint_left.mp dl)
    (Finset.mem_inter.mp ha).1 (e ▸ (Finset.mem_inter.mp hc).1)
  have had : a ≠ d := fun e => (Finset.disjoint_left.mp dl)
    (Finset.mem_inter.mp ha).1 (e ▸ (Finset.mem_inter.mp hd).1)
  have hbc : b ≠ c := fun e => (Finset.disjoint_left.mp dl)
    (Finset.mem_inter.mp hb).1 (e ▸ (Finset.mem_inter.mp hc).1)
  have hbd : b ≠ d := fun e => (Finset.disjoint_left.mp dl)
    (Finset.mem_inter.mp hb).1 (e ▸ (Finset.mem_inter.mp hd).1)
  have hcd : c ≠ d := fun e => (Finset.disjoint_left.mp dr)
    (Finset.mem_inter.mp hc).2 (e ▸ (Finset.mem_inter.mp hd).2)
  have haS : a ∈ S := by simp [S]
  have hbS : b ∈ S := by simp [S]
  have hcS : c ∈ S := by simp [S]
  have hdS : d ∈ S := by simp [S]
  have contain : S ⊆ T.labels := by
    intro x hx
    have hcut := PlaneTree.forkCut_subset hl
    change x ∈ T.left.leafLabels
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hcut (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp ha).1))
    · exact hcut (Finset.mem_union.mpr (Or.inl (Finset.mem_inter.mp hb).1))
    · exact hcut (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hc).1))
    · exact hcut (Finset.mem_union.mpr (Or.inr (Finset.mem_inter.mp hd).1))
  apply (T.mem_badQuartets S).mpr
  refine ⟨contain, by simp [S, hab, hac, had, hbc, hbd, hcd], ?_⟩
  intro common
  obtain ⟨o, ho⟩ := common
  obtain ⟨hoL, hoR⟩ := Finset.mem_inter.mp ho
  have nodup := PlaneTree.nodup_of_mem_restrictedFrontiers T.leftNodup hoL
  have dirL := PlaneTree.restricted_orientation_at_cut hoL hl
  have dirR := PlaneTree.restricted_orientation_at_cut hoR hr
  have lA := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).1, haS⟩
  have lB := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).1, hbS⟩
  have lC := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).1, hcS⟩
  have lD := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hd).1, hdS⟩
  have rA := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp ha).2, haS⟩
  have rB := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hb).2, hbS⟩
  have rC := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hc).2, hcS⟩
  have rD := Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hd).2, hdS⟩
  rcases dirL with l | l <;> rcases dirR with r | r
  · exact Before.asymm nodup (l b lB c lC) (r c rC b rB)
  · exact Before.asymm nodup (l a lA d lD) (r a rA d rD)
  · exact Before.asymm nodup (l a lA d lD) (r a rA d rD)
  · exact Before.asymm nodup (l b lB c lC) (r c rC b rB)

/-- If no bad quartet exists, a cut on the left prevents any cut on the
right from having two children mixed across its two sides. -/
theorem no_doubleMixed_right (T : Tanglegram) (noBad : T.badQuartets = ∅)
    {lc rc : PlaneTree.ForkCut} (hl : lc ∈ T.left.forkCuts) (hr : rc ∈ T.right.forkCuts)
    {A B : Finset Nat} (hA : A ⊆ lc.1) (hB : B ⊆ lc.2) :
    ¬ (PlaneTree.Mixed A B rc.1 ∧ PlaneTree.Mixed A B rc.2) := by
  intro ⟨m₁, m₂⟩
  obtain ⟨a, a₁⟩ := m₁.1
  obtain ⟨c, c₁⟩ := m₁.2
  obtain ⟨b, b₁⟩ := m₂.1
  obtain ⟨d, d₁⟩ := m₂.2
  have h := T.badQuartet_of_crossed_forkCuts hl hr
    (Finset.mem_inter.mpr ⟨hA (Finset.mem_inter.mp a₁).2, (Finset.mem_inter.mp a₁).1⟩)
    (Finset.mem_inter.mpr ⟨hA (Finset.mem_inter.mp b₁).2, (Finset.mem_inter.mp b₁).1⟩)
    (Finset.mem_inter.mpr ⟨hB (Finset.mem_inter.mp c₁).2, (Finset.mem_inter.mp c₁).1⟩)
    (Finset.mem_inter.mpr ⟨hB (Finset.mem_inter.mp d₁).2, (Finset.mem_inter.mp d₁).1⟩)
  simp [noBad] at h

theorem no_doubleMixed_left (T : Tanglegram) (noBad : T.badQuartets = ∅)
    {lc rc : PlaneTree.ForkCut} (hl : lc ∈ T.left.forkCuts) (hr : rc ∈ T.right.forkCuts)
    {A B : Finset Nat} (hA : A ⊆ rc.1) (hB : B ⊆ rc.2) :
    ¬ (PlaneTree.Mixed A B lc.1 ∧ PlaneTree.Mixed A B lc.2) := by
  intro ⟨m₁, m₂⟩
  obtain ⟨a, a₁⟩ := m₁.1
  obtain ⟨b, b₁⟩ := m₁.2
  obtain ⟨c, c₁⟩ := m₂.1
  obtain ⟨d, d₁⟩ := m₂.2
  have h := T.badQuartet_of_crossed_forkCuts hl hr
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp a₁).1, hA (Finset.mem_inter.mp a₁).2⟩)
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp b₁).1, hB (Finset.mem_inter.mp b₁).2⟩)
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp c₁).1, hA (Finset.mem_inter.mp c₁).2⟩)
    (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp d₁).1, hB (Finset.mem_inter.mp d₁).2⟩)
  simp [noBad] at h

/-- Glue the three cells of noncrossing top-level cuts from the two
corner restrictions and the restriction with both end anchors. -/
theorem common_frontier_of_three_cell_restrictions (T : Tanglegram)
    {lA lMD rAM rD : PlaneTree} {A M D : Finset Nat}
    (leftFork : T.left = .fork lA lMD) (rightFork : T.right = .fork rAM rD)
    (aLeaves : lA.leafLabels = A) (dLeaves : rD.leafLabels = D)
    (amLeaves : rAM.leafLabels = A ∪ M) (mdLeaves : lMD.leafLabels = M ∪ D)
    (disjAM : Disjoint A M) (disjAD : Disjoint A D) (disjMD : Disjoint M D)
    (nonemptyM : M.Nonempty) (noBad : T.badQuartets = ∅)
    (cornerA : ∀ m ∈ M, T.planarOn (insert m A))
    (cornerD : ∀ m ∈ M, T.planarOn (insert m D))
    (middle : ∀ a ∈ A, ∀ d ∈ D, T.planarOn (insert a (insert d M))) :
    (T.left.frontiers ∩ T.right.frontiers).Nonempty := by
  have nonemptyA : A.Nonempty := aLeaves ▸ lA.leafLabels_nonempty
  have nonemptyD : D.Nonempty := dLeaves ▸ rD.leafLabels_nonempty
  have cutL : (A, M ∪ D) ∈ T.left.forkCuts := by
    rw [leftFork, PlaneTree.mem_forkCuts_fork]
    exact Or.inl (Prod.ext aLeaves.symm mdLeaves.symm)
  have cutR : (A ∪ M, D) ∈ T.right.forkCuts := by
    rw [rightFork, PlaneTree.mem_forkCuts_fork]
    exact Or.inl (Prod.ext amLeaves.symm dLeaves.symm)
  have nodupL := List.nodup_append.mp
    (show (lA.leafOrder ++ lMD.leafOrder).Nodup from by
      simpa only [leftFork, PlaneTree.leafOrder] using T.leftNodup)
  have nodupR := List.nodup_append.mp
    (show (rAM.leafOrder ++ rD.leafOrder).Nodup from by
      simpa only [rightFork, PlaneTree.leafOrder] using T.rightNodup)
  have uniqueA := nodupL.1
  have uniqueMD := nodupL.2.1
  have uniqueAM := nodupR.1
  have uniqueD := nodupR.2.1
  have noTwoAM : ∀ cut ∈ rAM.forkCuts,
      ¬ (PlaneTree.Mixed A M cut.1 ∧ PlaneTree.Mixed A M cut.2) := by
    intro cut hc
    have hr : cut ∈ T.right.forkCuts := by
      rw [rightFork, PlaneTree.mem_forkCuts_fork]
      exact Or.inr (Or.inl hc)
    exact T.no_doubleMixed_right noBad cutL hr (fun _ h => h) Finset.subset_union_left
  have noTwoMD : ∀ cut ∈ lMD.forkCuts,
      ¬ (PlaneTree.Mixed M D cut.1 ∧ PlaneTree.Mixed M D cut.2) := by
    intro cut hc
    have hl : cut ∈ T.left.forkCuts := by
      rw [leftFork, PlaneTree.mem_forkCuts_fork]
      exact Or.inr (Or.inr hc)
    exact T.no_doubleMixed_left noBad hl cutR Finset.subset_union_right (fun _ h => h)
  have hasAM : PlaneTree.Mixed A M rAM.leafLabels := by
    rw [amLeaves]
    exact ⟨nonemptyA.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl h), h⟩,
      nonemptyM.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr h), h⟩⟩
  have hasMD : PlaneTree.Mixed M D lMD.leafLabels := by
    rw [mdLeaves]
    exact ⟨nonemptyM.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inl h), h⟩,
      nonemptyD.mono fun _ h => Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr h), h⟩⟩
  obtain ⟨a, aMem, mR, mRMem, glueAM⟩ :=
    PlaneTree.exists_anchors_for_frontier_append rAM uniqueAM disjAM (by rw [amLeaves]) hasAM noTwoAM
  obtain ⟨mL, mLMem, d, dMem, glueMD⟩ :=
    PlaneTree.exists_anchors_for_frontier_append lMD uniqueMD disjMD (by rw [mdLeaves]) hasMD noTwoMD
  have ha := (Finset.mem_inter.mp aMem).2
  have hd := (Finset.mem_inter.mp dMem).2
  have hmR := (Finset.mem_inter.mp mRMem).2
  have hmL := (Finset.mem_inter.mp mLMem).2
  have sepA : Disjoint A (M ∪ D) := Finset.disjoint_union_right.mpr ⟨disjAM, disjAD⟩
  have sepD : Disjoint D (A ∪ M) := Finset.disjoint_union_right.mpr ⟨disjAD.symm, disjMD.symm⟩
  have oneCornerA : lMD.leafLabels ∩ insert mR A = {mR} := by
    rw [mdLeaves]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact h
      · exact (Finset.disjoint_left.mp sepA h hx).elim
    · rintro rfl
      exact ⟨Finset.mem_union.mpr (Or.inl hmR), Or.inl rfl⟩
  have oneCornerD : rAM.leafLabels ∩ insert mL D = {mL} := by
    rw [amLeaves]
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h | h⟩
      · exact h
      · exact (Finset.disjoint_left.mp sepD h hx).elim
    · rintro rfl
      exact ⟨Finset.mem_union.mpr (Or.inr hmL), Or.inl rfl⟩
  have leftCorner : ((PlaneTree.fork lA lMD).restrictedFrontiers (insert mR A) ∩
      rAM.restrictedFrontiers (insert mR A)).Nonempty := by
    have wanted := cornerA mR hmR
    rw [planarOn, leftFork, rightFork] at wanted
    have separate : Disjoint rD.leafLabels (insert mR A) := by
      rw [dLeaves]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.disjoint_left.mp disjMD hmR hx
      · exact Finset.disjoint_left.mp disjAD hy hx
    rwa [PlaneTree.restrictedFrontiers_fork_eq_left separate] at wanted
  have rightCorner : ((PlaneTree.fork rAM rD).restrictedFrontiers (insert mL D) ∩
      lMD.restrictedFrontiers (insert mL D)).Nonempty := by
    have wanted := cornerD mL hmL
    rw [planarOn, leftFork, rightFork, Finset.inter_comm] at wanted
    have separate : Disjoint lA.leafLabels (insert mL D) := by
      rw [aLeaves]
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact Finset.disjoint_left.mp disjAM hx hmL
      · exact Finset.disjoint_left.mp disjAD hx hy
    rwa [PlaneTree.restrictedFrontiers_fork_eq_right separate] at wanted
  obtain ⟨u, hU, hUAM⟩ := PlaneTree.exists_corner_order_last uniqueMD oneCornerA
    (by rw [aLeaves]; exact Finset.subset_insert _ _) leftCorner
  obtain ⟨v, hV, hVMD⟩ := PlaneTree.exists_corner_order_first uniqueAM oneCornerD
    (by rw [dLeaves]; exact Finset.subset_insert _ _) rightCorner
  let S := insert a (insert d M)
  have oneLeft : lA.leafLabels ∩ S = {a} := by
    rw [aLeaves]
    ext x
    simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h | h | h⟩
      · exact h
      · exact (Finset.disjoint_left.mp disjAD hx (h ▸ hd)).elim
      · exact (Finset.disjoint_left.mp disjAM hx h).elim
    · rintro rfl
      exact ⟨ha, Or.inl rfl⟩
  have oneRight : rD.leafLabels ∩ S = {d} := by
    rw [dLeaves]
    ext x
    simp only [S, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, h | h | h⟩
      · exact (Finset.disjoint_left.mp disjAD (h ▸ ha) hx).elim
      · exact h
      · exact (Finset.disjoint_left.mp disjMD h hx).elim
    · rintro rfl
      exact ⟨hd, Or.inr (Or.inl rfl)⟩
  have middleCommon := middle a ha d hd
  rw [planarOn, leftFork, rightFork] at middleCommon
  have different : a ≠ d := fun e => Finset.disjoint_left.mp disjAD ha (e ▸ hd)
  obtain ⟨w, hWMD, hWAM⟩ := PlaneTree.exists_middle_anchored_order
    uniqueA uniqueD different
    oneLeft oneRight middleCommon
  have ignoreA : lMD.restrictedFrontiers S = lMD.restrictedFrontiers (insert d M) := by
    apply PlaneTree.restrictedFrontiers_congr_on_labels
    intro x hx
    have ne : x ≠ a := fun e => Finset.disjoint_left.mp sepA ha (e ▸ (mdLeaves ▸ hx))
    simp [S, ne]
  have ignoreD : rAM.restrictedFrontiers S = rAM.restrictedFrontiers (insert a M) := by
    apply PlaneTree.restrictedFrontiers_congr_on_labels
    intro x hx
    have ne : x ≠ d := fun e => Finset.disjoint_left.mp sepD hd (e ▸ (amLeaves ▸ hx))
    simp [S, ne]
  rw [ignoreA] at hWMD
  rw [ignoreD] at hWAM
  have rightInner := glueAM u w hUAM hWAM
  have leftInner := glueMD w v hWMD hVMD
  refine ⟨u ++ w ++ v, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
  · rw [leftFork]
    exact PlaneTree.mem_frontiers_fork.mpr ⟨u, hU, w ++ v, leftInner,
      Or.inl (List.append_assoc u w v).symm⟩
  · rw [rightFork]
    exact PlaneTree.mem_frontiers_fork.mpr ⟨u ++ w, rightInner, v, hV, Or.inl rfl⟩

/-- The proper induced restrictions suffice in the three-cell case unless
both diagonal cells are singletons. -/
theorem common_frontier_of_three_cells_with_large_diagonal (T : Tanglegram)
    {lA lMD rAM rD : PlaneTree} {A M D : Finset Nat}
    (leftFork : T.left = .fork lA lMD) (rightFork : T.right = .fork rAM rD)
    (aLeaves : lA.leafLabels = A) (dLeaves : rD.leafLabels = D)
    (amLeaves : rAM.leafLabels = A ∪ M) (mdLeaves : lMD.leafLabels = M ∪ D)
    (disjAM : Disjoint A M) (disjAD : Disjoint A D) (disjMD : Disjoint M D)
    (nonemptyM : M.Nonempty) (noBad : T.badQuartets = ∅)
    (largeDiagonal : 1 < A.card ∨ 1 < D.card)
    (proper : ∀ S ⊂ T.labels, T.planarOn S) :
    (T.left.frontiers ∩ T.right.frontiers).Nonempty := by
  have nonemptyA : A.Nonempty := aLeaves ▸ lA.leafLabels_nonempty
  have nonemptyD : D.Nonempty := dLeaves ▸ rD.leafLabels_nonempty
  have allLabels : T.labels = A ∪ (M ∪ D) := by
    change T.left.leafLabels = _
    rw [leftFork, PlaneTree.leafLabels_fork, aLeaves, mdLeaves]
  have aIn : A ⊆ T.labels := by rw [allLabels]; exact Finset.subset_union_left
  have mIn : M ⊆ T.labels := by rw [allLabels]; exact Finset.subset_union_left.trans Finset.subset_union_right
  have dIn : D ⊆ T.labels := by rw [allLabels]; exact Finset.subset_union_right.trans Finset.subset_union_right
  apply T.common_frontier_of_three_cell_restrictions leftFork rightFork aLeaves dLeaves
    amLeaves mdLeaves disjAM disjAD disjMD nonemptyM noBad
  · intro m hm
    apply proper
    have incl : insert m A ⊆ T.labels := Finset.insert_subset_iff.mpr ⟨mIn hm, aIn⟩
    apply (Finset.ssubset_iff_of_subset incl).mpr
    obtain ⟨d, hd⟩ := nonemptyD
    refine ⟨d, dIn hd, fun h => ?_⟩
    rcases Finset.mem_insert.mp h with e | h
    · exact Finset.disjoint_left.mp disjMD hm (e ▸ hd)
    · exact Finset.disjoint_left.mp disjAD h hd
  · intro m hm
    apply proper
    have incl : insert m D ⊆ T.labels := Finset.insert_subset_iff.mpr ⟨mIn hm, dIn⟩
    apply (Finset.ssubset_iff_of_subset incl).mpr
    obtain ⟨a, ha⟩ := nonemptyA
    refine ⟨a, aIn ha, fun h => ?_⟩
    rcases Finset.mem_insert.mp h with e | h
    · exact Finset.disjoint_left.mp disjAM ha (e ▸ hm)
    · exact Finset.disjoint_left.mp disjAD ha h
  · intro a ha d hd
    apply proper
    have incl : insert a (insert d M) ⊆ T.labels :=
      Finset.insert_subset_iff.mpr ⟨aIn ha, Finset.insert_subset_iff.mpr ⟨dIn hd, mIn⟩⟩
    apply (Finset.ssubset_iff_of_subset incl).mpr
    rcases largeDiagonal with hA | hD
    · obtain ⟨b, hb, hba⟩ := Finset.exists_mem_ne hA a
      refine ⟨b, aIn hb, fun h => ?_⟩
      simp only [Finset.mem_insert] at h
      rcases h with e | e | h
      · exact hba e
      · exact Finset.disjoint_left.mp disjAD hb (e ▸ hd)
      · exact Finset.disjoint_left.mp disjAM hb h
    · obtain ⟨e, he, hed⟩ := Finset.exists_mem_ne hD d
      refine ⟨e, dIn he, fun h => ?_⟩
      simp only [Finset.mem_insert] at h
      rcases h with e | e | h
      · exact Finset.disjoint_left.mp disjAD (e ▸ ha) he
      · exact hed e
      · exact Finset.disjoint_left.mp disjMD h he

/-- If the root partitions agree, the two proper branch restrictions
can simply be concatenated. -/
theorem common_frontier_of_aligned_root_cells (T : Tanglegram)
    {lA lB rA rB : PlaneTree}
    (leftFork : T.left = .fork lA lB) (rightFork : T.right = .fork rA rB)
    (alignA : lA.leafLabels = rA.leafLabels) (alignB : lB.leafLabels = rB.leafLabels)
    (proper : ∀ S ⊂ T.labels, T.planarOn S) :
    (T.left.frontiers ∩ T.right.frontiers).Nonempty := by
  let A := lA.leafLabels
  let B := lB.leafLabels
  have rootCut : (A, B) ∈ T.left.forkCuts := by
    rw [leftFork, PlaneTree.mem_forkCuts_fork]
    exact Or.inl rfl
  have disj := PlaneTree.forkCut_children_disjoint T.leftNodup rootCut
  have labels : T.labels = A ∪ B := by
    change T.left.leafLabels = A ∪ B
    rw [leftFork, PlaneTree.leafLabels_fork]
  have properA : A ⊂ T.labels := by
    rw [labels]
    apply (Finset.ssubset_iff_of_subset Finset.subset_union_left).mpr
    obtain ⟨b, hb⟩ := lB.leafLabels_nonempty
    exact ⟨b, Finset.mem_union.mpr (Or.inr hb), fun ha => Finset.disjoint_left.mp disj ha hb⟩
  have properB : B ⊂ T.labels := by
    rw [labels]
    apply (Finset.ssubset_iff_of_subset Finset.subset_union_right).mpr
    obtain ⟨a, ha⟩ := lA.leafLabels_nonempty
    exact ⟨a, Finset.mem_union.mpr (Or.inl ha), fun hb => Finset.disjoint_left.mp disj ha hb⟩
  have disjRA : Disjoint rB.leafLabels A := alignB ▸ disj.symm
  have disjRB : Disjoint rA.leafLabels B := alignA ▸ disj
  have coverRA : rA.leafLabels ⊆ A := by
    change rA.leafLabels ⊆ lA.leafLabels
    rw [alignA]
  have coverRB : rB.leafLabels ⊆ B := by
    change rB.leafLabels ⊆ lB.leafLabels
    rw [alignB]
  have commonA := proper A properA
  rw [planarOn, leftFork, rightFork,
    PlaneTree.restrictedFrontiers_fork_eq_left disj.symm,
    PlaneTree.restrictedFrontiers_fork_eq_left disjRA,
    PlaneTree.restrictedFrontiers_eq_frontiers_of_covers (fun _ h => h),
    PlaneTree.restrictedFrontiers_eq_frontiers_of_covers coverRA] at commonA
  have commonB := proper B properB
  rw [planarOn, leftFork, rightFork,
    PlaneTree.restrictedFrontiers_fork_eq_right disj,
    PlaneTree.restrictedFrontiers_fork_eq_right disjRB,
    PlaneTree.restrictedFrontiers_eq_frontiers_of_covers (fun _ h => h),
    PlaneTree.restrictedFrontiers_eq_frontiers_of_covers coverRB] at commonB
  obtain ⟨a, hA⟩ := commonA
  obtain ⟨b, hB⟩ := commonB
  obtain ⟨al, ar⟩ := Finset.mem_inter.mp hA
  obtain ⟨bl, br⟩ := Finset.mem_inter.mp hB
  rw [leftFork, rightFork]
  exact ⟨a ++ b, Finset.mem_inter.mpr ⟨PlaneTree.mem_frontiers_fork.mpr ⟨a, al, b, bl, Or.inl rfl⟩,
    PlaneTree.mem_frontiers_fork.mpr ⟨a, ar, b, br, Or.inl rfl⟩⟩⟩

end Tanglegram

namespace Tanglegram

/-- The occupied cells when the upper-right intersection is empty. The
middle cell is empty exactly when the two root partitions coincide. -/
structure RootCells (T : Tanglegram) where
  lA : PlaneTree
  lMD : PlaneTree
  rAM : PlaneTree
  rD : PlaneTree
  A : Finset Nat
  M : Finset Nat
  D : Finset Nat
  leftFork : T.left = .fork lA lMD
  rightFork : T.right = .fork rAM rD
  aLeaves : lA.leafLabels = A
  dLeaves : rD.leafLabels = D
  amLeaves : rAM.leafLabels = A ∪ M
  mdLeaves : lMD.leafLabels = M ∪ D
  disjAM : Disjoint A M
  disjAD : Disjoint A D
  disjMD : Disjoint M D

def RootCells.of_empty_upper_right (T : Tanglegram)
    {lA lMD rAM rD : PlaneTree}
    (hL : T.left = .fork lA lMD) (hR : T.right = .fork rAM rD)
    (empty : Disjoint lA.leafLabels rD.leafLabels) : RootCells T := by
  let A := lA.leafLabels
  let L := lMD.leafLabels
  let R := rAM.leafLabels
  let D := rD.leafLabels
  have same : A ∪ L = R ∪ D := by
    calc
      A ∪ L = T.left.leafLabels := by rw [hL, PlaneTree.leafLabels_fork]
      _ = T.right.leafLabels := T.sameLabels
      _ = R ∪ D := by rw [hR, PlaneTree.leafLabels_fork]
  have cutL : (A, L) ∈ T.left.forkCuts := by
    rw [hL, PlaneTree.mem_forkCuts_fork]
    exact Or.inl rfl
  have cutR : (R, D) ∈ T.right.forkCuts := by
    rw [hR, PlaneTree.mem_forkCuts_fork]
    exact Or.inl rfl
  have hl := PlaneTree.forkCut_children_disjoint T.leftNodup cutL
  have hr := PlaneTree.forkCut_children_disjoint T.rightNodup cutR
  have aInR : A ⊆ R := by
    intro x hx
    have h : x ∈ R ∪ D := same ▸ Finset.mem_union.mpr (Or.inl hx)
    exact (Finset.mem_union.mp h).resolve_right (fun hd => Finset.disjoint_left.mp empty hx hd)
  have dInL : D ⊆ L := by
    intro x hx
    have h : x ∈ A ∪ L := same.symm ▸ Finset.mem_union.mpr (Or.inr hx)
    exact (Finset.mem_union.mp h).resolve_left (fun ha => Finset.disjoint_left.mp empty ha hx)
  let M := L ∩ R
  have amLeaves : R = A ∪ M := by
    ext x
    constructor
    · intro hx
      have h : x ∈ A ∪ L := same.symm ▸ Finset.mem_union.mpr (Or.inl hx)
      exact Finset.mem_union.mpr ((Finset.mem_union.mp h).imp id
        (fun h => Finset.mem_inter.mpr ⟨h, hx⟩))
    · intro h
      exact (Finset.mem_union.mp h).elim (fun h => aInR h) (fun h => (Finset.mem_inter.mp h).2)
  have mdLeaves : L = M ∪ D := by
    ext x
    constructor
    · intro hx
      have h : x ∈ R ∪ D := same ▸ Finset.mem_union.mpr (Or.inr hx)
      exact Finset.mem_union.mpr ((Finset.mem_union.mp h).imp
        (fun h => Finset.mem_inter.mpr ⟨hx, h⟩) id)
    · intro h
      exact (Finset.mem_union.mp h).elim (fun h => (Finset.mem_inter.mp h).1) (fun h => dInL h)
  refine ⟨lA, lMD, rAM, rD, A, M, D, hL, hR, rfl, rfl, amLeaves, mdLeaves, ?_, empty, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp hl h (Finset.mem_inter.mp h').1
  · exact Finset.disjoint_left.mpr fun _ h h' =>
      Finset.disjoint_left.mp hr (Finset.mem_inter.mp h).2 h'

/-- In the absence of a bad quartet, some root reference orientations have
an empty upper-right cell. -/
theorem exists_rootCells_flipTop (T : Tanglegram) (noBad : T.badQuartets = ∅)
    {ll lr rl rr : PlaneTree} (hL : T.left = .fork ll lr) (hR : T.right = .fork rl rr) :
    ∃ left right : Bool, Nonempty (RootCells (T.flipTop left right)) := by
  let L := ll.leafLabels
  let M := lr.leafLabels
  let R := rl.leafLabels
  let D := rr.leafLabels
  by_cases lrCell : (L ∩ D).Nonempty
  · by_cases llCell : (L ∩ R).Nonempty
    · by_cases rrCell : (M ∩ D).Nonempty
      · by_cases rlCell : (M ∩ R).Nonempty
        · obtain ⟨a, ha⟩ := llCell
          obtain ⟨b, hb⟩ := lrCell
          obtain ⟨c, hc⟩ := rlCell
          obtain ⟨d, hd⟩ := rrCell
          have cl : (L, M) ∈ T.left.forkCuts := by
            rw [hL, PlaneTree.mem_forkCuts_fork]
            exact Or.inl rfl
          have cr : (R, D) ∈ T.right.forkCuts := by
            rw [hR, PlaneTree.mem_forkCuts_fork]
            exact Or.inl rfl
          have h := T.badQuartet_of_crossed_forkCuts cl cr ha hb hc hd
          simp [noBad] at h
        · refine ⟨true, true, ⟨.of_empty_upper_right _ (lA := lr) (lMD := ll)
            (rAM := rr) (rD := rl) ?_ ?_ ?_⟩⟩
          · simp [flipTop, hL, PlaneTree.flipTop]
          · simp [flipTop, hR, PlaneTree.flipTop]
          · exact Finset.disjoint_iff_inter_eq_empty.mpr
              (Finset.not_nonempty_iff_eq_empty.mp rlCell)
      · refine ⟨true, false, ⟨.of_empty_upper_right _ (lA := lr) (lMD := ll)
          (rAM := rl) (rD := rr) ?_ ?_ ?_⟩⟩
        · simp [flipTop, hL, PlaneTree.flipTop]
        · simp [flipTop, hR, PlaneTree.flipTop]
        · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp rrCell)
    · refine ⟨false, true, ⟨.of_empty_upper_right _ (lA := ll) (lMD := lr)
        (rAM := rr) (rD := rl) ?_ ?_ ?_⟩⟩
      · simp [flipTop, hL, PlaneTree.flipTop]
      · simp [flipTop, hR, PlaneTree.flipTop]
      · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp llCell)
  · refine ⟨false, false, ⟨.of_empty_upper_right _ (lA := ll) (lMD := lr)
      (rAM := rl) (rD := rr) ?_ ?_ ?_⟩⟩
    · simp [flipTop, hL, PlaneTree.flipTop]
    · simp [flipTop, hR, PlaneTree.flipTop]
    · exact Finset.disjoint_iff_inter_eq_empty.mpr (Finset.not_nonempty_iff_eq_empty.mp lrCell)

end Tanglegram

/-- In the Kuratowski criterion it suffices to handle the full leaf set.
Pruning transports the hypothesis and the conclusion to any nonempty subset. -/
theorem quartetCriterion_of_whole
    (whole : ∀ T : Tanglegram, T.badQuartets = ∅ → T.planarOn T.labels) :
    QuartetCriterion := by
  intro T S included noQuartet
  by_cases nonempty : S.Nonempty
  · obtain ⟨U, labels, restriction⟩ := T.exists_induced_tanglegram included nonempty
    have noBad : U.badQuartets = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro Q hQ
      obtain ⟨contained, size, nonplanar⟩ := (U.mem_badQuartets Q).mp hQ
      rw [labels] at contained
      have hbad : Q ∈ T.badQuartets := (T.mem_badQuartets Q).mpr
        ⟨contained.trans included, size, fun h => nonplanar ((restriction Q contained).mpr h)⟩
      exact noQuartet Q hbad contained
    have planned : U.planarOn S := labels ▸ whole U noBad
    exact (restriction S (fun _ h => h)).mp planned
  · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst S
    refine ⟨[], Finset.mem_inter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_image.mpr ⟨T.left.leafOrder, T.left.leafOrder_mem_frontiers, by simp⟩
    · exact Finset.mem_image.mpr ⟨T.right.leafOrder, T.right.leafOrder_mem_frontiers, by simp⟩

/-- The remaining root configuration has two singleton diagonal cells and
a nonempty middle. This is the single-leaf scar case of the original proof. -/
def SingletonRootCase : Prop :=
  ∀ (T : Tanglegram) (cells : T.RootCells), T.badQuartets = ∅ →
    (∀ S ⊂ T.labels, T.planarOn S) → cells.M.Nonempty →
    cells.A.card = 1 → cells.D.card = 1 → (T.left.frontiers ∩ T.right.frontiers).Nonempty

theorem Tanglegram.planarOn_labels_of_common_frontier (T : Tanglegram)
    (common : (T.left.frontiers ∩ T.right.frontiers).Nonempty) : T.planarOn T.labels := by
  have hl : T.left.leafLabels ⊆ T.labels := fun _ h => h
  have hr : T.right.leafLabels ⊆ T.labels := by
    change T.right.leafOrder.toFinset ⊆ T.left.leafOrder.toFinset
    rw [T.sameLabels]
  rwa [planarOn, PlaneTree.restrictedFrontiers_eq_frontiers_of_covers hl,
    PlaneTree.restrictedFrontiers_eq_frontiers_of_covers hr]

/-- Every other root case reduces to strictly smaller induced subtanglegrams.
The only geometric implication left as a hypothesis is SingletonRootCase. -/
theorem quartetCriterion_of_singleton_root_case (singleton : SingletonRootCase) : QuartetCriterion := by
  apply quartetCriterion_of_whole
  have bySize : ∀ n : Nat, ∀ T : Tanglegram, T.labels.card = n →
      T.badQuartets = ∅ → T.planarOn T.labels := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T size noBad
      by_cases small : T.labels.card ≤ 3
      · exact T.planarOn_of_card_le_three (fun _ h => h) small
      have proper : ∀ S ⊂ T.labels, T.planarOn S := by
        intro S subset
        by_cases nonempty : S.Nonempty
        · obtain ⟨U, labels, restriction⟩ :=
            T.exists_induced_tanglegram (Finset.ssubset_iff_subset_ne.mp subset).1 nonempty
          have U_noBad : U.badQuartets = ∅ := by
            apply Finset.eq_empty_iff_forall_notMem.mpr
            intro Q inBad
            obtain ⟨hQ, card, nonplanar⟩ := (U.mem_badQuartets Q).mp inBad
            rw [labels] at hQ
            have inT := (T.mem_badQuartets Q).mpr
              ⟨hQ.trans (Finset.ssubset_iff_subset_ne.mp subset).1, card,
                fun planar => nonplanar ((restriction Q hQ).mpr planar)⟩
            simp [noBad] at inT
          have lower : U.labels.card < n := by
            rw [labels, ← size]
            exact Finset.card_lt_card subset
          have h := ih U.labels.card lower U rfl U_noBad
          exact (restriction S (fun _ h => h)).mp (labels ▸ h)
        · have empty := Finset.not_nonempty_iff_eq_empty.mp nonempty
          subst S
          exact T.planarOn_of_card_le_three (by simp) (by simp)
      have leftIsFork : ∃ l r, T.left = .fork l r := by
        cases h : T.left with
        | leaf a => exact (small (by simp [Tanglegram.labels, h, PlaneTree.leafOrder])).elim
        | fork l r => exact ⟨l, r, rfl⟩
      have rightIsFork : ∃ l r, T.right = .fork l r := by
        cases h : T.right with
        | leaf a =>
            exact (small (by simp [Tanglegram.labels, T.sameLabels, h, PlaneTree.leafOrder])).elim
        | fork l r => exact ⟨l, r, rfl⟩
      obtain ⟨lt, lb, leftFork⟩ := leftIsFork
      obtain ⟨rt, rb, rightFork⟩ := rightIsFork
      obtain ⟨flipL, flipR, ⟨cells⟩⟩ := T.exists_rootCells_flipTop noBad leftFork rightFork
      let U := T.flipTop flipL flipR
      have labels := T.labels_flipTop flipL flipR
      have noBadU : U.badQuartets = ∅ := (T.badQuartets_flipTop flipL flipR).trans noBad
      have properU : ∀ S ⊂ U.labels, U.planarOn S := by
        intro S incl
        exact (T.planarOn_flipTop flipL flipR S).mpr (proper S (labels ▸ incl))
      have common : (U.left.frontiers ∩ U.right.frontiers).Nonempty := by
        by_cases m : cells.M.Nonempty
        · by_cases large : 1 < cells.A.card ∨ 1 < cells.D.card
          · exact U.common_frontier_of_three_cells_with_large_diagonal cells.leftFork cells.rightFork
              cells.aLeaves cells.dLeaves cells.amLeaves cells.mdLeaves
              cells.disjAM cells.disjAD cells.disjMD m noBadU large properU
          · have lowerA : 0 < cells.A.card :=
              Finset.card_pos.mpr (cells.aLeaves ▸ cells.lA.leafLabels_nonempty)
            have lowerD : 0 < cells.D.card :=
              Finset.card_pos.mpr (cells.dLeaves ▸ cells.rD.leafLabels_nonempty)
            have upperA : ¬ 1 < cells.A.card := fun h => large (Or.inl h)
            have upperD : ¬ 1 < cells.D.card := fun h => large (Or.inr h)
            exact singleton U cells noBadU properU m (by omega) (by omega)
        · have mEq := Finset.not_nonempty_iff_eq_empty.mp m
          have alignA : cells.lA.leafLabels = cells.rAM.leafLabels := by
            rw [cells.aLeaves, cells.amLeaves, mEq, Finset.union_empty]
          have alignD : cells.lMD.leafLabels = cells.rD.leafLabels := by
            rw [cells.mdLeaves, cells.dLeaves, mEq, Finset.empty_union]
          exact U.common_frontier_of_aligned_root_cells cells.leftFork cells.rightFork alignA alignD properU
      exact (T.planarOn_flipTop flipL flipR T.labels).mp
        (labels ▸ U.planarOn_labels_of_common_frontier common)
  exact fun T => bySize T.labels.card T rfl

end Tanglegrams
