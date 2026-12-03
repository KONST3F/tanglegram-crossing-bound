import Tanglegrams.CommonClusters

namespace Tanglegrams

open scoped List

/-- Two distinct labelled entries occur in the indicated order in a frontier. -/
def Before (order : List Nat) (a b : Nat) : Prop := [a, b] <+ order

namespace Before

theorem mem_left {o : List Nat} {a b : Nat} (h : Before o a b) : a ∈ o :=
  h.subset (by simp)

theorem mem_right {o : List Nat} {a b : Nat} (h : Before o a b) : b ∈ o :=
  h.subset (by simp)

theorem of_append {l r : List Nat} {a b : Nat} (ha : a ∈ l) (hb : b ∈ r) :
    Before (l ++ r) a b :=
  (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)

theorem mono {l r : List Nat} {a b : Nat} (h : Before l a b) (hsub : l <+ r) :
    Before r a b := h.trans hsub

theorem asymm {o : List Nat} {a b : Nat} (hn : o.Nodup)
    (hab : Before o a b) (hba : Before o b a) : False := by
  induction o with
  | nil => exact (by simpa using hab.mem_left)
  | cons c o ih =>
      have hn' := List.nodup_cons.mp hn
      have hA : Before o a b ∨ a = c ∧ [b] <+ o := List.cons_sublist_cons'.mp hab
      have hB : Before o b a ∨ b = c ∧ [a] <+ o := List.cons_sublist_cons'.mp hba
      rcases hA with habTail | ⟨hac, _⟩
      · rcases hB with hbaTail | ⟨hbc, _⟩
        · exact ih hn'.2 habTail hbaTail
        · exact hn'.1 (hbc ▸ habTail.mem_right)
      · rcases hB with hbaTail | ⟨_, haTail⟩
        · exact hn'.1 (hac ▸ hbaTail.mem_right)
        · exact hn'.1 (hac ▸ List.singleton_sublist.mp haTail)

theorem total {o : List Nat} {a b : Nat} (ha : a ∈ o) (hb : b ∈ o)
    (hne : a ≠ b) : Before o a b ∨ Before o b a := by
  induction o with
  | nil => simp at ha
  | cons c o ih =>
      have hA : a = c ∨ a ∈ o := List.mem_cons.mp ha
      have hB : b = c ∨ b ∈ o := List.mem_cons.mp hb
      rcases hA with hac | haTail
      · rcases hB with hbc | hbTail
        · exact (hne (hac.trans hbc.symm)).elim
        · have hab : Before (a :: o) a b :=
            List.cons_sublist_cons.mpr (List.singleton_sublist.mpr hbTail)
          exact Or.inl (hac ▸ hab)
      · rcases hB with hbc | hbTail
        · have hba : Before (b :: o) b a :=
            List.cons_sublist_cons.mpr (List.singleton_sublist.mpr haTail)
          exact Or.inr (hbc ▸ hba)
        · exact (ih haTail hbTail).imp (fun h => h.cons _) (fun h => h.cons _)

theorem reverse {o : List Nat} {a b : Nat} (h : Before o a b) :
    Before o.reverse b a := by
  simpa [Before] using (show [a, b] <+ o from h).reverse

theorem eq_of_perm {p q : List Nat} (hperm : p.Perm q) (hn : q.Nodup)
    (h : ∀ a b, Before p a b → Before q a b) : p = q :=
  List.Perm.eq_of_pairwise (le := Before q) (fun _ _ _ _ hab hba => (asymm hn hab hba).elim)
    (List.pairwise_of_forall_sublist (fun hab => h _ _ hab))
    (List.pairwise_of_forall_sublist (fun hab => hab)) hperm

end Before

namespace PlaneTree

def ForwardAt (o : List Nat) (cut : ForkCut) : Prop :=
  ∀ a ∈ cut.1, ∀ b ∈ cut.2, Before o a b

def BackwardAt (o : List Nat) (cut : ForkCut) : Prop :=
  ∀ a ∈ cut.1, ∀ b ∈ cut.2, Before o b a

private theorem mem_of_frontier_label {t : PlaneTree} {o : List Nat} {a : Nat}
    (ho : o ∈ t.frontiers) (ha : a ∈ t.leafLabels) : a ∈ o :=
  (mem_frontiers_perm ho).mem_iff.mpr (List.mem_toFinset.mp ha)

private theorem mem_frontier_fork {l r : PlaneTree} {o : List Nat}
    (ho : o ∈ (PlaneTree.fork l r).frontiers) :
    ∃ ol ∈ l.frontiers, ∃ or ∈ r.frontiers, o = ol ++ or ∨ o = or ++ ol := by
  change o ∈
    ((l.frontiers ×ˢ r.frontiers).image (fun p => p.1 ++ p.2) ∪
      (l.frontiers ×ˢ r.frontiers).image (fun p => p.2 ++ p.1)) at ho
  rcases Finset.mem_union.mp ho with ho | ho
  · obtain ⟨⟨ol, or⟩, hmem, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨hol, hor⟩ := Finset.mem_product.mp hmem
    exact ⟨ol, hol, or, hor, Or.inl rfl⟩
  · obtain ⟨⟨ol, or⟩, hmem, rfl⟩ := Finset.mem_image.mp ho
    obtain ⟨hol, hor⟩ := Finset.mem_product.mp hmem
    exact ⟨ol, hol, or, hor, Or.inr rfl⟩

/-- Every frontier induces a uniform orientation of an internal cut. -/
theorem frontier_orientation_at_cut {t : PlaneTree} {o : List Nat} {c : ForkCut}
    (ho : o ∈ t.frontiers) (hc : c ∈ t.forkCuts) :
    ForwardAt o c ∨ BackwardAt o c := by
  have hlift {p q : List Nat} (h : ForwardAt p c ∨ BackwardAt p c) (hsub : p <+ q) :
      ForwardAt q c ∨ BackwardAt q c :=
    h.imp (fun hf a ha b hb => (hf a ha b hb).mono hsub)
      (fun hr a ha b hb => (hr a ha b hb).mono hsub)
  induction t generalizing o with
  | leaf a => simp [forkCuts] at hc
  | fork l r hl hr =>
      obtain ⟨ol, hol, or, hor, rfl | rfl⟩ := mem_frontier_fork ho
      · rcases mem_forkCuts_fork.mp hc with rfl | hcL | hcR
        · exact Or.inl (fun _ ha _ hb => Before.of_append
            (mem_of_frontier_label hol ha) (mem_of_frontier_label hor hb))
        · exact hlift (hl hol hcL) (List.sublist_append_left _ _)
        · exact hlift (hr hor hcR) (List.sublist_append_right _ _)
      · rcases mem_forkCuts_fork.mp hc with rfl | hcL | hcR
        · exact Or.inr (fun _ ha _ hb => Before.of_append
            (mem_of_frontier_label hor hb) (mem_of_frontier_label hol ha))
        · exact hlift (hl hol hcL) (List.sublist_append_right _ _)
        · exact hlift (hr hor hcR) (List.sublist_append_left _ _)

theorem reverse_mem_frontiers {t : PlaneTree} {o : List Nat} (h : o ∈ t.frontiers) :
    o.reverse ∈ t.frontiers := by
  induction t generalizing o with
  | leaf a =>
      have heq : o = [a] := by simpa [frontiers] using h
      simp [frontiers, heq]
  | fork l r hl hr =>
      obtain ⟨ol, hol, or, hor, rfl | rfl⟩ := mem_frontier_fork h
      · rw [List.reverse_append, frontiers]
        exact Finset.mem_union.mpr (Or.inr (Finset.mem_image.mpr
          ⟨(ol.reverse, or.reverse), Finset.mem_product.mpr ⟨hl hol, hr hor⟩, rfl⟩))
      · rw [List.reverse_append, frontiers]
        exact Finset.mem_union.mpr (Or.inl (Finset.mem_image.mpr
          ⟨(ol.reverse, or.reverse), Finset.mem_product.mpr ⟨hl hol, hr hor⟩, rfl⟩))

private theorem forward_iff_before {o : List Nat} {c : ForkCut} {a b : Nat}
    (hn : o.Nodup) (hori : ForwardAt o c ∨ BackwardAt o c)
    (ha : a ∈ c.1) (hb : b ∈ c.2) : ForwardAt o c ↔ Before o a b :=
  ⟨fun hf => hf a ha b hb, fun hab =>
    hori.elim id (fun hr => (Before.asymm hn hab (hr a ha b hb)).elim)⟩

private theorem not_forward_iff_before {o : List Nat} {c : ForkCut} {a b : Nat}
    (hn : o.Nodup) (hori : ForwardAt o c ∨ BackwardAt o c)
    (ha : a ∈ c.1) (hb : b ∈ c.2) : (¬ ForwardAt o c) ↔ Before o b a :=
  ⟨fun h => hori.elim (fun hf => (h hf).elim) (fun hr => hr a ha b hb),
    fun hba hf => Before.asymm hn (hf a ha b hb) hba⟩

end PlaneTree

namespace Tanglegram

def vertexCut (T : Tanglegram) (v : T.ComparisonVertex) : PlaneTree.ForkCut :=
  (T.comparisonClades.left v, T.comparisonClades.right v)

def SameOrientation (T : Tanglegram) (p q : List Nat) (v : T.ComparisonVertex) : Prop :=
  PlaneTree.ForwardAt p (T.vertexCut v) ↔ PlaneTree.ForwardAt q (T.vertexCut v)

private theorem orientation_of_common_frontier (T : Tanglegram) {o : List Nat}
    (hl : o ∈ T.left.frontiers) (hr : o ∈ T.right.frontiers) (v : T.ComparisonVertex) :
    PlaneTree.ForwardAt o (T.vertexCut v) ∨ PlaneTree.BackwardAt o (T.vertexCut v) := by
  cases v with
  | inl c => exact PlaneTree.frontier_orientation_at_cut hl c.property
  | inr c => exact PlaneTree.frontier_orientation_at_cut hr c.property

theorem sameOrientation_iff_pair (T : Tanglegram) {p q : List Nat}
    (hpL : p ∈ T.left.frontiers) (hpR : p ∈ T.right.frontiers)
    (hqL : q ∈ T.left.frontiers) (hqR : q ∈ T.right.frontiers)
    {v : T.ComparisonVertex} {a b : Nat} (hsep : T.comparisonClades.Separates v a b) :
    T.SameOrientation p q v ↔ (Before p a b ↔ Before q a b) := by
  have hp := (PlaneTree.mem_frontiers_perm hpL).nodup_iff.mpr T.leftNodup
  have hq := (PlaneTree.mem_frontiers_perm hqL).nodup_iff.mpr T.leftNodup
  have hP := T.orientation_of_common_frontier hpL hpR v
  have hQ := T.orientation_of_common_frontier hqL hqR v
  unfold SameOrientation
  rcases hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · have h1 := PlaneTree.forward_iff_before hp hP ha hb
    have h2 := PlaneTree.forward_iff_before hq hQ ha hb
    exact ⟨fun h => h1.symm.trans (h.trans h2), fun h => h1.trans (h.trans h2.symm)⟩
  · have h1 := PlaneTree.not_forward_iff_before hp hP hb ha
    have h2 := PlaneTree.not_forward_iff_before hq hQ hb ha
    constructor
    · intro h
      exact h1.symm.trans ((not_congr h).trans h2)
    · intro h
      have hn := h1.trans (h.trans h2.symm)
      constructor
      · intro hp
        by_contra hq
        exact (hn.mpr hq) hp
      · intro hq
        by_contra hp
        exact (hn.mp hp) hq

/-- In a connected LCA graph, two common frontiers agree everywhere or
reverse every comparison. -/
theorem common_frontiers_eq_or_reverse_of_preconnected (T : Tanglegram)
    (hconn : T.comparisonClades.graph.Preconnected) {p q : List Nat}
    (hpL : p ∈ T.left.frontiers) (hpR : p ∈ T.right.frontiers)
    (hqL : q ∈ T.left.frontiers) (hqR : q ∈ T.right.frontiers) :
    p = q ∨ p.reverse = q := by
  classical
  have hpT := PlaneTree.mem_frontiers_perm hpL
  have hqT := PlaneTree.mem_frontiers_perm hqL
  have hpN := hpT.nodup_iff.mpr T.leftNodup
  have hqN := hqT.nodup_iff.mpr T.leftNodup
  have hpq := hpT.trans hqT.symm
  have hconstant {u v : T.ComparisonVertex} (h : T.comparisonClades.graph.Reachable u v) :
      T.SameOrientation p q u ↔ T.SameOrientation p q v := by
    obtain ⟨walk⟩ := h
    induction walk with
    | nil => exact Iff.rfl
    | cons h _ ih =>
        obtain ⟨_, a, b, hu, hv⟩ := h
        exact ((T.sameOrientation_iff_pair hpL hpR hqL hqR hu).trans
          (T.sameOrientation_iff_pair hpL hpR hqL hqR hv).symm).trans ih
  have hlabel {a : Nat} (ha : a ∈ p) : a ∈ T.labels :=
    List.mem_toFinset.mpr (hpT.mem_iff.mp ha)
  by_cases h : ∃ v, T.SameOrientation p q v
  · obtain ⟨v, hv⟩ := h
    left
    apply Before.eq_of_perm hpq hqN
    intro a b hab
    have hne : a ≠ b := fun heq => by
      subst b
      exact Before.asymm hpN hab hab
    obtain ⟨u, _, hu⟩ := T.comparisonClades.pair_covered false a b
      (hlabel hab.mem_left) (hlabel hab.mem_right) hne
    exact ((T.sameOrientation_iff_pair hpL hpR hqL hqR hu).mp
      ((hconstant (hconn v u)).mp hv)).mp hab
  · right
    apply Before.eq_of_perm ((List.reverse_perm p).trans hpq) hqN
    intro a b hab
    have hba : Before p b a := by simpa using hab.reverse
    have hne : b ≠ a := fun heq => by
      subst b
      exact Before.asymm hpN hba hba
    obtain ⟨u, _, hu⟩ := T.comparisonClades.pair_covered false b a
      (hlabel hba.mem_left) (hlabel hba.mem_right) hne
    have hnq : ¬ Before q b a := fun hq => h
      ⟨u, (T.sameOrientation_iff_pair hpL hpR hqL hqR hu).mpr
        ⟨fun _ => hq, fun _ => hba⟩⟩
    exact (Before.total (hpq.mem_iff.mp hba.mem_right)
      (hpq.mem_iff.mp hba.mem_left) hne.symm).resolve_right hnq

/-- A planar tanglegram without a proper common internal clade has a common
frontier unique up to reversal. -/
theorem common_frontiers_eq_or_reverse (T : Tanglegram)
    (hno : ∀ l ∈ T.left.forkCuts, ∀ r ∈ T.right.forkCuts,
      l.1 ∪ l.2 = r.1 ∪ r.2 → l.1 ∪ l.2 = T.labels)
    {p q : List Nat} (hpL : p ∈ T.left.frontiers) (hpR : p ∈ T.right.frontiers)
    (hqL : q ∈ T.left.frontiers) (hqR : q ∈ T.right.frontiers) :
    p = q ∨ p.reverse = q :=
  T.common_frontiers_eq_or_reverse_of_preconnected
    (T.comparison_preconnected_of_no_proper_common_clades hno) hpL hpR hqL hqR

/-- The complete set of common frontiers consists of one frontier and its reversal. -/
theorem common_frontiers_eq_pair (T : Tanglegram)
    (hno : ∀ l ∈ T.left.forkCuts, ∀ r ∈ T.right.forkCuts,
      l.1 ∪ l.2 = r.1 ∪ r.2 → l.1 ∪ l.2 = T.labels)
    {p : List Nat} (hpL : p ∈ T.left.frontiers) (hpR : p ∈ T.right.frontiers) :
    T.left.frontiers ∩ T.right.frontiers = {p, p.reverse} := by
  ext q
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hqL, hqR⟩
    rcases T.common_frontiers_eq_or_reverse hno hpL hpR hqL hqR with heq | heq
    · exact Or.inl heq.symm
    · exact Or.inr heq.symm
  · rintro (rfl | rfl)
    · exact ⟨hpL, hpR⟩
    · exact ⟨PlaneTree.reverse_mem_frontiers hpL, PlaneTree.reverse_mem_frontiers hpR⟩

/-- In the nontrivial case the two reversals are distinct. -/
theorem common_frontiers_card_two (T : Tanglegram)
    (hno : ∀ l ∈ T.left.forkCuts, ∀ r ∈ T.right.forkCuts,
      l.1 ∪ l.2 = r.1 ∪ r.2 → l.1 ∪ l.2 = T.labels)
    (hsize : 1 < T.labels.card) {p : List Nat}
    (hpL : p ∈ T.left.frontiers) (hpR : p ∈ T.right.frontiers) :
    (T.left.frontiers ∩ T.right.frontiers).card = 2 := by
  rw [T.common_frontiers_eq_pair hno hpL hpR]
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hsize
  have haP : a ∈ p := (PlaneTree.mem_frontiers_perm hpL).mem_iff.mpr (List.mem_toFinset.mp ha)
  have hbP : b ∈ p := (PlaneTree.mem_frontiers_perm hpL).mem_iff.mpr (List.mem_toFinset.mp hb)
  have hpN := (PlaneTree.mem_frontiers_perm hpL).nodup_iff.mpr T.leftNodup
  have hne : p ≠ p.reverse := by
    intro heq
    rcases Before.total haP hbP hab with hab | hba
    · exact Before.asymm hpN hab (heq ▸ hab.reverse)
    · exact Before.asymm hpN hba (heq ▸ hba.reverse)
  simp [hne]

end Tanglegram

end Tanglegrams
