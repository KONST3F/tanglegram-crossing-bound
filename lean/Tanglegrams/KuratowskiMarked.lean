import Tanglegrams.KuratowskiProof
import Tanglegrams.CladeIntervals

/-!
# A starting lemma for the marked-clade argument

When a common clade occupies the first block of a common frontier, reversing
that block preserves both frontiers. This is the reversal used to move an
extreme leaf deeper into the marked clade in the singleton root case.
-/

namespace Tanglegrams
namespace PlaneTree

open scoped List

private theorem split_prefix_of_label_subset {pre post first second : List Nat}
    (same : first ++ second = pre ++ post)
    (unique : pre.Nodup) (subset : pre.toFinset ⊆ first.toFinset) :
    ∃ middle, first = pre ++ middle ∧ post = middle ++ second := by
  have len : pre.length ≤ first.length := by
    rw [← List.toFinset_card_of_nodup unique]
    exact (Finset.card_le_card subset).trans (List.toFinset_card_le first)
  have prefPre : pre <+: first ++ second := ⟨post, same.symm⟩
  have prefFirst : first <+: first ++ second := ⟨second, rfl⟩
  obtain ⟨middle, eq⟩ := List.prefix_of_prefix_length_le prefPre prefFirst len
  refine ⟨middle, eq.symm, ?_⟩
  apply List.append_inj_right (s₁ := pre) (s₂ := pre) _ rfl
  calc
    pre ++ post = first ++ second := same.symm
    _ = pre ++ (middle ++ second) := by rw [← eq, List.append_assoc]

private theorem not_prefix_in_second_branch {pre post first second : List Nat}
    (same : first ++ second = pre ++ post) (unique : (first ++ second).Nodup)
    (preNonempty : pre.toFinset.Nonempty) (firstNonempty : first.toFinset.Nonempty)
    (subset : pre.toFinset ⊆ second.toFinset) : False := by
  have prefPre : pre <+: first ++ second := ⟨post, same.symm⟩
  have prefFirst : first <+: first ++ second := ⟨second, rfl⟩
  have disjoint := (List.nodup_append.mp unique).2.2
  rcases List.prefix_or_prefix_of_prefix prefPre prefFirst with h | h
  · obtain ⟨x, hx⟩ := preNonempty
    exact disjoint x (h.subset (List.mem_toFinset.mp hx)) x
      (List.mem_toFinset.mp (subset hx)) rfl
  · obtain ⟨x, hx⟩ := firstNonempty
    exact disjoint x (List.mem_toFinset.mp hx) x
      (List.mem_toFinset.mp (subset (List.mem_toFinset.mpr (h.subset (List.mem_toFinset.mp hx))))) rfl

private theorem reverse_prefix_whole_tree {t : PlaneTree} (unique : t.leafOrder.Nodup)
    {pre post : List Nat} (labels : pre.toFinset = t.leafLabels)
    (layout : pre ++ post ∈ t.frontiers) : pre.reverse ++ post ∈ t.frontiers := by
  have perm := mem_frontiers_perm layout
  have nodup := perm.nodup_iff.mpr unique
  have preUnique := (List.nodup_append.mp nodup).1
  have lengthPre : pre.length = t.leafOrder.length := by
    rw [← List.toFinset_card_of_nodup preUnique, ← List.toFinset_card_of_nodup unique]
    exact congrArg Finset.card labels
  have lengthPost := perm.length_eq
  rw [List.length_append, lengthPre] at lengthPost
  have postNil : post = [] := List.length_eq_zero_iff.mp (by omega)
  subst post
  simpa using reverse_mem_frontiers layout

/-- In a frontier that starts with exactly the leaves of a clade, reverse
that prefix while preserving the order of every leaf outside it. -/
theorem reverse_prefix_clade_mem_frontiers {t : PlaneTree} (unique : t.leafOrder.Nodup)
    {C : Finset Nat} (clade : C ∈ t.clades) {pre post : List Nat}
    (labels : pre.toFinset = C) (layout : pre ++ post ∈ t.frontiers) :
    pre.reverse ++ post ∈ t.frontiers := by
  induction t generalizing C pre post with
  | leaf a =>
      have h : C = {a} := by simpa [clades] using clade
      apply reverse_prefix_whole_tree unique _ layout
      simpa [leafLabels, leafOrder] using labels.trans h
  | fork left right ihL ihR =>
      have perm := mem_frontiers_perm layout
      have nodup := perm.nodup_iff.mpr unique
      have preUnique := (List.nodup_append.mp nodup).1
      have nonempty : pre.toFinset.Nonempty := labels.symm ▸ nonempty_of_mem_clades clade
      rcases Finset.mem_insert.mp clade with rfl | lower
      · exact reverse_prefix_whole_tree unique labels layout
      obtain ⟨l, hl, r, hr, order⟩ := mem_frontiers_fork.mp layout
      have uniqueChildren := List.nodup_append.mp unique
      have finiteL : l.toFinset = left.leafLabels := List.toFinset_eq_of_perm _ _ (mem_frontiers_perm hl)
      have finiteR : r.toFinset = right.leafLabels := List.toFinset_eq_of_perm _ _ (mem_frontiers_perm hr)
      have nonemptyL : l.toFinset.Nonempty := finiteL.symm ▸ left.leafLabels_nonempty
      have nonemptyR : r.toFinset.Nonempty := finiteR.symm ▸ right.leafLabels_nonempty
      rcases Finset.mem_union.mp lower with inL | inR
      · have subset : pre.toFinset ⊆ l.toFinset := by
          rw [labels, finiteL]
          exact subset_leafOrder_of_mem_clades inL
        rcases order with forward | backward
        · obtain ⟨middle, lEq, pEq⟩ := split_prefix_of_label_subset forward preUnique subset
          have lNew := ihL uniqueChildren.1 inL labels (lEq ▸ hl)
          exact mem_frontiers_fork.mpr ⟨_, lNew, r, hr, Or.inl (by simp [pEq, List.append_assoc])⟩
        · exact (not_prefix_in_second_branch backward (backward ▸ nodup) nonempty nonemptyR subset).elim
      · have subset : pre.toFinset ⊆ r.toFinset := by
          rw [labels, finiteR]
          exact subset_leafOrder_of_mem_clades inR
        rcases order with forward | backward
        · exact (not_prefix_in_second_branch forward (forward ▸ nodup) nonempty nonemptyL subset).elim
        · obtain ⟨middle, rEq, pEq⟩ := split_prefix_of_label_subset backward preUnique subset
          have rNew := ihR uniqueChildren.2.1 inR labels (rEq ▸ hr)
          exact mem_frontiers_fork.mpr ⟨l, hl, _, rNew, Or.inr (by simp [pEq, List.append_assoc])⟩

/-- The same prefix reversal is possible on both sides when the clade is common. -/
theorem common_frontier_reverse_prefix_clade (T : Tanglegram)
    {C : Finset Nat} (cladeL : C ∈ T.left.clades) (cladeR : C ∈ T.right.clades)
    {pre post : List Nat} (labels : pre.toFinset = C)
    (left : pre ++ post ∈ T.left.frontiers) (right : pre ++ post ∈ T.right.frontiers) :
    pre.reverse ++ post ∈ T.left.frontiers ∩ T.right.frontiers :=
  Finset.mem_inter.mpr ⟨reverse_prefix_clade_mem_frontiers T.leftNodup cladeL labels left,
    reverse_prefix_clade_mem_frontiers T.rightNodup cladeR labels right⟩

/-- Occurrence of a subtree, including the whole tree itself. -/
inductive IsSubtree : PlaneTree → PlaneTree → Prop
  | root (tree : PlaneTree) : IsSubtree tree tree
  | left {node l r : PlaneTree} : IsSubtree node l → IsSubtree node (.fork l r)
  | right {node l r : PlaneTree} : IsSubtree node r → IsSubtree node (.fork l r)

theorem IsSubtree.leafLabels_mem_clades {node tree : PlaneTree} (h : node.IsSubtree tree) :
    node.leafLabels ∈ tree.clades := by
  induction h with
  | root => exact leafOrder_mem_clades _
  | left _ ih => exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl ih)))
  | right _ ih => exact Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr ih)))

theorem IsSubtree.forkCut_mem {l r tree : PlaneTree} (h : (PlaneTree.fork l r).IsSubtree tree) :
    (l.leafLabels, r.leafLabels) ∈ tree.forkCuts := by
  induction h with
  | root => exact mem_forkCuts_fork.mpr (Or.inl rfl)
  | left _ ih => exact mem_forkCuts_fork.mpr (Or.inr (Or.inl ih))
  | right _ ih => exact mem_forkCuts_fork.mpr (Or.inr (Or.inr ih))

/-- Along a subtree path, if an arbitrary property holds at the root and
fails at the marked node, it first fails at a child of a node having it. -/
theorem IsSubtree.first_failure {tree marked : PlaneTree} (path : marked.IsSubtree tree)
    {exposed : PlaneTree → Prop} (root : exposed tree) (notMarked : ¬ exposed marked) :
    ∃ l r, (PlaneTree.fork l r).IsSubtree tree ∧ exposed (.fork l r) ∧
      ((marked.IsSubtree l ∧ ¬ exposed l) ∨ (marked.IsSubtree r ∧ ¬ exposed r)) := by
  classical
  induction path with
  | root => exact (notMarked root).elim
  | @left l r path ih =>
      by_cases goodL : exposed l
      · obtain ⟨a, b, whereIn, exp, fail⟩ := ih goodL
        exact ⟨a, b, .left whereIn, exp, fail⟩
      · exact ⟨l, r, .root _, root, Or.inl ⟨path, goodL⟩⟩
  | @right l r path ih =>
      by_cases goodR : exposed r
      · obtain ⟨a, b, whereIn, exp, fail⟩ := ih goodR
        exact ⟨a, b, .right whereIn, exp, fail⟩
      · exact ⟨l, r, .root _, root, Or.inr ⟨path, goodR⟩⟩

/-- A clade containing the first element of a frontier is a prefix block
of that frontier. -/
theorem exists_clade_prefix_of_first_mem {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {order : List Nat} (layout : order ∈ tree.frontiers) {C : Finset Nat}
    (clade : C ∈ tree.clades) {a : Nat} (starts : order.head? = some a)
    (aC : a ∈ C) : ∃ pre post, order = pre ++ post ∧ pre.toFinset = C := by
  obtain ⟨before, middle, post, divided, labels⟩ := clade_is_interval clade layout
  cases before with
  | nil => exact ⟨middle, post, by simpa using divided, labels⟩
  | cons b before =>
      have nodup := (mem_frontiers_perm layout).nodup_iff.mpr unique
      have ab : b = a := Option.some.inj (by simpa [divided] using starts)
      subst b
      have fact := List.nodup_append.mp (show ((a :: before) ++ (middle ++ post)).Nodup by
        simpa [divided, List.append_assoc] using nodup)
      have inMiddle : a ∈ middle := by rw [← List.mem_toFinset, labels]; exact aC
      exact (fact.2.2 a (by simp) a (List.mem_append_left _ inMiddle) rfl).elim

/-- Each child of a fork cut and their union are clades of the same tree. -/
theorem forkCut_clades {tree : PlaneTree} {cut : ForkCut} (h : cut ∈ tree.forkCuts) :
    cut.1 ∈ tree.clades ∧ cut.2 ∈ tree.clades ∧ cut.1 ∪ cut.2 ∈ tree.clades := by
  induction tree with
  | leaf a => simp [forkCuts] at h
  | fork left right ihL ihR =>
      have liftL {S : Finset Nat} (hs : S ∈ left.clades) :
          S ∈ (PlaneTree.fork left right).clades :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hs)))
      have liftR {S : Finset Nat} (hs : S ∈ right.clades) :
          S ∈ (PlaneTree.fork left right).clades :=
        Finset.mem_insert.mpr (Or.inr (Finset.mem_union.mpr (Or.inr hs)))
      rcases mem_forkCuts_fork.mp h with rfl | inL | inR
      · exact ⟨liftL (leafOrder_mem_clades _), liftR (leafOrder_mem_clades _), by
          rw [← leafLabels_fork]
          exact leafOrder_mem_clades _⟩
      · obtain ⟨hs, ht, hst⟩ := ihL inL
        exact ⟨liftL hs, liftL ht, liftL hst⟩
      · obtain ⟨hs, ht, hst⟩ := ihR inR
        exact ⟨liftR hs, liftR ht, liftR hst⟩

/-- In a frontier, a clade containing two labels also contains any label
strictly between them. -/
theorem clade_contains_between {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {order : List Nat} (layout : order ∈ tree.frontiers) {C : Finset Nat}
    (clade : C ∈ tree.clades) {x y z : Nat}
    (hx : x ∈ C) (hz : z ∈ C) (hxy : Before order x y) (hyz : Before order y z) :
    y ∈ C := by
  obtain ⟨pre, block, post, divided, labels⟩ := clade_is_interval clade layout
  have mx : x ∈ block := by rw [← List.mem_toFinset, labels]; exact hx
  have mz : z ∈ block := by rw [← List.mem_toFinset, labels]; exact hz
  have wholeNodup := (mem_frontiers_perm layout).nodup_iff.mpr unique
  have yMem := hxy.mem_right
  rw [divided, List.mem_append, List.mem_append] at yMem
  rcases yMem with (hpre | hblock) | hpost
  · have hyx : Before (pre ++ block) y x := Before.of_append hpre mx
    exact (Before.asymm wholeNodup hxy (divided ▸
      hyx.mono (List.sublist_append_left (pre ++ block) post))).elim
  · rw [← labels]
    exact List.mem_toFinset.mpr hblock
  · have hzy : Before ((pre ++ block) ++ post) z y :=
      Before.of_append (List.mem_append_right _ mz) hpost
    exact (Before.asymm wholeNodup hyz (divided ▸ hzy)).elim

/-- A prefix clade spanning the first and last labels of a block, but
excluding the immediately following label, is exactly that block. -/
theorem clade_eq_prefix_of_last_mem_next_not {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {pre post : List Nat} {C : Finset Nat} {a z y : Nat}
    (layout : pre ++ z :: post ∈ tree.frontiers) (clade : C ∈ tree.clades)
    (start : pre.head? = some a) (last : pre.getLast? = some y)
    (aC : a ∈ C) (yC : y ∈ C) (outside : z ∉ C) : pre.toFinset = C := by
  have startWhole : (pre ++ z :: post).head? = some a := by
    cases pre <;> simp_all
  obtain ⟨block, tail, same, labels⟩ :=
    exists_clade_prefix_of_first_mem unique layout clade startWhole aC
  have prefPre : pre <+: pre ++ z :: post := ⟨_, rfl⟩
  have prefBlock : block <+: pre ++ z :: post := ⟨tail, same.symm⟩
  have nodup := (mem_frontiers_perm layout).nodup_iff.mpr unique
  rcases List.prefix_or_prefix_of_prefix prefPre prefBlock with h | h
  · obtain ⟨more, eq⟩ := h
    have tailEq : more ++ tail = z :: post := by
      apply List.append_inj_right (s₁ := pre) (s₂ := pre) _ rfl
      simpa [← eq, List.append_assoc] using same.symm
    cases more with
    | nil => simpa [← eq] using labels
    | cons b more =>
        have bz := (List.cons.inj (show b :: (more ++ tail) = z :: post from tailEq)).1
        subst b
        exact (outside (labels ▸ List.mem_toFinset.mpr
          (eq ▸ List.mem_append_right _ (List.mem_cons_self)))).elim
  · obtain ⟨more, eq⟩ := h
    have my : y ∈ block := by rw [← List.mem_toFinset, labels]; exact yC
    have uniquePre := (List.nodup_append.mp nodup).1
    rw [← eq] at uniquePre last
    cases more with
    | nil => simpa [← eq] using labels
    | cons b more =>
        have endEq : (b :: more).getLast? = some y := by simpa using last
        have my' : y ∈ b :: more := by
          obtain ⟨stem, hs⟩ := List.getLast?_eq_some_iff.mp endEq
          rw [hs]
          simp
        exact ((List.nodup_append.mp uniquePre).2.2 y my y my' rfl).elim

/-- One leaf is the outgroup of two others when an internal fork cut
separates it from both of them. -/
def Outgroup (tree : PlaneTree) (a b c : Nat) : Prop :=
  ∃ cut ∈ tree.forkCuts,
    (a ∈ cut.1 ∧ b ∈ cut.2 ∧ c ∈ cut.2) ∨
      (a ∈ cut.2 ∧ b ∈ cut.1 ∧ c ∈ cut.1)

/-- In an admissible order of a triple, one of the extreme leaves is the outgroup. -/
theorem outgroup_first_or_last {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {order : List Nat} (layout : order ∈ tree.frontiers) {x y z : Nat}
    (hxy : Before order x y) (hyz : Before order y z) (ne : x ≠ z) :
    tree.Outgroup x y z ∨ tree.Outgroup z x y := by
  have perm := mem_frontiers_perm layout
  obtain ⟨cut, hc, h⟩ := exists_forkCut_separating
    (List.mem_toFinset.mpr (perm.mem_iff.mp hxy.mem_left))
    (List.mem_toFinset.mpr (perm.mem_iff.mp hyz.mem_right)) ne
  have xcut : x ∈ cut.1 ∪ cut.2 := h.elim
    (fun p => Finset.mem_union.mpr (Or.inl p.1)) (fun p => Finset.mem_union.mpr (Or.inr p.1))
  have zcut : z ∈ cut.1 ∪ cut.2 := h.elim
    (fun p => Finset.mem_union.mpr (Or.inr p.2)) (fun p => Finset.mem_union.mpr (Or.inl p.2))
  have hmid := clade_contains_between unique layout (forkCut_clades hc).2.2 xcut zcut hxy hyz
  rcases h with ⟨x₁, z₂⟩ | ⟨x₂, z₁⟩ <;> rcases Finset.mem_union.mp hmid with y₁ | y₂
  · exact Or.inr ⟨cut, hc, Or.inr ⟨z₂, x₁, y₁⟩⟩
  · exact Or.inl ⟨cut, hc, Or.inl ⟨x₁, y₂, z₂⟩⟩
  · exact Or.inl ⟨cut, hc, Or.inr ⟨x₂, y₁, z₁⟩⟩
  · exact Or.inr ⟨cut, hc, Or.inl ⟨z₁, x₂, y₂⟩⟩

/-- If the other tree separates the next leaf from the two ends of the
prefix clade, that clade is common and its last leaf can become first. -/
theorem common_order_starting_at_last_of_prefix (T : Tanglegram)
    {pre post : List Nat} {x y z : Nat} {C : Finset Nat}
    (cladeL : C ∈ T.left.clades) (labels : pre.toFinset = C)
    (first : pre.head? = some x) (last : pre.getLast? = some y)
    (hL : pre ++ z :: post ∈ T.left.frontiers)
    (hR : pre ++ z :: post ∈ T.right.frontiers)
    (outside : T.right.Outgroup z x y) :
    ∃ o ∈ T.left.frontiers ∩ T.right.frontiers, o.head? = some y := by
  obtain ⟨cut, hc, choice⟩ := outside
  have hd := forkCut_children_disjoint T.rightNodup hc
  have commonClade : C ∈ T.right.clades := by
    rcases choice with ⟨z₁, x₂, y₂⟩ | ⟨z₂, x₁, y₁⟩
    · have hcl := (forkCut_clades hc).2.1
      have h := clade_eq_prefix_of_last_mem_next_not T.rightNodup hR hcl first last x₂ y₂
        (fun z₂ => Finset.disjoint_left.mp hd z₁ z₂)
      exact (labels.symm.trans h).symm ▸ hcl
    · have hcl := (forkCut_clades hc).1
      have h := clade_eq_prefix_of_last_mem_next_not T.rightNodup hR hcl first last x₁ y₁
        (fun z₁ => Finset.disjoint_left.mp hd z₁ z₂)
      exact (labels.symm.trans h).symm ▸ hcl
  refine ⟨pre.reverse ++ z :: post,
    common_frontier_reverse_prefix_clade T cladeL commonClade labels hL hR, ?_⟩
  obtain ⟨tail, ht⟩ := List.getLast?_eq_some_iff.mp last
  simp [ht, List.reverse_append]

theorem Outgroup.swap_inner {tree : PlaneTree} {a b c : Nat} (h : tree.Outgroup a b c) :
    tree.Outgroup a c b := by
  obtain ⟨cut, hc, sep⟩ := h
  exact ⟨cut, hc, sep.imp (fun ⟨ha, hb, hc⟩ => ⟨ha, hc, hb⟩)
    (fun ⟨ha, hb, hc⟩ => ⟨ha, hc, hb⟩)⟩

private theorem clade_inside_cut_side {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {C A B : Finset Nat} (hC : C ∈ tree.clades)
    (hB : B ∈ tree.clades) (hAB : A ∪ B ∈ tree.clades)
    (disj : Disjoint A B) {x z : Nat} (xA : x ∈ A) (zB : z ∈ B)
    (xC : x ∈ C) (zNotC : z ∉ C) : C ⊆ A := by
  have inside : C ⊆ A ∪ B := by
    rcases clades_laminar unique hC hAB with inside | contains | apart
    · exact inside
    · exact (zNotC (contains (Finset.mem_union.mpr (Or.inr zB)))).elim
    · exact (Finset.disjoint_left.mp apart xC (Finset.mem_union.mpr (Or.inl xA))).elim
  intro y yC
  rcases Finset.mem_union.mp (inside yC) with yA | yB
  · exact yA
  · rcases clades_laminar unique hC hB with incl | incl | apart
    · exact (Finset.disjoint_left.mp disj xA (incl xC)).elim
    · exact (zNotC (incl zB)).elim
    · exact (Finset.disjoint_left.mp apart yC yB).elim

/-- Two leaves in one clade have every leaf outside that clade as an outgroup. -/
theorem outgroup_of_clade_outside {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {C : Finset Nat} (clade : C ∈ tree.clades) {x y z : Nat}
    (hx : x ∈ C) (hy : y ∈ C) (hz : z ∈ tree.leafLabels) (outside : z ∉ C) :
    tree.Outgroup z x y := by
  have hxt := subset_leafOrder_of_mem_clades clade hx
  have ne : x ≠ z := fun eq => outside (eq ▸ hx)
  obtain ⟨cut, hc, sep⟩ := exists_forkCut_separating hxt hz ne
  obtain ⟨clA, clB, clAB⟩ := forkCut_clades hc
  have apart := forkCut_children_disjoint unique hc
  rcases sep with ⟨x₁, z₂⟩ | ⟨x₂, z₁⟩
  · exact ⟨cut, hc, Or.inr ⟨z₂, x₁,
      clade_inside_cut_side unique clade clB clAB apart x₁ z₂ hx outside hy⟩⟩
  · have clBA : cut.2 ∪ cut.1 ∈ tree.clades := by simpa [Finset.union_comm] using clAB
    exact ⟨cut, hc, Or.inl ⟨z₁, x₂,
      clade_inside_cut_side unique clade clA clBA apart.symm x₂ z₁ hx outside hy⟩⟩

/-- The two trees force a selected leaf of the marked clade to be between
two leaves outside it. -/
def MarkedTriplet (T : Tanglegram) (C : Finset Nat) : Prop :=
  ∃ x y z, x ∉ C ∧ y ∈ C ∧ z ∉ C ∧
    T.left.Outgroup x y z ∧ T.right.Outgroup z x y

/-- The central step of the marked-clade proof, with the transition to the
unexposed child and the endpoints of its parent block made explicit. -/
theorem markedTriplet_of_prefix_transition (T : Tanglegram)
    {C D E F : Finset Nat} {pre post : List Nat} {x y z : Nat}
    (cladeD : D ∈ T.left.clades)
    (cut : (F, E) ∈ T.left.forkCuts ∨ (E, F) ∈ T.left.forkCuts)
    (insideE : C ⊆ E) (insideD : E ⊆ D) (nonempty : C.Nonempty)
    (labels : pre.toFinset = D) (head : pre.head? = some x) (last : pre.getLast? = some y)
    (hx : x ∈ F) (hy : y ∈ E) (hz : z ∉ D)
    (xe : x ∉ E) (xD : x ∈ D)
    (different : x ≠ z)
    (layoutL : pre ++ z :: post ∈ T.left.frontiers)
    (layoutR : pre ++ z :: post ∈ T.right.frontiers)
    (hxy : Before (pre ++ z :: post) x y) (hyz : Before (pre ++ z :: post) y z)
    (inner : ∀ f ∈ C, f ≠ y →
      Before (pre ++ z :: post) x f ∧ Before (pre ++ z :: post) f y)
    (unexposed : ∀ o ∈ T.left.frontiers ∩ T.right.frontiers, o.head? ≠ some y) :
    MarkedTriplet T C := by
  have zLeaf : z ∈ T.left.leafLabels := by
    apply List.mem_toFinset.mpr
    exact (mem_frontiers_perm layoutL).mem_iff.mp (List.mem_append_right _ (by simp))
  have xOut : x ∉ C := fun h => xe (insideE h)
  have zOut : z ∉ C := fun h => hz (insideD (insideE h))
  have outgroupZ {f : Nat} (fD : f ∈ D) : T.left.Outgroup z x f :=
    outgroup_of_clade_outside T.leftNodup cladeD xD fD zLeaf hz
  have hright : T.right.Outgroup x y z := by
    rcases outgroup_first_or_last T.rightNodup layoutR hxy hyz different with yes | no
    · exact yes
    · obtain ⟨order, ho, begin⟩ := common_order_starting_at_last_of_prefix T
        cladeD labels head last layoutL layoutR no
      exact (unexposed order ho begin).elim
  by_cases yC : y ∈ C
  · exact ⟨z, y, x, zOut, yC, xOut, (outgroupZ (insideD hy)).swap_inner, hright.swap_inner⟩
  obtain ⟨f, hf⟩ := nonempty
  have fe : f ∈ E := insideE hf
  have fd : f ∈ D := insideD fe
  obtain ⟨xf, fy⟩ := inner f hf (fun eq => yC (eq ▸ hf))
  have ox : T.left.Outgroup x f y := by
    rcases cut with h | h
    · exact ⟨(F, E), h, Or.inl ⟨hx, fe, hy⟩⟩
    · exact ⟨(E, F), h, Or.inr ⟨hx, fe, hy⟩⟩
  obtain ⟨rightCut, hCut, sides⟩ := hright
  have xUnion : x ∈ rightCut.1 ∪ rightCut.2 := sides.elim
    (fun h => Finset.mem_union.mpr (Or.inl h.1)) (fun h => Finset.mem_union.mpr (Or.inr h.1))
  have yUnion : y ∈ rightCut.1 ∪ rightCut.2 := sides.elim
    (fun h => Finset.mem_union.mpr (Or.inr h.2.1)) (fun h => Finset.mem_union.mpr (Or.inl h.2.1))
  have fUnion := clade_contains_between T.rightNodup layoutR
    (forkCut_clades hCut).2.2 xUnion yUnion xf fy
  rcases sides with ⟨x₁, y₂, z₂⟩ | ⟨x₂, y₁, z₁⟩ <;>
    rcases Finset.mem_union.mp fUnion with f₁ | f₂
  · exact ⟨x, f, y, xOut, hf, yC, ox, ⟨rightCut, hCut, Or.inr ⟨y₂, x₁, f₁⟩⟩⟩
  · exact ⟨z, f, x, zOut, hf, xOut, (outgroupZ fd).swap_inner,
      ⟨rightCut, hCut, Or.inl ⟨x₁, z₂, f₂⟩⟩⟩
  · exact ⟨z, f, x, zOut, hf, xOut, (outgroupZ fd).swap_inner,
      ⟨rightCut, hCut, Or.inr ⟨x₂, z₁, f₁⟩⟩⟩
  · exact ⟨x, f, y, xOut, hf, yC, ox, ⟨rightCut, hCut, Or.inl ⟨y₁, x₂, f₂⟩⟩⟩

/-- The marked clade reaches the first position of a common order. By
reversing both orders this is equivalent to reaching the last position. -/
def ExposedAtStart (T : Tanglegram) (C : Finset Nat) : Prop :=
  ∃ o ∈ T.left.frontiers ∩ T.right.frontiers, ∃ a ∈ C, o.head? = some a

private theorem mem_of_head_eq {o : List Nat} {a : Nat} (h : o.head? = some a) : a ∈ o := by
  cases o <;> simp_all

private theorem before_of_first_ne {o : List Nat} {a b : Nat}
    (first : o.head? = some a) (mem : b ∈ o) (distinct : b ≠ a) : Before o a b := by
  cases o with
  | nil => simp at first
  | cons x tail =>
      have eq : x = a := by simpa using first
      subst x
      exact List.cons_sublist_cons.mpr (List.singleton_sublist.mpr
        ((List.mem_cons.mp mem).resolve_left distinct))

private theorem before_of_last_ne {o : List Nat} {a b : Nat}
    (last : o.getLast? = some b) (mem : a ∈ o) (distinct : a ≠ b) : Before o a b := by
  obtain ⟨tail, ht⟩ := List.getLast?_eq_some_iff.mp last
  rw [ht] at mem ⊢
  have inTail := (List.mem_append.mp mem).resolve_right (fun h => distinct (by simpa using h))
  exact Before.of_append inTail (by simp)

/-- In a planar pair, a clade which cannot reach an extreme yields a
three-leaf obstruction to exposing the clade. -/
theorem markedTriplet_of_not_exposed (T : Tanglegram)
    {C : PlaneTree} (within : C.IsSubtree T.left)
    (common : (T.left.frontiers ∩ T.right.frontiers).Nonempty)
    (unexposed : ¬ ExposedAtStart T C.leafLabels) : MarkedTriplet T C.leafLabels := by
  have rootExposed : ExposedAtStart T T.left.leafLabels := by
    obtain ⟨o, ho⟩ := common
    have perm := mem_frontiers_perm (Finset.mem_inter.mp ho).1
    cases o with
    | nil =>
        have empty := List.length_eq_zero_iff.mp perm.length_eq.symm
        exact (leafOrder_nonempty _ empty).elim
    | cons x xs =>
        exact ⟨x :: xs, ho, x, List.mem_toFinset.mpr (perm.mem_iff.mp (by simp)), rfl⟩
  obtain ⟨l, r, forkOccurs, exposed, next⟩ := within.first_failure
    (exposed := fun t => ExposedAtStart T t.leafLabels) rootExposed unexposed
  let D := (PlaneTree.fork l r).leafLabels
  have dClade : D ∈ T.left.clades := forkOccurs.leafLabels_mem_clades
  have allD : D = l.leafLabels ∪ r.leafLabels := leafLabels_fork _ _
  obtain ⟨o, ho, x, xD, begin⟩ := exposed
  have hl := (Finset.mem_inter.mp ho).1
  obtain ⟨pre, after, divided, preLabels⟩ :=
    exists_clade_prefix_of_first_mem T.leftNodup hl dClade begin xD
  have preHead : pre.head? = some x := by
    cases pre with
    | nil =>
        have bad : x ∈ ([] : List Nat).toFinset := preLabels.symm ▸ xD
        simp at bad
    | cons a rest => simpa [divided] using begin
  have preNonempty : pre ≠ [] := by intro eq; simp [eq] at preHead
  let y := pre.getLast preNonempty
  have last : pre.getLast? = some y := by simp [y, List.getLast?_eq_some_getLast preNonempty]
  have yD : y ∈ D := preLabels ▸ List.mem_toFinset.mpr (List.getLast_mem preNonempty)
  have cutMem := forkOccurs.forkCut_mem
  have disj := forkCut_children_disjoint T.leftNodup cutMem
  have main {F E : Finset Nat}
      (partition : D = F ∪ E)
      (forkCut : (F, E) ∈ T.left.forkCuts ∨ (E, F) ∈ T.left.forkCuts)
      (noE : ¬ ExposedAtStart T E) (nonemptyE : E.Nonempty)
      (subset : C.leafLabels ⊆ E) : MarkedTriplet T C.leafLabels := by
    have xe : x ∉ E := fun h => noE ⟨o, ho, x, h, begin⟩
    have xF : x ∈ F := (Finset.mem_union.mp (partition ▸ xD)).resolve_right xe
    have eInD : E ⊆ D := fun _ h => partition.symm ▸ Finset.mem_union.mpr (Or.inr h)
    have xBeforeE : ∀ e ∈ E, Before o x e := by
      intro e he
      have ePre : e ∈ pre := List.mem_toFinset.mp (preLabels.symm ▸ eInD he)
      have ne : e ≠ x := fun eq => xe (eq ▸ he)
      exact before_of_first_ne begin (divided ▸ List.mem_append_left _ ePre) ne
    obtain ⟨oneE, inE⟩ := nonemptyE
    have nd := (mem_frontiers_perm hl).nodup_iff.mpr T.leftNodup
    have forward : ∀ f ∈ F, ∀ e ∈ E, Before o f e := by
      rcases forkCut with cutFE | cutEF
      · rcases frontier_orientation_at_cut hl cutFE with right | wrong
        · exact right
        · exact (Before.asymm nd (xBeforeE oneE inE) (wrong x xF oneE inE)).elim
      · rcases frontier_orientation_at_cut hl cutEF with wrong | right
        · exact (Before.asymm nd (xBeforeE oneE inE) (wrong oneE inE x xF)).elim
        · exact fun f hf e he => right e he f hf
    have yE : y ∈ E := by
      rcases Finset.mem_union.mp (partition ▸ yD) with yF | yes
      · have different : oneE ≠ y := by
          intro same
          have ex : Before o y y := same ▸ forward y yF oneE inE
          exact Before.asymm nd ex ex
        have ePre : oneE ∈ pre := List.mem_toFinset.mp (preLabels.symm ▸ eInD inE)
        have beforeY := (before_of_last_ne last ePre different).mono (List.sublist_append_left pre after)
        exact (Before.asymm nd (forward y yF oneE inE) (divided ▸ beforeY)).elim
      · exact yes
    cases after with
    | nil =>
        have rev := reverse_mem_frontiers hl
        have revR := reverse_mem_frontiers (Finset.mem_inter.mp ho).2
        apply (noE ⟨o.reverse, Finset.mem_inter.mpr ⟨rev, revR⟩, y, yE, ?_⟩).elim
        obtain ⟨stem, eq⟩ := List.getLast?_eq_some_iff.mp last
        simp [divided, eq, List.reverse_append]
    | cons z post =>
        have hL : pre ++ z :: post ∈ T.left.frontiers := divided ▸ hl
        have hR : pre ++ z :: post ∈ T.right.frontiers := divided ▸ (Finset.mem_inter.mp ho).2
        have zNotD : z ∉ D := by
          intro h
          have preMem : z ∈ pre := List.mem_toFinset.mp (preLabels.symm ▸ h)
          exact (List.nodup_append.mp (divided ▸ nd)).2.2 z preMem z (by simp) rfl
        have yPre : y ∈ pre := List.getLast_mem preNonempty
        have hxy : Before (pre ++ z :: post) x y := divided ▸ xBeforeE y yE
        have hyz : Before (pre ++ z :: post) y z := Before.of_append yPre (by simp)
        exact markedTriplet_of_prefix_transition T dClade forkCut subset eInD
          C.leafLabels_nonempty preLabels preHead last xF yE zNotD xe xD
          (fun eq => zNotD (eq ▸ xD)) hL hR hxy hyz
          (fun f hf ne => ⟨divided ▸ xBeforeE f (subset hf),
            (before_of_last_ne last (List.mem_toFinset.mp (preLabels.symm ▸ eInD (subset hf))) ne).mono
              (List.sublist_append_left _ _)⟩)
          (fun order ho hstart => noE ⟨order, ho, y, yE, hstart⟩)
  rcases next with ⟨inL, noL⟩ | ⟨inR, noR⟩
  · exact main (allD.trans (Finset.union_comm _ _)) (Or.inr cutMem) noL l.leafLabels_nonempty
      (subset_leafOrder_of_mem_clades inL.leafLabels_mem_clades)
  · exact main allD (Or.inl cutMem) noR r.leafLabels_nonempty
      (subset_leafOrder_of_mem_clades inR.leafLabels_mem_clades)

end PlaneTree
end Tanglegrams
