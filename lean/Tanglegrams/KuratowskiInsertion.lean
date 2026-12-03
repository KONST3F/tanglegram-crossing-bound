import Tanglegrams.KuratowskiMarked

/-! Deleting and reinserting the singleton corner leaf. -/

namespace Tanglegrams
namespace PlaneTree

open scoped List

theorem IsSubtree.trans {node middle tree : PlaneTree} (h : node.IsSubtree middle)
    (h' : middle.IsSubtree tree) : node.IsSubtree tree := by
  induction h' with
  | root => exact h
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

/-- Insertion of a missing leaf at the root of its sibling subtree. -/
def HasSibling (tree : PlaneTree) (a : Nat) (sibling : PlaneTree) : Prop :=
  (PlaneTree.fork (.leaf a) sibling).IsSubtree tree ∨
    (PlaneTree.fork sibling (.leaf a)).IsSubtree tree

theorem exists_hasSibling {tree : PlaneTree} {a : Nat}
    (mem : a ∈ tree.leafLabels) (notSingle : tree ≠ .leaf a) :
    ∃ sibling, tree.HasSibling a sibling := by
  induction tree with
  | leaf b =>
      have h : b = a := by simpa [leafLabels, leafOrder, eq_comm] using mem
      exact (notSingle (h ▸ rfl)).elim
  | fork left right ihL ihR =>
      rw [leafLabels_fork, Finset.mem_union] at mem
      rcases mem with h | h
      · by_cases eq : left = .leaf a
        · exact ⟨right, Or.inl (eq ▸ IsSubtree.root _)⟩
        · obtain ⟨c, hc⟩ := ihL h eq
          exact ⟨c, hc.imp IsSubtree.left IsSubtree.left⟩
      · by_cases eq : right = .leaf a
        · exact ⟨left, Or.inr (eq ▸ IsSubtree.root _)⟩
        · obtain ⟨c, hc⟩ := ihR h eq
          exact ⟨c, hc.imp IsSubtree.right IsSubtree.right⟩

theorem HasSibling.sibling_subtree {tree sibling : PlaneTree} {a : Nat}
    (h : tree.HasSibling a sibling) : sibling.IsSubtree tree :=
  h.elim (fun h => (IsSubtree.right (IsSubtree.root _)).trans h)
    (fun h => (IsSubtree.left (IsSubtree.root _)).trans h)

theorem HasSibling.insert_mem_clades {tree sibling : PlaneTree} {a : Nat}
    (h : tree.HasSibling a sibling) : insert a sibling.leafLabels ∈ tree.clades := by
  rcases h with l | r
  · have eq : (PlaneTree.fork (.leaf a) sibling).leafLabels = insert a sibling.leafLabels := by
      simp [leafLabels, leafOrder]
    exact eq ▸ l.leafLabels_mem_clades
  · have eq : (PlaneTree.fork sibling (.leaf a)).leafLabels = insert a sibling.leafLabels := by
      rw [leafLabels_fork, Finset.union_comm]
      simp [leafLabels, leafOrder, Finset.singleton_union]
    exact eq ▸ r.leafLabels_mem_clades

theorem HasSibling.not_mem_sibling {tree sibling : PlaneTree} {a : Nat}
    (h : tree.HasSibling a sibling) (unique : tree.leafOrder.Nodup) : a ∉ sibling.leafLabels := by
  rcases h with l | r
  · have disj := forkCut_children_disjoint unique l.forkCut_mem
    exact fun h => Finset.disjoint_left.mp disj (by simp [leafLabels, leafOrder]) h
  · have disj := forkCut_children_disjoint unique r.forkCut_mem
    exact fun h => Finset.disjoint_left.mp disj h (by simp [leafLabels, leafOrder])

theorem prune_eq_some_of_covers (tree : PlaneTree) (S : Finset Nat)
    (covers : tree.leafLabels ⊆ S) : tree.prune S = some tree := by
  induction tree with
  | leaf a =>
      have ha := covers (show a ∈ (PlaneTree.leaf a).leafLabels by simp [leafLabels, leafOrder])
      simp [prune, ha]
  | fork left right ihL ihR =>
      have hl := ihL (fun _ h => covers (by rw [leafLabels_fork]; exact Finset.mem_union.mpr (Or.inl h)))
      have hr := ihR (fun _ h => covers (by rw [leafLabels_fork]; exact Finset.mem_union.mpr (Or.inr h)))
      simp [prune, hl, hr]

theorem IsSubtree.prune_some {t node prunedNode : PlaneTree} (h : node.IsSubtree t)
    {S : Finset Nat} (hNode : node.prune S = some prunedNode) :
    ∃ pruned, t.prune S = some pruned ∧ prunedNode.IsSubtree pruned := by
  induction h with
  | root => exact ⟨prunedNode, hNode, .root _⟩
  | @left left right _ ih =>
      obtain ⟨l, hl, inL⟩ := ih
      cases hr : right.prune S with
      | none => exact ⟨l, by simp [prune, hl, hr], inL⟩
      | some r => exact ⟨.fork l r, by simp [prune, hl, hr], .left inL⟩
  | @right left right _ ih =>
      obtain ⟨r, hr, inR⟩ := ih
      cases hl : left.prune S with
      | none => exact ⟨r, by simp [prune, hl, hr], inR⟩
      | some l => exact ⟨.fork l r, by simp [prune, hl, hr], .right inR⟩

/-- The marked sibling subtree is preserved by deleting the leaf. -/
theorem HasSibling.sibling_subtree_after_prune {tree sibling pruned : PlaneTree} {a : Nat}
    (siblingOf : tree.HasSibling a sibling) (unique : tree.leafOrder.Nodup)
    (hPrune : tree.prune (tree.leafLabels.erase a) = some pruned) :
    sibling.IsSubtree pruned := by
  have occurs := siblingOf.sibling_subtree
  have keep : sibling.leafLabels ⊆ tree.leafLabels.erase a := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun eq => siblingOf.not_mem_sibling unique (eq ▸ hx),
      subset_leafOrder_of_mem_clades occurs.leafLabels_mem_clades hx⟩
  obtain ⟨t, ht, witness⟩ := occurs.prune_some (prune_eq_some_of_covers _ _ keep)
  have eq := Option.some.inj (ht.symm.trans hPrune)
  exact eq ▸ witness

private theorem HasSibling.clade_singleton_or_contains_sibling {tree sibling : PlaneTree}
    {a : Nat} (h : tree.HasSibling a sibling) (unique : tree.leafOrder.Nodup)
    {D : Finset Nat} (clade : D ∈ tree.clades) (contains : a ∈ D) :
    D ⊆ {a} ∨ sibling.leafLabels ⊆ D := by
  have withLeaf := h.insert_mem_clades
  rcases clades_laminar unique clade withLeaf with incl | contains | apart
  · rcases clades_laminar unique clade h.sibling_subtree.leafLabels_mem_clades with
        inside | larger | sep
    · exact (h.not_mem_sibling unique (inside contains)).elim
    · exact Or.inr larger
    · refine Or.inl (fun x hx => ?_)
      rcases Finset.mem_insert.mp (incl hx) with eq | inside
      · exact Finset.mem_singleton.mpr eq
      · exact (Finset.disjoint_left.mp sep hx inside).elim
  · exact Or.inr (fun _ hx => contains (Finset.mem_insert.mpr (Or.inr hx)))
  · exact (Finset.disjoint_left.mp apart contains (by simp)).elim

private theorem before_of_mem_before_last {o : List Nat} {last x : Nat}
    (h : o.getLast? = some last) (mem : x ∈ o) (distinct : x ≠ last) : Before o x last := by
  obtain ⟨stem, eq⟩ := List.getLast?_eq_some_iff.mp h
  rw [eq] at mem ⊢
  exact Before.of_append ((List.mem_append.mp mem).resolve_right (fun ev => distinct (by simpa using ev)))
    (by simp)

/-- A leaf can be put at the end of a chosen induced frontier if its sibling
contains the last retained leaf. -/
theorem HasSibling.append_to_frontier {tree sibling : PlaneTree} {a e : Nat}
    (h : tree.HasSibling a sibling) (unique : tree.leafOrder.Nodup) {o : List Nat}
    (layout : o ∈ tree.restrictedFrontiers (tree.leafLabels.erase a))
    (last : o.getLast? = some e) (inSibling : e ∈ sibling.leafLabels) (leaf : a ∈ tree.leafLabels) :
    o ++ [a] ∈ tree.frontiers := by
  have memO {x : Nat} : x ∈ o ↔ x ∈ tree.leafLabels ∧ x ≠ a := by
    rw [mem_of_restricted_frontier layout]
    simp [Finset.mem_erase, and_left_comm, and_comm]
  have nodup := nodup_of_mem_restrictedFrontiers unique layout
  have noOld : a ∉ o := fun ha => (memO.mp ha).2 rfl
  have outputUnique : (o ++ [a]).Nodup := by
    refine List.nodup_append.mpr ⟨nodup, by simp, fun x hx y hy => ?_⟩
    have eq : y = a := by simpa using hy
    exact fun h => noOld ((h.trans eq) ▸ hx)
  have outputPerm : (o ++ [a]).Perm tree.leafOrder := by
    apply (List.perm_ext_iff_of_nodup outputUnique unique).mpr
    intro x
    simp only [List.mem_append, List.mem_singleton, memO]
    refine ⟨fun h => h.elim (fun h => List.mem_toFinset.mp h.1)
      (fun h => List.mem_toFinset.mp (h ▸ leaf)), fun h => ?_⟩
    by_cases ne : x = a
    · exact Or.inr ne
    · exact Or.inl ⟨List.mem_toFinset.mpr h, ne⟩
  apply mem_frontiers_of_uniform_cuts unique outputPerm
  intro cut hc
  have below := forkCut_subset hc
  have leavesL : cut.1 ⊆ tree.leafLabels :=
    fun _ h => below (Finset.mem_union.mpr (Or.inl h))
  have leavesR : cut.2 ⊆ tree.leafLabels :=
    fun _ h => below (Finset.mem_union.mpr (Or.inr h))
  have keepL {x : Nat} (hx : x ∈ cut.1) (ne : x ≠ a) :
      x ∈ cut.1 ∩ tree.leafLabels.erase a :=
    Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨ne, leavesL hx⟩⟩
  have keepR {x : Nat} (hx : x ∈ cut.2) (ne : x ≠ a) :
      x ∈ cut.2 ∩ tree.leafLabels.erase a :=
    Finset.mem_inter.mpr ⟨hx, Finset.mem_erase.mpr ⟨ne, leavesR hx⟩⟩
  have lift {x y : Nat} (cmp : Before o x y) : Before (o ++ [a]) x y :=
    cmp.mono (List.sublist_append_left _ _)
  have bothNonempty := forkCut_children_nonempty hc
  have disj := forkCut_children_disjoint unique hc
  have dir := restricted_orientation_at_cut layout hc
  have lastNe : e ≠ a := fun eq => h.not_mem_sibling unique (eq ▸ inSibling)
  by_cases aL : a ∈ cut.1
  · have neR : ∀ x ∈ cut.2, x ≠ a := fun _ hx eq => Finset.disjoint_left.mp disj aL (eq ▸ hx)
    refine Or.inr ?_
    rcases h.clade_singleton_or_contains_sibling unique (forkCut_clades hc).1 aL with single | contains
    · intro x hx y hy
      have eq := Finset.mem_singleton.mp (single hx)
      exact Before.of_append (memO.mpr ⟨leavesR hy, neR y hy⟩) (by simp [eq])
    · have eL := contains inSibling
      obtain ⟨z, zR⟩ := bothNonempty.2
      have zNe : z ≠ e := fun eq => Finset.disjoint_left.mp disj eL (eq ▸ zR)
      have zBefore := before_of_mem_before_last last (memO.mpr ⟨leavesR zR, neR z zR⟩) zNe
      have back := dir.resolve_left (fun f => Before.asymm nodup zBefore (f e (keepL eL lastNe) z (keepR zR (neR z zR))))
      intro x hx y hy
      by_cases eq : x = a
      · exact Before.of_append (memO.mpr ⟨leavesR hy, neR y hy⟩) (by simp [eq])
      · exact lift (back x (keepL hx eq) y (keepR hy (neR y hy)))
  · by_cases aR : a ∈ cut.2
    · have neL : ∀ x ∈ cut.1, x ≠ a := fun _ hx eq => aL (eq ▸ hx)
      refine Or.inl ?_
      rcases h.clade_singleton_or_contains_sibling unique (forkCut_clades hc).2.1 aR with single | contains
      · intro x hx y hy
        have eq := Finset.mem_singleton.mp (single hy)
        exact Before.of_append (memO.mpr ⟨leavesL hx, neL x hx⟩) (by simp [eq])
      · have eR := contains inSibling
        obtain ⟨z, zL⟩ := bothNonempty.1
        have zNe : z ≠ e := fun eq => Finset.disjoint_left.mp disj (eq ▸ zL) eR
        have zBefore := before_of_mem_before_last last (memO.mpr ⟨leavesL zL, neL z zL⟩) zNe
        have fwd := dir.resolve_right (fun f => Before.asymm nodup zBefore
          (f z (keepL zL (neL z zL)) e (keepR eR lastNe)))
        intro x hx y hy
        by_cases eq : y = a
        · exact Before.of_append (memO.mpr ⟨leavesL hx, neL x hx⟩) (by simp [eq])
        · exact lift (fwd x (keepL hx (neL x hx)) y (keepR hy eq))
    · exact dir.imp (fun f x hx y hy => lift (f x (keepL hx (fun e => aL (e ▸ hx)))
          y (keepR hy (fun e => aR (e ▸ hy)))))
        (fun f x hx y hy => lift (f x (keepL hx (fun e => aL (e ▸ hx)))
          y (keepR hy (fun e => aR (e ▸ hy)))))

theorem Outgroup.mem_leafLabels {tree : PlaneTree} {a b c : Nat} (h : tree.Outgroup a b c) :
    a ∈ tree.leafLabels ∧ b ∈ tree.leafLabels ∧ c ∈ tree.leafLabels := by
  obtain ⟨cut, hc, sep⟩ := h
  have below := forkCut_subset hc
  rcases sep with ⟨ha, hb, hc⟩ | ⟨ha, hb, hc⟩
  · exact ⟨below (Finset.mem_union.mpr (Or.inl ha)), below (Finset.mem_union.mpr (Or.inr hb)),
      below (Finset.mem_union.mpr (Or.inr hc))⟩
  · exact ⟨below (Finset.mem_union.mpr (Or.inr ha)), below (Finset.mem_union.mpr (Or.inl hb)),
      below (Finset.mem_union.mpr (Or.inl hc))⟩

theorem Outgroup.ne_first_third {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {a b c : Nat} (h : tree.Outgroup a b c) : a ≠ c := by
  intro eq
  subst c
  obtain ⟨cut, hc, sep⟩ := h
  have disj := forkCut_children_disjoint unique hc
  rcases sep with ⟨ha, _, ha'⟩ | ⟨ha, _, ha'⟩
  · exact Finset.disjoint_left.mp disj ha ha'
  · exact Finset.disjoint_left.mp disj ha' ha

theorem Outgroup.before_other {tree : PlaneTree} (unique : tree.leafOrder.Nodup)
    {a b c : Nat} (outgroup : tree.Outgroup a b c) {S : Finset Nat}
    {order : List Nat} (layout : order ∈ tree.restrictedFrontiers S)
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (before : Before order a b) :
    Before order a c := by
  obtain ⟨cut, hcut, sep⟩ := outgroup
  have dir := restricted_orientation_at_cut layout hcut
  have nodup := nodup_of_mem_restrictedFrontiers unique layout
  rcases sep with ⟨axe, bxe, cxe⟩ | ⟨axe, bxe, cxe⟩
  · have forward := dir.resolve_right (fun backward => Before.asymm nodup before
      (backward a (Finset.mem_inter.mpr ⟨axe, ha⟩) b (Finset.mem_inter.mpr ⟨bxe, hb⟩)))
    exact forward a (Finset.mem_inter.mpr ⟨axe, ha⟩) c (Finset.mem_inter.mpr ⟨cxe, hc⟩)
  · have backward := dir.resolve_left (fun forward => Before.asymm nodup before
      (forward b (Finset.mem_inter.mpr ⟨bxe, hb⟩) a (Finset.mem_inter.mpr ⟨axe, ha⟩)))
    exact backward c (Finset.mem_inter.mpr ⟨cxe, hc⟩) a (Finset.mem_inter.mpr ⟨axe, ha⟩)

/-- In a restricted order ending at a leaf of a clade, all selected
leaves outside the clade precede all selected leaves of the clade. -/
theorem before_clade_of_restricted_ends_in_clade {tree : PlaneTree}
    (unique : tree.leafOrder.Nodup) {S C : Finset Nat}
    (clade : C ∈ tree.clades) {u : List Nat} {last x y : Nat}
    (layout : u ++ [last] ∈ tree.restrictedFrontiers S)
    (lastIn : last ∈ C) (yIn : y ∈ C) (xOut : x ∉ C)
    (lastS : last ∈ S) (xS : x ∈ S) (yS : y ∈ S)
    (xLeaf : x ∈ tree.leafLabels) :
    Before (u ++ [last]) x y := by
  have xMem : x ∈ u ++ [last] := (mem_of_restricted_frontier layout).mpr ⟨xLeaf, xS⟩
  have xU := (List.mem_append.mp xMem).resolve_right (fun h => xOut ((by simpa using h : x = last) ▸ lastIn))
  have xBefore : Before (u ++ [last]) x last := Before.of_append xU (by simp)
  have nodup := nodup_of_mem_restrictedFrontiers unique layout
  obtain ⟨original, hl, filtered⟩ := Finset.mem_image.mp layout
  obtain ⟨pre, block, post, divided, labels⟩ := clade_is_interval clade hl
  have inBlock {a : Nat} (h : a ∈ C) : a ∈ block := List.mem_toFinset.mp (labels.symm ▸ h)
  have xFull : x ∈ original := (mem_frontiers_perm hl).mem_iff.mpr (List.mem_toFinset.mp xLeaf)
  rw [divided, List.mem_append, List.mem_append] at xFull
  rcases xFull with (head | middle) | tail
  · have ord : Before original x y := divided ▸
      (Before.of_append head (inBlock yIn)).mono (List.sublist_append_left (pre ++ block) post)
    exact filtered ▸ before_filter_of_mem ord xS yS
  · exact (xOut (labels ▸ List.mem_toFinset.mpr middle)).elim
  · have ord : Before original last x := divided ▸
      (Before.of_append (List.mem_append_right _ (inBlock lastIn)) tail)
    exact (Before.asymm nodup xBefore (filtered ▸ before_filter_of_mem ord lastS xS)).elim

end PlaneTree

namespace Tanglegram

/-- Inserting the removed root leaf into the marked clade turns the
opposing outgroups on its witness triple into a genuine bad quartet. -/
theorem badQuartets_nonempty_of_markedTriplet (T U : Tanglegram)
    {C : Finset Nat} {d : Nat} {r : PlaneTree}
    (rightFork : T.right = .fork r (.leaf d)) (dLeaf : d ∈ T.labels)
    (clade : insert d C ∈ T.left.clades) (retained : U.labels = T.labels.erase d)
    (keptL : ∀ S ⊆ U.labels, U.left.restrictedFrontiers S = T.left.restrictedFrontiers S)
    (keptR : ∀ S ⊆ U.labels, U.right.restrictedFrontiers S = T.right.restrictedFrontiers S)
    (marked : PlaneTree.MarkedTriplet U C) : T.badQuartets.Nonempty := by
  obtain ⟨x, y, z, xOut, yIn, zOut, outL, outR⟩ := marked
  obtain ⟨xU, yU, zU⟩ := outL.mem_leafLabels
  change x ∈ U.labels at xU
  change y ∈ U.labels at yU
  change z ∈ U.labels at zU
  have xd : x ≠ d := (Finset.mem_erase.mp (retained ▸ xU)).1
  have yd : y ≠ d := (Finset.mem_erase.mp (retained ▸ yU)).1
  have zd : z ≠ d := (Finset.mem_erase.mp (retained ▸ zU)).1
  have xT := (Finset.mem_erase.mp (retained ▸ xU)).2
  have yT := (Finset.mem_erase.mp (retained ▸ yU)).2
  have zT := (Finset.mem_erase.mp (retained ▸ zU)).2
  have xy : x ≠ y := fun eq => xOut (eq ▸ yIn)
  have xz := outL.ne_first_third U.leftNodup
  have yz : y ≠ z := fun eq => zOut (eq ▸ yIn)
  let S : Finset Nat := {x, y, z}
  let Q : Finset Nat := insert d S
  have qIn : Q ⊆ T.labels := by
    rw [Finset.insert_subset_iff]
    refine ⟨dLeaf, ?_⟩
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact xT
    · exact yT
    · exact zT
  have qSize : Q.card = 4 := by simp [Q, S, xd.symm, yd.symm, zd.symm, xy, xz, yz]
  have dQ : d ∈ Q := by simp [Q]
  have xQ : x ∈ Q := by simp [Q, S]
  have yQ : y ∈ Q := by simp [Q, S]
  have zQ : z ∈ Q := by simp [Q, S]
  have sSub : S ⊆ U.labels := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact xU
    · exact yU
    · exact zU
  have sq : S ⊆ Q := Finset.subset_insert _ _
  refine ⟨Q, (T.mem_badQuartets Q).mpr ⟨qIn, qSize, ?_⟩⟩
  intro common
  obtain ⟨initial, hIni⟩ := common
  obtain ⟨iL, iR⟩ := Finset.mem_inter.mp hIni
  have ends : ∃ o, o ++ [d] ∈ T.left.restrictedFrontiers Q ∧
      o ++ [d] ∈ T.right.restrictedFrontiers Q := by
    rw [rightFork] at iR
    obtain ⟨w, hw, last, hLast, order⟩ := PlaneTree.mem_restrictedFrontiers_fork.mp iR
    have lastEq : last = [d] := by
      apply PlaneTree.eq_singleton_of_restrictedFrontiers_inter (by simp [PlaneTree.leafOrder]) _ hLast
      simpa [PlaneTree.leafLabels, PlaneTree.leafOrder] using dQ
    subst last
    rcases order with forward | backward
    · exact ⟨w, forward ▸ iL, rightFork.symm ▸ PlaneTree.mem_restrictedFrontiers_fork.mpr
        ⟨w, hw, [d], hLast, Or.inl rfl⟩⟩
    · refine ⟨w.reverse, ?_, ?_⟩
      · simpa [← backward, List.reverse_append] using PlaneTree.reverse_mem_restrictedFrontiers iL
      · rw [rightFork]
        simpa [← backward, List.reverse_append] using PlaneTree.reverse_mem_restrictedFrontiers iR
  obtain ⟨o, oL, oR⟩ := ends
  have xBefore := PlaneTree.before_clade_of_restricted_ends_in_clade T.leftNodup clade oL
    (Finset.mem_insert_self _ _) (Finset.mem_insert.mpr (Or.inr yIn))
    (fun h => (Finset.mem_insert.mp h).elim xd xOut) dQ xQ yQ xT
  have zBefore := PlaneTree.before_clade_of_restricted_ends_in_clade T.leftNodup clade oL
    (Finset.mem_insert_self _ _) (Finset.mem_insert.mpr (Or.inr yIn))
    (fun h => (Finset.mem_insert.mp h).elim zd zOut) dQ zQ yQ zT
  let order := (o ++ [d]).filter (fun a => decide (a ∈ S))
  have lo : order ∈ U.left.restrictedFrontiers S := by
    rw [keptL S sSub]
    exact PlaneTree.filter_mem_restrictedFrontiers_of_subset sq oL
  have ro : order ∈ U.right.restrictedFrontiers S := by
    rw [keptR S sSub]
    exact PlaneTree.filter_mem_restrictedFrontiers_of_subset sq oR
  have xs : x ∈ S := by simp [S]
  have ys : y ∈ S := by simp [S]
  have zs : z ∈ S := by simp [S]
  have xz := outL.before_other U.leftNodup lo xs ys zs (PlaneTree.before_filter_of_mem xBefore xs ys)
  have zx := outR.swap_inner.before_other U.rightNodup ro zs ys xs
    (PlaneTree.before_filter_of_mem zBefore zs ys)
  exact Before.asymm (PlaneTree.nodup_of_mem_restrictedFrontiers U.leftNodup lo) xz zx

end Tanglegram

namespace PlaneTree

theorem exists_eq_leaf_of_card_leafLabels_one {t : PlaneTree} (unique : t.leafOrder.Nodup)
    (card : t.leafLabels.card = 1) : ∃ a : Nat, t = .leaf a := by
  have size : t.leafOrder.length = 1 := by
    rw [← List.toFinset_card_of_nodup unique]
    exact card
  cases t with
  | leaf a => exact ⟨a, rfl⟩
  | fork left right =>
      have h₁ := List.length_pos_iff.mpr (leafOrder_nonempty left)
      have h₂ := List.length_pos_iff.mpr (leafOrder_nonempty right)
      simp only [leafOrder, List.length_append] at size
      omega

end PlaneTree

/-- In the remaining root case, delete the right singleton root leaf.
Its sibling clade either reaches an extreme of a common order and permits
reinsertion, or it provides the three-leaf marked obstruction. -/
theorem singletonRootCase : SingletonRootCase := by
  intro T cells noBad proper middleNonempty aCard dCard
  have uniqueL : (cells.lA.leafOrder ++ cells.lMD.leafOrder).Nodup := by
    simpa only [cells.leftFork, PlaneTree.leafOrder] using T.leftNodup
  have uniqueR : (cells.rAM.leafOrder ++ cells.rD.leafOrder).Nodup := by
    simpa only [cells.rightFork, PlaneTree.leafOrder] using T.rightNodup
  obtain ⟨a, aIsLeaf⟩ := PlaneTree.exists_eq_leaf_of_card_leafLabels_one
    (List.nodup_append.mp uniqueL).1 (by rwa [cells.aLeaves])
  obtain ⟨d, dIsLeaf⟩ := PlaneTree.exists_eq_leaf_of_card_leafLabels_one
    (List.nodup_append.mp uniqueR).2.1 (by rwa [cells.dLeaves])
  have aSet : cells.A = {a} := by
    simpa [aIsLeaf, PlaneTree.leafLabels, PlaneTree.leafOrder] using cells.aLeaves.symm
  have dSet : cells.D = {d} := by
    simpa [dIsLeaf, PlaneTree.leafLabels, PlaneTree.leafOrder] using cells.dLeaves.symm
  have aA : a ∈ cells.A := by simp [aSet]
  have dD : d ∈ cells.D := by simp [dSet]
  have aNe : a ≠ d := fun h => Finset.disjoint_left.mp cells.disjAD aA (h ▸ dD)
  have fullL : T.left = .fork (.leaf a) cells.lMD := by
    simpa [aIsLeaf] using cells.leftFork
  have fullR : T.right = .fork cells.rAM (.leaf d) := by
    simpa [dIsLeaf] using cells.rightFork
  have labels : T.labels = cells.A ∪ (cells.M ∪ cells.D) := by
    change T.left.leafLabels = _
    rw [cells.leftFork, PlaneTree.leafLabels_fork, cells.aLeaves, cells.mdLeaves]
  have aLeaf : a ∈ T.labels := labels.symm ▸ Finset.mem_union.mpr (Or.inl aA)
  have dLeaf : d ∈ T.labels := labels.symm ▸ Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inr dD)))
  have dInLeft : d ∈ cells.lMD.leafLabels := cells.mdLeaves.symm ▸ Finset.mem_union.mpr (Or.inr dD)
  have notSingle : cells.lMD ≠ .leaf d := by
    obtain ⟨m, hm⟩ := middleNonempty
    have neq : m ≠ d := fun eq => Finset.disjoint_left.mp cells.disjMD hm (eq ▸ dD)
    have inMD : m ∈ cells.lMD.leafLabels := cells.mdLeaves.symm ▸ Finset.mem_union.mpr (Or.inl hm)
    intro eq
    exact neq (by simpa [eq, PlaneTree.leafLabels, PlaneTree.leafOrder] using inMD)
  obtain ⟨sibling, inMD⟩ := PlaneTree.exists_hasSibling dInLeft notSingle
  have siblingOf : T.left.HasSibling d sibling := by
    rw [fullL]
    exact inMD.imp PlaneTree.IsSubtree.right PlaneTree.IsSubtree.right
  let S := T.labels.erase d
  have subset : S ⊆ T.labels := Finset.erase_subset _ _
  have sNonempty : S.Nonempty := ⟨a, Finset.mem_erase.mpr ⟨aNe, aLeaf⟩⟩
  have properS : S ⊂ T.labels :=
    (Finset.ssubset_iff_of_subset subset).mpr ⟨d, dLeaf, Finset.notMem_erase _ _⟩
  have planarS := proper S properS
  have inclL : S ⊆ T.left.leafLabels := subset
  have inclR : S ⊆ T.right.leafLabels := by simpa [PlaneTree.leafLabels, ← T.sameLabels] using inclL
  obtain ⟨l, hl⟩ := PlaneTree.exists_prune_of_nonempty_subset inclL sNonempty
  obtain ⟨r, hr⟩ := PlaneTree.exists_prune_of_nonempty_subset inclR sNonempty
  have lLabels := PlaneTree.leafLabels_prune_of_subset inclL hl
  have rLabels := PlaneTree.leafLabels_prune_of_subset inclR hr
  let U : Tanglegram := ⟨l, r, PlaneTree.nodup_prune T.leftNodup hl,
    PlaneTree.nodup_prune T.rightNodup hr, lLabels.trans rLabels.symm⟩
  have uLabels : U.labels = S := lLabels
  have representL : T.left.restrictedFrontiers S = U.left.frontiers := by
    rw [PlaneTree.restrictedFrontiers_eq_prune, hl]
    rfl
  have representR : T.right.restrictedFrontiers S = U.right.frontiers := by
    rw [PlaneTree.restrictedFrontiers_eq_prune, hr]
    rfl
  have common : (U.left.frontiers ∩ U.right.frontiers).Nonempty := by
    rwa [Tanglegram.planarOn, representL, representR] at planarS
  by_cases exposed : PlaneTree.ExposedAtStart U sibling.leafLabels
  · obtain ⟨o, ho, e, eSibling, begins⟩ := exposed
    obtain ⟨oL, oR⟩ := Finset.mem_inter.mp ho
    have revL := PlaneTree.reverse_mem_frontiers oL
    have revR := PlaneTree.reverse_mem_frontiers oR
    have last : o.reverse.getLast? = some e := by simpa using begins
    rw [← representL] at revL
    rw [← representR, fullR] at revR
    have noD : Disjoint (PlaneTree.leaf d).leafLabels S := by
      apply Finset.disjoint_left.mpr
      intro x hx hS
      have eq : x = d := by simpa [PlaneTree.leafLabels, PlaneTree.leafOrder] using hx
      exact (Finset.mem_erase.mp hS).1 eq
    have left := siblingOf.append_to_frontier T.leftNodup revL last eSibling dLeaf
    have rightInner := PlaneTree.mem_left_restricted_of_fork noD revR
    have cov : cells.rAM.leafLabels ⊆ S := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨?_, ?_⟩
      · intro eq
        have h : d ∈ cells.A ∪ cells.M := cells.amLeaves ▸ (eq ▸ hx)
        rcases Finset.mem_union.mp h with h | h
        · exact Finset.disjoint_left.mp cells.disjAD h dD
        · exact Finset.disjoint_left.mp cells.disjMD h dD
      · rw [labels]
        rcases Finset.mem_union.mp (cells.amLeaves ▸ hx) with ha | hm
        · exact Finset.mem_union.mpr (Or.inl ha)
        · exact Finset.mem_union.mpr (Or.inr (Finset.mem_union.mpr (Or.inl hm)))
    rw [PlaneTree.restrictedFrontiers_eq_frontiers_of_covers cov] at rightInner
    refine ⟨o.reverse ++ [d], Finset.mem_inter.mpr ⟨left, ?_⟩⟩
    rw [fullR]
    exact PlaneTree.mem_frontiers_fork.mpr ⟨o.reverse, rightInner, [d],
      PlaneTree.leafOrder_mem_frontiers (.leaf d), Or.inl rfl⟩
  · have survives := siblingOf.sibling_subtree_after_prune T.leftNodup hl
    have marked := PlaneTree.markedTriplet_of_not_exposed U survives common exposed
    have upset := T.badQuartets_nonempty_of_markedTriplet U fullR dLeaf
      siblingOf.insert_mem_clades uLabels
      (fun X h => PlaneTree.restrictedFrontiers_prune_subset hl (uLabels ▸ h))
      (fun X h => PlaneTree.restrictedFrontiers_prune_subset hr (uLabels ▸ h)) marked
    simp [noBad] at upset

/-- Czabarka, Székely and Wagner's criterion for the concrete PlaneTree model. -/
theorem quartetCriterion : QuartetCriterion :=
  quartetCriterion_of_singleton_root_case singletonRootCase

end Tanglegrams
