import Tanglegrams.PhysicalBushProjection

/-! Convert actual clade witnesses into attachment tracks after changing the root
or projecting to a few protected terminals. -/

namespace Tanglegrams
namespace PlaneTree

private theorem children_labels_disjoint_at_fork {l r : PlaneTree}
    (hn : (PlaneTree.fork l r).leafOrder.Nodup) : Disjoint l.leafLabels r.leafLabels :=
  forkCut_children_disjoint hn (mem_forkCuts_fork.mpr (Or.inl rfl))

private theorem GraftContext.nodup_subtree (c : GraftContext) (t : PlaneTree)
    (hn : (c.fill t).leafOrder.Nodup) : t.leafOrder.Nodup := by
  induction c with
  | hole => exact hn
  | left c s ih => exact ih (List.nodup_append.mp hn).1
  | right s c ih => exact ih (List.nodup_append.mp hn).2.1

private theorem GraftContext.clade_mem_fill (c : GraftContext) {t : PlaneTree} {C : Finset Nat}
    (hC : C ∈ t.clades) : C ∈ (c.fill t).clades := by
  induction c with
  | hole => exact hC
  | left _ _ ih => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl ih))
  | right _ _ ih => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr ih))

theorem GraftContext.clade_inside_subtree (c : GraftContext) (t : PlaneTree)
    {C : Finset Nat} (hn : (c.fill t).leafOrder.Nodup)
    (hC : C ∈ (c.fill t).clades) (hsub : C ⊆ t.leafLabels) : C ∈ t.clades := by
  induction c with
  | hole => exact hC
  | left c s ih =>
      have hdis := children_labels_disjoint_at_fork
        (l := c.fill t) (r := s) hn
      have hbase := subset_leafOrder_of_mem_clades (c.leafLabels_mem_clades t)
      rcases Finset.mem_insert.mp hC with heq | hd
      · obtain ⟨a, ha⟩ := s.leafLabels_nonempty
        have hmem : a ∈ C := by
          rw [heq]
          exact List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_toFinset.mp ha))
        exact (Finset.disjoint_left.mp hdis (hbase (hsub hmem)) ha).elim
      · rcases Finset.mem_union.mp hd with hl | hr
        · exact ih (List.nodup_append.mp hn).1 hl
        · obtain ⟨a, ha⟩ := nonempty_of_mem_clades hr
          exact (Finset.disjoint_left.mp hdis (hbase (hsub ha))
            (subset_leafOrder_of_mem_clades hr ha)).elim
  | right s c ih =>
      have hdis := children_labels_disjoint_at_fork
        (l := s) (r := c.fill t) hn
      have hbase := subset_leafOrder_of_mem_clades (c.leafLabels_mem_clades t)
      rcases Finset.mem_insert.mp hC with heq | hd
      · obtain ⟨a, ha⟩ := s.leafLabels_nonempty
        have hmem : a ∈ C := by
          rw [heq]
          exact List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_toFinset.mp ha))
        exact (Finset.disjoint_left.mp hdis ha (hbase (hsub hmem))).elim
      · rcases Finset.mem_union.mp hd with hl | hr
        · obtain ⟨a, ha⟩ := nonempty_of_mem_clades hl
          exact (Finset.disjoint_left.mp hdis (subset_leafOrder_of_mem_clades hl ha)
            (hbase (hsub ha))).elim
        · exact ih (List.nodup_append.mp hn).2.1 hr

private theorem clade_meeting_two_children_eq {l r : PlaneTree} {C : Finset Nat}
    (hn : (PlaneTree.fork l r).leafOrder.Nodup) (hC : C ∈ (PlaneTree.fork l r).clades)
    {a b : Nat} (ha : a ∈ C) (hal : a ∈ l.leafLabels) (hb : b ∈ C)
    (hbr : b ∈ r.leafLabels) : C = (PlaneTree.fork l r).leafLabels := by
  have hd := children_labels_disjoint_at_fork (l := l) (r := r) hn
  rcases Finset.mem_insert.mp hC with eq | hc
  · exact eq
  · rcases Finset.mem_union.mp hc with hc | hc
    · exact (Finset.disjoint_left.mp hd (subset_leafOrder_of_mem_clades hc hb) hbr).elim
    · exact (Finset.disjoint_left.mp hd hal (subset_leafOrder_of_mem_clades hc ha)).elim

end PlaneTree

namespace ProtectedTree

/-- In a valid annotation its skeleton contains precisely the protected labels. -/
theorem valid_skeleton_leafLabels {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) :
    tree.skeleton.leafLabels = tree.tree.leafLabels ∩ kept := by
  induction tree with
  | leaf a =>
      have ha : a ∈ kept := valid
      simp [skeleton, tree, PlaneTree.leafLabels, PlaneTree.leafOrder, ha]
  | branch left right hl hr =>
      simp only [skeleton, tree, PlaneTree.leafLabels_fork, hl valid.1, hr valid.2]
      ext a
      simp only [Finset.mem_union, Finset.mem_inter]
      tauto
  | attach before stored main ih =>
      have hstored {a : Nat} (ha : a ∈ stored.leafLabels) : a ∉ kept :=
        valid.1 a (List.mem_toFinset.mp ha)
      cases before <;> simp only [skeleton, tree, Bool.false_eq_true, ite_false, ite_true,
        PlaneTree.leafLabels_fork, ih valid.2]
      all_goals
        ext a
        simp only [Finset.mem_union, Finset.mem_inter]
        constructor
        · rintro ⟨ha, hk⟩
          exact ⟨by tauto, hk⟩
        · rintro ⟨ha, hk⟩
          exact ⟨by
            rcases ha with ha | ha
            · first | exact ha | exact (hstored ha hk).elim
            · first | exact ha | exact (hstored ha hk).elim,
            hk⟩

private def attachmentParent (before : Bool) (bush : PlaneTree) (main : ProtectedTree) :
    PlaneTree :=
  if before then .fork bush main.tree else .fork main.tree bush

private theorem attachmentParent_leafLabels (before : Bool) (bush : PlaneTree)
    (main : ProtectedTree) :
    (attachmentParent before bush main).leafLabels = bush.leafLabels ∪ main.tree.leafLabels := by
  cases before <;> simp [attachmentParent, Finset.union_comm]

/-- The parent of an attachment is a real subtree whose other child has the
specified protected skeleton. -/
private theorem attachment_parent_context {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster)) :
    ∃ c : PlaneTree.GraftContext, ∃ main : ProtectedTree, ∃ before : Bool,
      tree.tree = c.fill (attachmentParent before bush main) ∧
      main.skeleton = cluster ∧ main.Valid kept := by
  induction tree generalizing path with
  | leaf a => simp [attachmentAt] at found
  | branch left right hl hr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · obtain ⟨c, main, before, hc, hcluster, hv⟩ := hl valid.1 found
            exact ⟨.left c right.tree, main, before,
              congrArg (fun t => PlaneTree.fork t right.tree) hc, hcluster, hv⟩
          · obtain ⟨c, main, before, hc, hcluster, hv⟩ := hr valid.2 found
            exact ⟨.right left.tree c, main, before,
              congrArg (PlaneTree.fork left.tree) hc, hcluster, hv⟩
  | attach before stored outer ih =>
      cases path with
      | nil =>
          obtain ⟨heq, hs⟩ := Prod.mk.inj (Option.some.inj found)
          subst bush
          exact ⟨.hole, outer, before, rfl, hs, valid.2⟩
      | cons direction tail =>
          cases direction
          · obtain ⟨c, main, inner, hc, hcluster, hv⟩ := ih valid.2 found
            cases before
            · exact ⟨.left c stored, main, inner,
                congrArg (fun t => PlaneTree.fork t stored) hc, hcluster, hv⟩
            · exact ⟨.right stored c, main, inner,
                congrArg (PlaneTree.fork stored) hc, hcluster, hv⟩
          · simp [attachmentAt] at found

/-- The physical sibling of the bush is a clade with exactly the protected
attachment labels, and is disjoint from the bush itself. -/
theorem clade_beside_attachment {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) (unique : tree.tree.leafOrder.Nodup)
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster)) :
    ∃ C ∈ tree.tree.clades, Disjoint C bush.leafLabels ∧ C ∩ kept = cluster.leafLabels := by
  obtain ⟨context, main, before, parent, protectedEq, mainValid⟩ := attachment_parent_context valid found
  refine ⟨main.tree.leafLabels, ?_, ?_, ?_⟩
  · rw [parent]
    apply context.clade_mem_fill
    cases before with
    | false => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inl main.tree.leafOrder_mem_clades))
    | true => exact Finset.mem_insert_of_mem (Finset.mem_union.mpr (Or.inr main.tree.leafOrder_mem_clades))
  · have parentUnique := context.nodup_subtree _ (parent ▸ unique)
    cases before
    · exact PlaneTree.children_labels_disjoint_at_fork parentUnique
    · exact (PlaneTree.children_labels_disjoint_at_fork parentUnique).symm
  · rw [← protectedEq]
    exact (valid_skeleton_leafLabels mainValid).symm

/-- In the physical tree, the parent of the bush is a clade containing the
bush whose protected labels are precisely its attachment cluster. -/
theorem clade_covering_attachment {tree : ProtectedTree} {kept : Finset Nat}
    (valid : tree.Valid kept) {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster)) :
    ∃ C ∈ tree.tree.clades, bush.leafLabels ⊆ C ∧ C ∩ kept = cluster.leafLabels := by
  obtain ⟨c, main, before, htree, hcluster, hmain⟩ :=
    attachment_parent_context valid found
  let parent := attachmentParent before bush main
  have hpLabels : parent.leafLabels = bush.leafLabels ∪ main.tree.leafLabels :=
    attachmentParent_leafLabels before bush main
  have hpClade : parent.leafLabels ∈ tree.tree.clades := by
    rw [htree]
    exact c.leafLabels_mem_clades parent
  refine ⟨parent.leafLabels, hpClade, ?_, ?_⟩
  · intro a ha
    rw [hpLabels]
    exact Finset.mem_union_left _ ha
  · rw [hpLabels, ← hcluster, valid_skeleton_leafLabels hmain]
    ext a
    simp only [Finset.mem_inter, Finset.mem_union]
    constructor
    · rintro ⟨ha | ha, hk⟩
      · exact (bushAt_not_kept valid (bushAt_of_attachmentAt found) a
          (List.mem_toFinset.mp ha) hk).elim
      · exact ⟨ha, hk⟩
    · exact fun ⟨ha, hk⟩ => ⟨Or.inr ha, hk⟩

/-- A clade containing a bush leaf and a protected leaf also contains the
whole protected attachment cluster. -/
theorem attachment_cluster_subset_of_clade {tree : ProtectedTree} {kept C : Finset Nat}
    (valid : tree.Valid kept) (hn : tree.tree.leafOrder.Nodup)
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (hC : C ∈ tree.tree.clades) {x z : Nat}
    (hx : x ∈ bush.leafLabels) (hxC : x ∈ C) (hzC : z ∈ C) (hz : z ∈ kept) :
    cluster.leafLabels ⊆ C := by
  obtain ⟨c, main, before, htree, hcluster, hmain⟩ :=
    attachment_parent_context valid found
  let parent := attachmentParent before bush main
  have hpLabels : parent.leafLabels = bush.leafLabels ∪ main.tree.leafLabels :=
    attachmentParent_leafLabels before bush main
  have hpClade : parent.leafLabels ∈ tree.tree.clades := by
    rw [htree]
    exact c.leafLabels_mem_clades parent
  have hpSub : parent.leafLabels ⊆ C := by
    rcases PlaneTree.clades_laminar hn hpClade hC with hPC | hCP | hd
    · exact hPC
    · have hparentN : parent.leafOrder.Nodup := c.nodup_subtree parent (htree ▸ hn)
      have hCParent : C ∈ parent.clades :=
        c.clade_inside_subtree parent (htree ▸ hn) (htree ▸ hC) hCP
      have hzMain : z ∈ main.tree.leafLabels := by
        have hz' := hCP hzC
        rw [hpLabels, Finset.mem_union] at hz'
        exact hz'.resolve_left (fun h => bushAt_not_kept valid (bushAt_of_attachmentAt found)
          z (List.mem_toFinset.mp h) hz)
      have hEq : C = parent.leafLabels := by
        cases before
        · exact PlaneTree.clade_meeting_two_children_eq hparentN hCParent hzC hzMain hxC hx
        · exact PlaneTree.clade_meeting_two_children_eq hparentN hCParent hxC hx hzC hzMain
      exact hEq.ge
    · rw [hpLabels] at hd
      exact (Finset.disjoint_left.mp hd (Finset.mem_union_left _ hx) hxC).elim
  rw [← hcluster, valid_skeleton_leafLabels hmain]
  intro a ha
  apply hpSub
  rw [hpLabels]
  exact Finset.mem_union_right _ (Finset.mem_inter.mp ha).1

/-- A clade containing exactly the protected terminal z forces the singleton
track for every bush that it meets. -/
theorem attachment_singleton_of_clade {tree : ProtectedTree} {kept C : Finset Nat}
    (valid : tree.Valid kept) (hn : tree.tree.leafOrder.Nodup)
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (hC : C ∈ tree.tree.clades) {x z : Nat}
    (hx : x ∈ bush.leafLabels) (hxC : x ∈ C) (hCkept : C ∩ kept = {z}) :
    cluster.leafLabels = {z} := by
  have hz : z ∈ C ∩ kept := by simp [hCkept]
  have hsub := attachment_cluster_subset_of_clade valid hn found hC hx hxC
    (Finset.mem_inter.mp hz).1 (Finset.mem_inter.mp hz).2
  have hs : cluster.leafLabels ⊆ {z} := by
    rw [← hCkept]
    intro a ha
    refine Finset.mem_inter.mpr ⟨hsub ha, ?_⟩
    have hmem := cluster_label_mem_skeleton found (List.mem_toFinset.mp ha)
    have hsk : a ∈ tree.skeleton.leafLabels := List.mem_toFinset.mpr hmem
    rw [valid_skeleton_leafLabels valid] at hsk
    exact (Finset.mem_inter.mp hsk).2
  obtain ⟨a, ha⟩ := cluster.leafLabels_nonempty
  have heq : a = z := Finset.mem_singleton.mp (hs ha)
  exact Finset.Subset.antisymm hs (Finset.singleton_subset_iff.mpr (heq ▸ ha))

/-- A bush outside a clade containing all protected terminals attaches to
the full protected cluster. -/
theorem attachment_full_of_outside_clade {tree : ProtectedTree} {kept C : Finset Nat}
    (valid : tree.Valid kept) (hn : tree.tree.leafOrder.Nodup)
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (hC : C ∈ tree.tree.clades) {x : Nat}
    (hx : x ∈ bush.leafLabels) (hxC : x ∉ C) (hkept : kept ⊆ C) :
    cluster.leafLabels = kept := by
  obtain ⟨c, main, before, htree, hcluster, hmain⟩ :=
    attachment_parent_context valid found
  let parent := attachmentParent before bush main
  have hpLabels : parent.leafLabels = bush.leafLabels ∪ main.tree.leafLabels :=
    attachmentParent_leafLabels before bush main
  have hpClade : parent.leafLabels ∈ tree.tree.clades := by
    rw [htree]
    exact c.leafLabels_mem_clades parent
  have hCP : C ⊆ parent.leafLabels := by
    rcases PlaneTree.clades_laminar hn hpClade hC with hPC | hCP | hd
    · exact (hxC (hPC (by rw [hpLabels]; exact Finset.mem_union_left _ hx))).elim
    · exact hCP
    · obtain ⟨z, hzM, hzK⟩ := exists_kept_leaf hmain
      rw [hpLabels] at hd
      exact (Finset.disjoint_left.mp hd (Finset.mem_union_right _ hzM) (hkept hzK)).elim
  rw [← hcluster, valid_skeleton_leafLabels hmain]
  apply Finset.inter_eq_right.mpr
  intro a ha
  have hp := hCP (hkept ha)
  rw [hpLabels, Finset.mem_union] at hp
  exact hp.resolve_left (fun h => bushAt_not_kept valid (bushAt_of_attachmentAt found)
    a (List.mem_toFinset.mp h) ha)

end ProtectedTree
end Tanglegrams
