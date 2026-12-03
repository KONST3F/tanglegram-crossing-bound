import Tanglegrams.CladePlacement
import Tanglegrams.PortAngles
import Tanglegrams.CladeIntervals
import Tanglegrams.IrreducibleLayout

/-! The position and local boundary angles of a real protected-tree attachment. -/

namespace Tanglegrams

namespace ProtectedTree

theorem attachment_cluster_is_clade {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster)) :
    cluster.leafLabels ∈ tree.skeleton.clades := by
  induction tree generalizing path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right hl hr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (hl found))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (hr found))
  | attach before stored main ih =>
      cases path with
      | nil =>
          have heq : main.skeleton = cluster := (Prod.mk.inj (Option.some.inj found)).2
          rw [← heq]
          exact main.skeleton.leafOrder_mem_clades
      | cons direction tail =>
          cases direction
          · exact ih found
          · simp [attachmentAt] at found

/-- In the actual protected order, a boundary from `gapBounds` is exactly
an angle whose adjacent ports lie on opposite sides of the attachment clade. -/
theorem crossesAt_iff_gapBounds {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster))
    (branches : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (hBounds : tree.gapBounds branches path = some bounds)
    (hn : (tree.protectedOrder branches).Nodup) (gap : Nat) :
    PortAngles.CrossesAt cluster.leafLabels (tree.protectedOrder branches) gap ↔
      gap = bounds.1 ∨ gap = bounds.2 := by
  obtain ⟨pre, mid, post, hOrder, hmid, rfl⟩ :=
    cluster_at_gap_bounds found branches hBounds
  have hs : tree.protectedOrder branches = pre ++ (mid ++ post) := by
    simpa [List.append_assoc] using hOrder
  have hLabels : mid.toFinset = cluster.leafLabels := List.toFinset_eq_of_perm _ _ hmid
  have hMidLength : 0 < mid.length := by
    rw [hmid.length_eq]
    exact List.length_pos_iff.mpr cluster.leafOrder_nonempty
  rw [← hLabels, hs]
  exact PortAngles.crossesAt_iff_boundaries pre mid post (hs ▸ hn) hMidLength gap

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

theorem bush_placement_exists (inside : kept ⊆ T.labels) (v : pair.BushVertex) :
    Nonempty ((pair.skeletonPair inside).CladePlacement (pair.clusterOf v).leafLabels) := by
  have hC := ProtectedTree.attachment_cluster_is_clade (pair.vertex_attachment v)
  cases v with
  | inl a =>
      exact Tanglegram.clade_placement (T := pair.skeletonPair inside) (Or.inl rfl) hC
  | inr a =>
      exact Tanglegram.clade_placement (T := pair.skeletonPair inside) (Or.inr rfl) hC

/-- Every actual bush sits at the root edge, at a common-clade edge, or
at a private split inside the expansion of its least common covering clade. -/
noncomputable def bushPlacement (inside : kept ⊆ T.labels) (v : pair.BushVertex) :
    (pair.skeletonPair inside).CladePlacement (pair.clusterOf v).leafLabels :=
  Classical.choice (pair.bush_placement_exists inside v)

end ProtectedPair

namespace Tanglegram

/-- For a private clade, its two permissible local corners are precisely the
boundaries of its interval of child ports. No local port belongs to both
corners. The up port is represented by `none`. -/
theorem private_local_angles {T : Tanglegram} {t q : PlaneTree} {D : Finset Nat}
    (hside : t = T.left ∨ t = T.right) (hD : D ∈ t.clades)
    (hprivate : D ∉ T.commonClades) (cover : T.CommonCover D)
    (hpr : t.prune (T.localPorts cover.clade.val) = some q)
    {order : List Nat} (ho : order ∈ q.frontiers) :
    ∃ i j : Nat, i < j ∧ j ≤ order.length ∧
      (∀ gap, PortAngles.CrossesAt (D ∩ T.localPorts cover.clade.val) order gap ↔
        gap = i ∨ gap = j) ∧
      (∀ port, ¬ (PortAngles.Incident order i port ∧ PortAngles.Incident order j port)) := by
  obtain ⟨_, portCount, proper, _⟩ := private_clade_at_cover hside hD hprivate cover
  have hclade := private_ports_mem_projected_clades hD cover hpr portCount
  have hN : t.leafOrder.Nodup := by
    rcases hside with rfl | rfl
    · exact T.leftNodup
    · exact T.rightNodup
  have hOrderN : order.Nodup :=
    (PlaneTree.mem_frontiers_perm ho).nodup_iff.mpr (PlaneTree.prune_leafOrder_nodup hpr hN)
  have hcover : cover.clade.val ∈ t.clades := by
    rcases hside with rfl | rfl
    · exact (Finset.mem_inter.mp cover.clade.property).1
    · exact (Finset.mem_inter.mp cover.clade.property).2
  have hportsInTree : T.localPorts cover.clade.val ⊆ t.leafLabels :=
    localPorts_subset.trans (PlaneTree.subset_leafOrder_of_mem_clades hcover)
  have hOrderLabels : order.toFinset = T.localPorts cover.clade.val := by
    calc
      order.toFinset = q.leafLabels :=
        List.toFinset_eq_of_perm _ _ (PlaneTree.mem_frontiers_perm ho)
      _ = T.localPorts cover.clade.val :=
        (PlaneTree.leafLabels_prune_some hpr).trans (Finset.inter_eq_right.mpr hportsInTree)
  obtain ⟨pre, mid, post, horder, hmidLabels⟩ := PlaneTree.clade_is_interval hclade ho
  have hs : order = pre ++ (mid ++ post) := by simpa [List.append_assoc] using horder
  have hn : (pre ++ (mid ++ post)).Nodup := hs ▸ hOrderN
  have hMidN : mid.Nodup := (List.nodup_append.mp (List.nodup_append.mp hn).2.1).1
  have hmid : 1 < mid.length := by
    rw [← List.toFinset_card_of_nodup hMidN, hmidLabels]
    exact portCount
  have houtside : 0 < pre.length + post.length := by
    by_contra hn
    have hpre : pre = [] := List.length_eq_zero_iff.mp (by omega)
    have hpost : post = [] := List.length_eq_zero_iff.mp (by omega)
    have heq : order = mid := by simp [hs, hpre, hpost]
    exact proper.ne (hmidLabels.symm.trans (heq ▸ hOrderLabels))
  refine ⟨pre.length, pre.length + mid.length, by omega, ?_, ?_, ?_⟩
  · simp [hs]
  · intro gap
    rw [hs, ← hmidLabels]
    exact PortAngles.crossesAt_iff_boundaries pre mid post hn (lt_trans Nat.zero_lt_one hmid) gap
  · intro port
    rw [hs]
    exact PortAngles.private_boundaries_disjoint pre mid post hn hmid houtside

end Tanglegram
end Tanglegrams
