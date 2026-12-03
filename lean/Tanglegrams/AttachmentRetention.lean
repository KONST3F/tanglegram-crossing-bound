import Tanglegrams.AttachmentTracks
import Tanglegrams.IrreducibleDepth

/-! Retaining at least one protected descendant of an attachment preserves
its attaching vertex, and intersects its protected cluster with the new set. -/

namespace Tanglegrams
namespace ProtectedTree

private theorem protected_child_exists {tree : ProtectedTree} {s : Finset Nat}
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (hn : (cluster.leafLabels ∩ s).Nonempty) (valid : tree.Valid kept) :
    ∃ new, tree.tree.protect s = some new := by
  obtain ⟨a, ha⟩ := hn
  have haS := (Finset.mem_inter.mp ha).2
  have haSkel : a ∈ tree.skeleton.leafLabels :=
    List.mem_toFinset.mpr (cluster_label_mem_skeleton found
      (List.mem_toFinset.mp (Finset.mem_inter.mp ha).1))
  rw [valid_skeleton_leafLabels valid] at haSkel
  cases hp : tree.tree.protect s with
  | none =>
      have h := tree.tree.protect_spec s
      rw [hp] at h
      exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp h)
        (Finset.mem_inter.mp haSkel).1 haS).elim
  | some new => exact ⟨new, rfl⟩

/-- In the same physical tree, a surviving protected descendant keeps the
old bush attached as a separate subtree. Its cluster intersects with the
new protected labels. -/
theorem attachment_survives_protect {tree new : ProtectedTree}
    {kept retained : Finset Nat} (valid : tree.Valid kept) (hsub : retained ⊆ kept)
    (hpr : tree.tree.protect retained = some new)
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (hn : (cluster.leafLabels ∩ retained).Nonempty) :
    ∃ newPath next, new.attachmentAt newPath = some (bush, next) ∧
      next.leafLabels = cluster.leafLabels ∩ retained := by
  induction tree generalizing new path with
  | leaf a => cases path <;> simp [attachmentAt] at found
  | branch left right hl hr =>
      cases path with
      | nil => simp [attachmentAt] at found
      | cons direction tail =>
          cases direction
          · have inside : left.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨l, hL⟩ := protected_child_exists inside hn valid.1
            obtain ⟨p, next, hnext, hlabels⟩ := hl valid.1 hL inside
            cases hR : right.tree.protect retained with
            | none =>
                have heq : new = .attach false right.tree l := by
                  simpa [tree, PlaneTree.protect, hL, hR] using hpr.symm
                subst new
                exact ⟨false :: p, next, hnext, hlabels⟩
            | some r =>
                have heq : new = .branch l r := by
                  simpa [tree, PlaneTree.protect, hL, hR] using hpr.symm
                subst new
                exact ⟨false :: p, next, hnext, hlabels⟩
          · have inside : right.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨r, hR⟩ := protected_child_exists inside hn valid.2
            obtain ⟨p, next, hnext, hlabels⟩ := hr valid.2 hR inside
            cases hL : left.tree.protect retained with
            | none =>
                have heq : new = .attach true left.tree r := by
                  simpa [tree, PlaneTree.protect, hL, hR] using hpr.symm
                subst new
                exact ⟨false :: p, next, hnext, hlabels⟩
            | some l =>
                have heq : new = .branch l r := by
                  simpa [tree, PlaneTree.protect, hL, hR] using hpr.symm
                subst new
                exact ⟨true :: p, next, hnext, hlabels⟩
  | attach before stored main ih =>
      have hstored := PlaneTree.protect_none_of_no_kept
        (fun a ha h => valid.1 a ha (hsub h))
      cases path with
      | nil =>
          obtain ⟨he, hc⟩ := Prod.mk.inj (Option.some.inj found)
          subst bush
          subst cluster
          obtain ⟨a, ha⟩ := hn
          have ha' : a ∈ main.tree.leafLabels ∩ retained := by
            rw [valid_skeleton_leafLabels valid.2] at ha
            exact Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp ha).1).1,
              (Finset.mem_inter.mp ha).2⟩
          have specs := main.tree.protect_spec retained
          cases hM : main.tree.protect retained with
          | none =>
              rw [hM] at specs
              exact (Finset.disjoint_left.mp (PlaneTree.prune_eq_none_iff.mp specs)
                (Finset.mem_inter.mp ha').1 (Finset.mem_inter.mp ha').2).elim
          | some m =>
              rw [hM] at specs
              have heq : new = .attach before stored m := by
                cases before <;> simpa [tree, PlaneTree.protect, hstored, hM] using hpr.symm
              subst new
              refine ⟨[], m.skeleton, rfl, ?_⟩
              rw [valid_skeleton_leafLabels specs.2.2, specs.1, valid_skeleton_leafLabels valid.2]
              ext x
              simp only [Finset.mem_inter]
              exact ⟨fun h => ⟨⟨h.1, hsub h.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
      | cons direction tail =>
          cases direction
          · have inside : main.attachmentAt tail = some (bush, cluster) := found
            obtain ⟨m, hM⟩ := protected_child_exists inside hn valid.2
            obtain ⟨p, next, hnext, hlabels⟩ := ih valid.2 hM inside
            have heq : new = .attach before stored m := by
              cases before <;> simpa [tree, PlaneTree.protect, hstored, hM] using hpr.symm
            subst new
            exact ⟨false :: p, next, hnext, hlabels⟩
          · simp [attachmentAt] at found

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept retained : Finset Nat}

/-- For the concrete bush-graph projection, a nonempty projected cluster is
the actual cluster of the projected vertex. -/
theorem graph_projection_cluster_eq (pair : ProtectedPair T kept)
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept)
    (v : pair.BushVertex) (hn : ((pair.clusterOf v).leafLabels ∩ retained).Nonempty) :
    (reduced.clusterOf ((pair.graph_projection reduced hsub).bush v)).leafLabels =
      (pair.clusterOf v).leafLabels ∩ retained := by
  let morph := pair.graph_projection reduced hsub
  cases v with
  | inl a =>
      have hpr : pair.left.tree.protect retained = some reduced.left := by
        rw [pair.left_spec.1]
        exact reduced.leftProtect
      have hold : pair.left.attachmentAt a.val = some (a.bush, pair.clusterOf (.inl a)) :=
        pair.vertex_attachment (.inl a)
      obtain ⟨path, cluster, hfound, hlabels⟩ :=
        ProtectedTree.attachment_survives_protect pair.left_spec.2 hsub hpr hold hn
      obtain ⟨x, hx⟩ := a.bush.leafLabels_nonempty
      have hxList : x ∈ a.bush.leafOrder := List.mem_toFinset.mp hx
      have hxOld := ProtectedTree.bush_labels_subset_tree a.found x hxList
      rw [pair.left_spec.1] at hxOld
      let label : Unprotected T kept :=
        ⟨x, List.mem_toFinset.mpr hxOld,
          ProtectedTree.bushAt_not_kept pair.left_spec.2 a.found x hxList⟩
      have eqOld : pair.graph.left label = a := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label
          (by simpa only [pair.left_spec.1] using T.leftNodup)
          (pair.graph.left label).found a.found (pair.graph_left_mem label) hxList
      have eqMap : morph.left a = reduced.graph.left (morph.label label) := by
        rw [← eqOld]
        exact morph.mapLeft label
      have hMapMem : x ∈ (morph.left a).bush.leafOrder := by
        rw [eqMap]
        exact reduced.graph_left_mem (morph.label label)
      have eqAddress : (morph.left a).val = path :=
        ProtectedTree.bush_address_eq_of_shared_label
          (by simpa only [reduced.left_spec.1] using T.leftNodup)
          (morph.left a).found (ProtectedTree.bushAt_of_attachmentAt hfound) hMapMem hxList
      have hNew : reduced.left.attachmentAt (morph.left a).val =
          some ((morph.left a).bush, reduced.clusterOf (.inl (morph.left a))) :=
        reduced.vertex_attachment (.inl (morph.left a))
      rw [eqAddress] at hNew
      have eqCluster := (Prod.mk.inj (Option.some.inj (hNew.symm.trans hfound))).2
      change (reduced.clusterOf (.inl (morph.left a))).leafLabels = _
      rw [eqCluster]
      exact hlabels
  | inr a =>
      have hpr : pair.right.tree.protect retained = some reduced.right := by
        rw [pair.right_spec.1]
        exact reduced.rightProtect
      have hold : pair.right.attachmentAt a.val = some (a.bush, pair.clusterOf (.inr a)) :=
        pair.vertex_attachment (.inr a)
      obtain ⟨path, cluster, hfound, hlabels⟩ :=
        ProtectedTree.attachment_survives_protect pair.right_spec.2 hsub hpr hold hn
      obtain ⟨x, hx⟩ := a.bush.leafLabels_nonempty
      have hxList : x ∈ a.bush.leafOrder := List.mem_toFinset.mp hx
      have hxOld := ProtectedTree.bush_labels_subset_tree a.found x hxList
      rw [pair.right_spec.1] at hxOld
      have hxT : x ∈ T.labels := by
        change x ∈ T.left.leafOrder.toFinset
        rw [T.sameLabels]
        exact List.mem_toFinset.mpr hxOld
      let label : Unprotected T kept :=
        ⟨x, hxT, ProtectedTree.bushAt_not_kept pair.right_spec.2 a.found x hxList⟩
      have eqOld : pair.graph.right label = a := by
        apply Subtype.ext
        exact ProtectedTree.bush_address_eq_of_shared_label
          (by simpa only [pair.right_spec.1] using T.rightNodup)
          (pair.graph.right label).found a.found (pair.graph_right_mem label) hxList
      have eqMap : morph.right a = reduced.graph.right (morph.label label) := by
        rw [← eqOld]
        exact morph.mapRight label
      have hMapMem : x ∈ (morph.right a).bush.leafOrder := by
        rw [eqMap]
        exact reduced.graph_right_mem (morph.label label)
      have eqAddress : (morph.right a).val = path :=
        ProtectedTree.bush_address_eq_of_shared_label
          (by simpa only [reduced.right_spec.1] using T.rightNodup)
          (morph.right a).found (ProtectedTree.bushAt_of_attachmentAt hfound) hMapMem hxList
      have hNew : reduced.right.attachmentAt (morph.right a).val =
          some ((morph.right a).bush, reduced.clusterOf (.inr (morph.right a))) :=
        reduced.vertex_attachment (.inr (morph.right a))
      rw [eqAddress] at hNew
      have eqCluster := (Prod.mk.inj (Option.some.inj (hNew.symm.trans hfound))).2
      change (reduced.clusterOf (.inr (morph.right a))).leafLabels = _
      rw [eqCluster]
      exact hlabels

end ProtectedPair
end Tanglegrams
