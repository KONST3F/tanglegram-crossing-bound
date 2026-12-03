import Tanglegrams.AttachmentRetention

/-! Project an attachment on a neighboring branch to its port, even when
the chosen representative is outside the original attachment cluster. -/

namespace Tanglegrams
namespace ProtectedPair

variable {T : Tanglegram} {kept retained : Finset Nat}

private theorem actual_tree_prune_skeleton (pair : ProtectedPair T kept) (v : pair.BushVertex) :
    (pair.treeOf v).tree.prune kept = some ((pair.treeOf v).skeleton) := by
  cases v with
  | inl a =>
      have h := T.left.protect_spec kept
      rw [pair.leftProtect] at h
      simpa only [treeOf, pair.left_spec.1] using h.2.1
  | inr a =>
      have h := T.right.protect_spec kept
      rw [pair.rightProtect] at h
      simpa only [treeOf, pair.right_spec.1] using h.2.1

private theorem vertex_tree_valid (pair : ProtectedPair T kept) (v : pair.BushVertex) :
    (pair.treeOf v).Valid kept := by
  cases v with
  | inl a => exact pair.left_spec.2
  | inr a => exact pair.right_spec.2

private theorem vertex_tree_nodup (pair : ProtectedPair T kept) (v : pair.BushVertex) :
    (pair.treeOf v).tree.leafOrder.Nodup := by
  cases v with
  | inl a => simpa only [treeOf, pair.left_spec.1] using T.leftNodup
  | inr a => simpa only [treeOf, pair.right_spec.1] using T.rightNodup

theorem graph_projection_tree_eq (pair : ProtectedPair T kept)
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept)
    (v : pair.BushVertex) :
    (pair.treeOf v).tree =
      (reduced.treeOf ((pair.graph_projection reduced hsub).bush v)).tree := by
  cases v with
  | inl a => exact pair.left_spec.1.trans reduced.left_spec.1.symm
  | inr a => exact pair.right_spec.1.trans reduced.right_spec.1.symm

theorem graph_projection_bushOf_subset (pair : ProtectedPair T kept)
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept)
    (v : pair.BushVertex) :
    (pair.bushOf v).leafLabels ⊆
      (reduced.bushOf ((pair.graph_projection reduced hsub).bush v)).leafLabels := by
  intro x hx
  cases v with
  | inl a =>
      have hp : pair.left.tree.protect retained = some reduced.left := by
        rw [pair.left_spec.1]
        exact reduced.leftProtect
      let existsAddress :=
        ProtectedTree.exists_projected_bush_address pair.left_spec.2 hsub hp a
      change x ∈ (Classical.choose existsAddress).bush.leafOrder.toFinset
      exact List.mem_toFinset.mpr (Classical.choose_spec existsAddress x (List.mem_toFinset.mp hx))
  | inr a =>
      have hp : pair.right.tree.protect retained = some reduced.right := by
        rw [pair.right_spec.1]
        exact reduced.rightProtect
      let existsAddress :=
        ProtectedTree.exists_projected_bush_address pair.right_spec.2 hsub hp a
      change x ∈ (Classical.choose existsAddress).bush.leafOrder.toFinset
      exact List.mem_toFinset.mpr (Classical.choose_spec existsAddress x (List.mem_toFinset.mp hx))

private theorem restrict_inter {H E kept retained : Finset Nat}
    (hH : H ∩ kept = E) (hsub : retained ⊆ kept) : H ∩ retained = E ∩ retained := by
  rw [← hH, Finset.inter_assoc, Finset.inter_eq_right.mpr hsub]

/-- If an attachment lies on the port branch of a clade E, retaining one
representative of E projects the attachment to that singleton track.
The representative need not be in the original attachment cluster. -/
theorem graph_projection_cluster_eq_singleton_of_below (pair : ProtectedPair T kept)
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept)
    (v : pair.BushVertex) {E : Finset Nat} {representative : Nat}
    (hE : E ∈ (pair.treeOf v).skeleton.clades)
    (hbelow : (pair.clusterOf v).leafLabels ⊆ E)
    (hPort : E ∩ retained = {representative}) :
    (reduced.clusterOf ((pair.graph_projection reduced hsub).bush v)).leafLabels =
      {representative} := by
  by_cases heq : (pair.clusterOf v).leafLabels = E
  · have hn : ((pair.clusterOf v).leafLabels ∩ retained).Nonempty := by
      rw [heq, hPort]
      exact Finset.singleton_nonempty _
    rw [pair.graph_projection_cluster_eq reduced hsub v hn, heq, hPort]
  obtain ⟨parent, hParent, hBush, hD⟩ :=
    ProtectedTree.clade_covering_attachment (pair.vertex_tree_valid v) (pair.vertex_attachment v)
  obtain ⟨H, hH, hELabels⟩ := PlaneTree.clade_lifts_of_prune
    (pair.actual_tree_prune_skeleton v) hE
  have hParentH : parent ⊆ H := by
    rcases PlaneTree.clades_laminar (pair.vertex_tree_nodup v) hParent hH with h | h | hd
    · exact h
    · apply (heq (Finset.Subset.antisymm hbelow ?_)).elim
      rw [hELabels, ← hD]
      exact Finset.inter_subset_inter h (fun _ hx => hx)
    · obtain ⟨a, ha⟩ := (pair.clusterOf v).leafLabels_nonempty
      have haParent : a ∈ parent ∩ kept := by rwa [hD]
      have haH : a ∈ H ∩ kept := by rw [← hELabels]; exact hbelow ha
      exact (Finset.disjoint_left.mp hd (Finset.mem_inter.mp haParent).1
        (Finset.mem_inter.mp haH).1).elim
  let new := (pair.graph_projection reduced hsub).bush v
  have htree := pair.graph_projection_tree_eq reduced hsub v
  have hxLabels : H ∩ retained = {representative} := (restrict_inter hELabels.symm hsub).trans hPort
  obtain ⟨x, hx⟩ := (pair.bushOf v).leafLabels_nonempty
  exact ProtectedTree.attachment_singleton_of_clade (reduced.vertex_tree_valid new)
    (reduced.vertex_tree_nodup new) (reduced.vertex_attachment new)
    (htree ▸ hH) (pair.graph_projection_bushOf_subset reduced hsub v hx)
    (hParentH (hBush hx)) hxLabels

/-- A bush in the direction outside a projected clade lies on the full/up
track after only labels of that clade remain protected. -/
theorem graph_projection_cluster_eq_full_of_outside (pair : ProtectedPair T kept)
    (reduced : ProtectedPair T retained) (hsub : retained ⊆ kept)
    (v : pair.BushVertex) {E : Finset Nat}
    (hE : E ∈ (pair.treeOf v).skeleton.clades) (hretained : retained ⊆ E)
    (houtside : Disjoint (pair.clusterOf v).leafLabels E ∨ E ⊆ (pair.clusterOf v).leafLabels) :
    (reduced.clusterOf ((pair.graph_projection reduced hsub).bush v)).leafLabels = retained := by
  let new := (pair.graph_projection reduced hsub).bush v
  rcases houtside with hdisjoint | hcontained
  · obtain ⟨parent, hParent, hBush, hD⟩ :=
      ProtectedTree.clade_covering_attachment (pair.vertex_tree_valid v) (pair.vertex_attachment v)
    obtain ⟨H, hH, hELabels⟩ := PlaneTree.clade_lifts_of_prune
      (pair.actual_tree_prune_skeleton v) hE
    have hDisjoint : Disjoint parent H := by
      rcases PlaneTree.clades_laminar (pair.vertex_tree_nodup v) hParent hH with h | h | hd
      · obtain ⟨a, ha⟩ := (pair.clusterOf v).leafLabels_nonempty
        have hDE : (pair.clusterOf v).leafLabels ⊆ E := by
          rw [← hD, hELabels]
          exact Finset.inter_subset_inter h (fun _ hx => hx)
        exact (Finset.disjoint_left.mp hdisjoint ha (hDE ha)).elim
      · obtain ⟨a, ha⟩ := PlaneTree.nonempty_of_mem_clades hE
        have hED : E ⊆ (pair.clusterOf v).leafLabels := by
          rw [hELabels, ← hD]
          exact Finset.inter_subset_inter h (fun _ hx => hx)
        exact (Finset.disjoint_left.mp hdisjoint (hED ha) ha).elim
      · exact hd
    have htree := pair.graph_projection_tree_eq reduced hsub v
    have hrH : retained ⊆ H := by
      intro a ha
      have h := hretained ha
      rw [hELabels] at h
      exact (Finset.mem_inter.mp h).1
    obtain ⟨x, hx⟩ := (pair.bushOf v).leafLabels_nonempty
    exact ProtectedTree.attachment_full_of_outside_clade (reduced.vertex_tree_valid new)
      (reduced.vertex_tree_nodup new) (reduced.vertex_attachment new)
      (htree ▸ hH) (pair.graph_projection_bushOf_subset reduced hsub v hx)
      (fun h => Finset.disjoint_left.mp hDisjoint (hBush hx) h) hrH
  · have hRD := hretained.trans hcontained
    have hEq : (pair.clusterOf v).leafLabels ∩ retained = retained :=
      Finset.inter_eq_right.mpr hRD
    have hn : ((pair.clusterOf v).leafLabels ∩ retained).Nonempty := by
      rw [hEq]
      obtain ⟨a, _, hk⟩ := ProtectedTree.exists_kept_leaf (reduced.vertex_tree_valid new)
      exact ⟨a, hk⟩
    rw [pair.graph_projection_cluster_eq reduced hsub v hn, hEq]

end ProtectedPair
end Tanglegrams
