import Tanglegrams.AttachmentPortProjection
import Tanglegrams.KuratowskiInsertion
import Tanglegrams.ProjectedCorners

namespace Tanglegrams

namespace PlaneTree

theorem prune_then_prune (tree : PlaneTree) {kept retained : Finset Nat} (sub : retained ⊆ kept) :
    (tree.prune kept).bind (fun t => t.prune retained) = tree.prune retained := by
  induction tree with
  | leaf a =>
    by_cases h : a ∈ retained
    · simp [prune, h, sub h]
    · by_cases hk : a ∈ kept <;> simp [prune, h, hk]
  | fork left right hl hr =>
    simp only [prune]
    rw [← hl, ← hr]
    cases left.prune kept <;> cases right.prune kept <;>
      simp only [Option.bind_none, Option.bind_some] <;> try rfl
    all_goals
      rename_i branch
      cases branch.prune retained <;> rfl

theorem prune_pruned_of_subset {tree skeleton : PlaneTree} {kept retained : Finset Nat}
    (pruned : tree.prune kept = some skeleton) (sub : retained ⊆ kept) :
    skeleton.prune retained = tree.prune retained := by
  simpa only [pruned, Option.bind_some] using tree.prune_then_prune sub

end PlaneTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

theorem localPorts_subset_kept (inside : kept ⊆ T.labels) {C : Finset Nat}
    (hC : C ∈ (pair.skeletonPair inside).commonClades) :
    (pair.skeletonPair inside).localPorts C ⊆ kept := by
  have contained : C ⊆ (pair.skeletonPair inside).labels :=
    PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hC).1
  rw [pair.skeletonPair_labels inside] at contained
  exact Tanglegram.localPorts_subset.trans contained

private theorem skeleton_prune_of_nested {tree : PlaneTree} {S R : ProtectedTree} {U V : Finset Nat}
    (hS : tree.protect U = some S) (hR : tree.protect V = some R) (sub : V ⊆ U) :
    S.skeleton.prune V = some R.skeleton := by
  have original := tree.protect_spec U
  have reduced := tree.protect_spec V
  rw [hS] at original
  rw [hR] at reduced
  exact (PlaneTree.prune_pruned_of_subset original.2.1 sub).trans reduced.2.1

theorem port_projection_irreducible (inside : kept ⊆ T.labels) {C : Finset Nat}
    (hC : C ∈ (pair.skeletonPair inside).commonClades) (size : 1 < C.card)
    (reduced : ProtectedPair T ((pair.skeletonPair inside).localPorts C)) : reduced.Irreducible := by
  let S := pair.skeletonPair inside
  let ports := S.localPorts C
  have sub : ports ⊆ kept := pair.localPorts_subset_kept inside hC
  have hl : S.left.prune ports = some reduced.left.skeleton :=
    skeleton_prune_of_nested pair.leftProtect reduced.leftProtect sub
  have hr : S.right.prune ports = some reduced.right.skeleton :=
    skeleton_prune_of_nested pair.rightProtect reduced.rightProtect sub
  intro D left right
  by_cases large : 1 < D.card
  · exact Or.inl (Tanglegram.projected_clade_eq_all_ports hC size hl hr left right large)
  · have nonempty := PlaneTree.nonempty_of_mem_clades left
    exact Or.inr (Finset.card_eq_one.mp (Nat.le_antisymm (Nat.le_of_not_gt large) (Finset.card_pos.mpr nonempty)))

/-- Restrict protection to the representative of each child port. The protected
trees in that projection are irreducible, and a common gap exists for every
projected bush component in the specified local order. -/
theorem projected_port_gaps (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) {C : Finset Nat}
    (hC : C ∈ (pair.skeletonPair inside).commonClades) (size : 1 < C.card)
    (reduced : ProtectedPair T ((pair.skeletonPair inside).localPorts C))
    {order : List Nat}
    (left : order ∈ (pair.skeletonPair inside).left.restrictedFrontiers ((pair.skeletonPair inside).localPorts C))
    (right : order ∈ (pair.skeletonPair inside).right.restrictedFrontiers ((pair.skeletonPair inside).localPorts C)) :
    ∃ bl br : AttachmentAddress → Bool,
      reduced.left.protectedOrder bl = order ∧ reduced.right.protectedOrder br = order ∧
      reduced.graph.AdmitsAssignment (reduced.boundaryAllowed bl br) := by
  let ports := (pair.skeletonPair inside).localPorts C
  have sub := pair.localPorts_subset_kept inside hC
  have contained := sub.trans inside
  have cleanPorts : ∀ a ∈ ports, a ∉ T.dirtyLabels := fun a ha => clean a (sub ha)
  change order ∈ pair.left.skeleton.restrictedFrontiers ports at left
  change order ∈ pair.right.skeleton.restrictedFrontiers ports at right
  rw [PlaneTree.restrictedFrontiers_eq_prune, skeleton_prune_of_nested pair.leftProtect reduced.leftProtect sub] at left
  rw [PlaneTree.restrictedFrontiers_eq_prune, skeleton_prune_of_nested pair.rightProtect reduced.rightProtect sub] at right
  obtain ⟨bl, l⟩ := reduced.left.exists_protectedOrder left
  obtain ⟨br, r⟩ := reduced.right.exists_protectedOrder right
  have irreducible := pair.port_projection_irreducible inside hC size reduced
  have unique := (PlaneTree.mem_frontiers_perm left).nodup_iff.mpr (reduced.skeletonPair contained).leftNodup
  refine ⟨bl, br, l, r, reduced.gap_assignment_of_irreducible contained cleanPorts irreducible bl br
    (l.trans r.symm) (l.symm ▸ unique) ?_ (ProtectedPair.planarOn_kept_with_two_labels quartetCriterion contained cleanPorts)⟩
  intro q ql qr
  rw [l]
  exact reduced.protected_frontier_unique contained irreducible ql qr left right

private theorem child_inter_ports {S : Tanglegram} {C E : Finset Nat} (child : E ∈ S.localChildren C) :
    E ∩ S.localPorts C = {Tanglegram.portRepresentative E} := by
  ext x
  constructor
  · intro hx
    obtain ⟨inE, hx⟩ := Finset.mem_inter.mp hx
    obtain ⟨D, inD, rfl⟩ := Finset.mem_image.mp hx
    by_contra hn
    have neq : E ≠ D := fun eq => hn (by simp [eq])
    exact (Finset.disjoint_left.mp (Tanglegram.localChildren_disjoint child inD neq)) inE
      (Tanglegram.portRepresentative_mem_of_localChild inD)
  · intro hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact Finset.mem_inter.mpr ⟨Tanglegram.portRepresentative_mem_of_localChild child,
      Finset.mem_image_of_mem _ child⟩

private theorem clade_in_bush_side (inside : kept ⊆ T.labels) {C : Finset Nat}
    (hC : C ∈ (pair.skeletonPair inside).commonClades) (b : pair.BushVertex) :
    C ∈ (pair.treeOf b).skeleton.clades := by
  cases b with
  | inl a => exact (Finset.mem_inter.mp hC).1
  | inr a => exact (Finset.mem_inter.mp hC).2

/-- Every component admits a single local corner. It is incident to every
occupied child direction and to the up port when the component extends
outside this clade. It also satisfies the private splits based at the clade. -/
theorem local_component_corner (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) {C : Finset Nat}
    (hC : C ∈ (pair.skeletonPair inside).commonClades) (size : 1 < C.card)
    {order : List Nat}
    (left : order ∈ (pair.skeletonPair inside).left.restrictedFrontiers ((pair.skeletonPair inside).localPorts C))
    (right : order ∈ (pair.skeletonPair inside).right.restrictedFrontiers ((pair.skeletonPair inside).localPorts C))
    (a : pair.BushVertex) : ∃ gap, gap ≤ order.length ∧
      (∀ b, pair.graph.Linked a b → ∀ E ∈ (pair.skeletonPair inside).localChildren C,
        (pair.clusterOf b).leafLabels ⊆ E → PortAngles.Incident order gap (some (Tanglegram.portRepresentative E))) ∧
      (∀ b, pair.graph.Linked a b → (Disjoint (pair.clusterOf b).leafLabels C ∨ C ⊆ (pair.clusterOf b).leafLabels) →
        PortAngles.Incident order gap none) ∧
      (∀ b, pair.graph.Linked a b →
        ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C).Nonempty →
        PortAngles.CrossesAt ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C) order gap) := by
  let S := pair.skeletonPair inside
  let ports := S.localPorts C
  have sub : ports ⊆ kept := pair.localPorts_subset_kept inside hC
  have overlap : (T.labels ∩ ports).Nonempty := by
    rw [Finset.inter_eq_right.mpr (sub.trans inside)]
    exact Tanglegram.localPorts_nonempty hC size
  obtain ⟨reduced⟩ := ProtectedPair.exists_of_nonempty T overlap
  obtain ⟨bl, br, l, r, assigned⟩ := pair.projected_port_gaps inside clean hC size reduced left right
  have nd := PlaneTree.nodup_of_mem_restrictedFrontiers S.leftNodup left
  have actualLabels : order.toFinset = ports := by
    have all : ports ⊆ S.left.leafLabels := Tanglegram.localPorts_subset.trans
      (PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hC).1)
    ext x
    rw [List.mem_toFinset, PlaneTree.mem_of_restricted_frontier left]
    exact ⟨And.right, fun hx => ⟨all hx, hx⟩⟩
  let projection := pair.graph_projection reduced sub
  obtain ⟨gap, each⟩ := pair.projected_component_corner reduced projection bl br (l.trans r.symm)
    (l.symm ▸ nd) assigned a
  have bound := PortAngles.crossesAt_gap_le_length (each a (.refl a))
  rw [l] at bound
  refine ⟨gap, bound, ?_, ?_, ?_⟩
  · intro b linked E child below
    have hE := pair.clade_in_bush_side inside (Tanglegram.mem_localChildren.mp child).1 b
    have labels := pair.graph_projection_cluster_eq_singleton_of_below reduced sub b hE below (child_inter_ports child)
    have h := each b linked
    change (reduced.clusterOf (projection.bush b)).leafLabels = _ at labels
    rw [labels, l] at h
    exact PortAngles.crossesAt_singleton_incident h
  · intro b linked out
    have labels := pair.graph_projection_cluster_eq_full_of_outside reduced sub b
      (pair.clade_in_bush_side inside hC b) Tanglegram.localPorts_subset out
    have h := each b linked
    change (reduced.clusterOf (projection.bush b)).leafLabels = ports at labels
    rw [labels, l, ← actualLabels] at h
    exact PortAngles.crossesAt_full_incident_up h
  · intro b linked intersects
    have labels := pair.graph_projection_cluster_eq reduced sub b intersects
    have h := each b linked
    change (reduced.clusterOf (projection.bush b)).leafLabels = _ at labels
    rwa [labels, l] at h

end ProtectedPair
end Tanglegrams
