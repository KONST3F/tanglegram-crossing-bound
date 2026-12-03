import Tanglegrams.AbsoluteGaps
import Tanglegrams.RotationIntervals

/-! Lift local port angles and common-clade boundaries to the actual gap
indices of the assembled protected order. -/

namespace Tanglegrams
namespace ProtectedTree

private theorem assembled_root_nodup (T : Tanglegram) (selected : Finset Nat → List Nat)
    (valid : T.ValidLocalOrders selected) :
    (T.assembledOrder selected T.labels).Nodup :=
  (PlaneTree.mem_frontiers_perm
    (Finset.mem_inter.mp (T.assembledOrder_common selected valid)).1).nodup_iff.mpr T.leftNodup

/-- At an edge of the common-clade tree, the real two bush boundaries are
the start and end of that clade's block in the assembled order. This also
covers the virtual edge to the root. -/
theorem gapBounds_eq_assembled_common_span {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster))
    (branches : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (hBounds : tree.gapBounds branches path = some bounds)
    (T : Tanglegram) (selected : Finset Nat → List Nat) (valid : T.ValidLocalOrders selected)
    (hOrder : tree.protectedOrder branches = T.assembledOrder selected T.labels)
    (hC : cluster.leafLabels ∈ T.commonClades) :
    bounds = (T.assembledOffset selected cluster.leafLabels,
      T.assembledOffset selected cluster.leafLabels +
        (T.assembledOrder selected cluster.leafLabels).length) := by
  have hsub : cluster.leafLabels ⊆ T.labels :=
    PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp hC).1
  obtain ⟨pre, post, hroot⟩ :=
    T.assembledOrder_interval_common selected valid hC T.labels_mem_commonClades hsub
  let word := T.assembledOrder selected cluster.leafLabels
  have hGraft : tree.protectedOrder branches =
      pre ++ ((([] : List Nat) ++ ([0] ++ [])).flatMap (fun _ => word) ++ post) := by
    simpa [word, List.append_assoc] using hOrder.trans hroot
  have hn : (tree.protectedOrder branches).Nodup := hOrder ▸ assembled_root_nodup T selected valid
  have H := gapBounds_eq_absolute_ports found branches hBounds hn pre post [] [0] []
    (fun _ => word) hGraft (by simpa [word] using T.assembledOrder_labels selected valid hC)
  have hoff := T.assembledOffset_eq_prefix_length selected valid hC hroot
  rw [hoff, H]
  simp [PortAngles.absoluteGap, word]

/-- At a private attachment, each allowable local angle yields one of the
two actual global gaps of the bush in the assembled order. -/
theorem absoluteGap_of_private_angle_is_real_boundary {tree : ProtectedTree}
    {path : AttachmentAddress} {bush cluster : PlaneTree}
    (found : tree.attachmentAt path = some (bush, cluster))
    (branches : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (hBounds : tree.gapBounds branches path = some bounds)
    (T : Tanglegram) (selected : Finset Nat → List Nat) (valid : T.ValidLocalOrders selected)
    (hOrder : tree.protectedOrder branches = T.assembledOrder selected T.labels)
    {t : PlaneTree} (hside : t = T.left ∨ t = T.right) (hD : cluster.leafLabels ∈ t.clades)
    (hprivate : cluster.leafLabels ∉ T.commonClades) (cover : T.CommonCover cluster.leafLabels)
    {gap : Nat}
    (hangle : PortAngles.CrossesAt (cluster.leafLabels ∩ T.localPorts cover.clade.val)
      (selected cover.clade.val) gap) :
    let absolute := PortAngles.absoluteGap (T.assembledOffset selected cover.clade.val)
      (selected cover.clade.val)
      (T.wordAtPort cover.clade.val (fun E => T.assembledOrder selected E.val)) gap
    absolute = bounds.1 ∨ absolute = bounds.2 := by
  obtain ⟨coverSize, portCount, _, hExpanded⟩ := Tanglegram.private_clade_at_cover hside hD hprivate cover
  obtain ⟨l, hL, hR, _⟩ := T.exists_localTanglegram cover.clade.property coverSize
  have hlocal : ∃ q, t.prune (T.localPorts cover.clade.val) = some q ∧
      selected cover.clade.val ∈ q.frontiers := by
    rcases hside with rfl | rfl
    · refine ⟨l.left, hL, ?_⟩
      have h := (valid cover.clade.val cover.clade.property coverSize).1
      rwa [PlaneTree.restrictedFrontiers_eq_prune, hL] at h
    · refine ⟨l.right, hR, ?_⟩
      have h := (valid cover.clade.val cover.clade.property coverSize).2
      rwa [PlaneTree.restrictedFrontiers_eq_prune, hR] at h
  obtain ⟨q, hq, hFront⟩ := hlocal
  have hClade := Tanglegram.private_ports_mem_projected_clades hD cover hq portCount
  obtain ⟨pre, mid, post, hPortOrder, hmidLabels⟩ := PlaneTree.clade_is_interval hClade hFront
  have hPorts : selected cover.clade.val = pre ++ (mid ++ post) := by
    simpa [List.append_assoc] using hPortOrder
  have hLocalN : (pre ++ (mid ++ post)).Nodup := hPorts ▸
    PlaneTree.nodup_of_mem_restrictedFrontiers T.leftNodup
      (valid cover.clade.val cover.clade.property coverSize).1
  have hmidLen : 0 < mid.length := by
    apply List.length_pos_iff.mpr
    intro heq
    rw [← hmidLabels, heq, List.toFinset_nil, Finset.card_empty] at portCount
    omega
  rw [hPorts, ← hmidLabels] at hangle
  have hWhich := (PortAngles.crossesAt_iff_boundaries pre mid post hLocalN hmidLen gap).mp hangle
  let blocks := T.wordAtPort cover.clade.val (fun E => T.assembledOrder selected E.val)
  have hblocks : ∀ B ∈ T.localChildren cover.clade.val,
      (blocks (Tanglegram.portRepresentative B)).toFinset = B := by
    intro B hB
    change (T.wordAtPort cover.clade.val (fun E => T.assembledOrder selected E.val)
      (Tanglegram.portRepresentative B)).toFinset = B
    rw [T.wordAtPort_representative (fun E => T.assembledOrder selected E.val) ⟨B, hB⟩]
    exact T.assembledOrder_labels selected valid (Tanglegram.mem_localChildren.mp hB).1
  have hLabels : (mid.flatMap blocks).toFinset = cluster.leafLabels := by
    have hsub : mid.toFinset ⊆ T.localPorts cover.clade.val :=
      hmidLabels.symm ▸ Finset.inter_subset_right
    rw [Tanglegram.labels_of_expanded_port_order mid blocks hsub hblocks, hmidLabels, ← hExpanded]
  obtain ⟨outerLeft, outerRight, hRoot⟩ :=
    T.assembledOrder_interval_common selected valid cover.clade.property T.labels_mem_commonClades
      (T.clade_subset_root cover.clade)
  have hGraft : tree.protectedOrder branches =
      outerLeft ++ ((pre ++ (mid ++ post)).flatMap blocks ++ outerRight) := by
    rw [hOrder, hRoot, T.assembledOrder_eq_flatMap selected coverSize, hPorts]
    simp [blocks, List.append_assoc]
  have hn : (tree.protectedOrder branches).Nodup := hOrder ▸ assembled_root_nodup T selected valid
  have hEq := gapBounds_eq_absolute_ports found branches hBounds hn outerLeft outerRight
    pre mid post blocks hGraft hLabels
  have hOffset := T.assembledOffset_eq_prefix_length selected valid cover.clade.property hRoot
  change PortAngles.absoluteGap (T.assembledOffset selected cover.clade.val)
        (selected cover.clade.val) blocks gap = bounds.1 ∨
    PortAngles.absoluteGap (T.assembledOffset selected cover.clade.val)
        (selected cover.clade.val) blocks gap = bounds.2
  rw [hOffset, hPorts, hEq]
  exact hWhich.imp (congrArg (PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks))
    (congrArg (PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks))

end ProtectedTree
end Tanglegrams
