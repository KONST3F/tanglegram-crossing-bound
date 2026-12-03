import Tanglegrams.AttachmentPlacement

namespace Tanglegrams

namespace ProtectedTree

/-- A gap has the two adjacent contour leaves on different sides of an
attachment split exactly when the bush can occupy that gap. The virtual
root leaf is represented by the absent predecessor or successor. -/
theorem crossesAt_iff_isBoundary {tree : ProtectedTree} (bits : AttachmentAddress → Bool)
    (address : tree.BushAddress) {cluster : PlaneTree}
    (atCluster : tree.attachmentAt address.val = some (address.bush, cluster))
    (nd : (tree.protectedOrder bits).Nodup) (gap : Nat) :
    PortAngles.CrossesAt cluster.leafLabels (tree.protectedOrder bits) gap ↔
      tree.IsBoundary bits address gap := by
  obtain ⟨bounds, found, _⟩ := gapBounds_exists address.found bits
  rw [crossesAt_iff_gapBounds atCluster bits found nd gap]
  simp [IsBoundary, found]

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-- If adjacent contour leaves separate every attachment in a component,
their gap is a common allowed gap for those actual bushes. -/
theorem assignment_of_contour_separations (bl br : AttachmentAddress → Bool)
    (common : pair.left.protectedOrder bl = pair.right.protectedOrder br)
    (nd : (pair.left.protectedOrder bl).Nodup)
    (separates : ∀ a : pair.BushVertex, ∃ gap : Nat, ∀ b, pair.graph.Linked a b →
      PortAngles.CrossesAt (pair.clusterOf b).leafLabels (pair.left.protectedOrder bl) gap) :
    pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) := by
  apply (pair.graph.admitsAssignment_iff _).mpr
  intro a
  obtain ⟨gap, each⟩ := separates a
  refine ⟨gap, fun b linked => ?_⟩
  have h := each b linked
  cases b with
  | inl address =>
    exact (ProtectedTree.crossesAt_iff_isBoundary bl address (pair.vertex_attachment (.inl address)) nd gap).mp h
  | inr address =>
    rw [common] at h nd
    exact (ProtectedTree.crossesAt_iff_isBoundary br address (pair.vertex_attachment (.inr address)) nd gap).mp h

end ProtectedPair
end Tanglegrams
