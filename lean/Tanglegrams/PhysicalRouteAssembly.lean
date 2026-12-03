import Tanglegrams.AssembledBushBounds
import Tanglegrams.SplitPathGaps
import Tanglegrams.Assembly

namespace Tanglegrams

namespace Tanglegram

variable (S : Tanglegram)

/-- Read an assigned corner or edge side as an absolute index in the assembled
leaf order. Edge midpoints use the two boundaries of the lower clade. -/
noncomputable def absoluteGapAtPosition (selected : Finset Nat → List Nat)
    (corner : Finset Nat → Nat) (side : Finset Nat → Bool) : S.SplitPosition → Nat
  | .inl none => 0
  | .inl (some C) => PortAngles.absoluteGap (S.assembledOffset selected C.val) (selected C.val)
      (S.wordAtPort C.val (fun D => S.assembledOrder selected D.val)) (corner C.val)
  | .inr edge => match edge.val with
      | none => 0
      | some C => PortAngles.sideIndex (side C.val) (S.assembledOffset selected C.val)
          (S.assembledOrder selected C.val).length

/-- Reflect only the specified local frontiers. -/
noncomputable def orientedLocalOrders (reference : Finset Nat → List Nat)
    (orientation : S.CommonClade → Bool) (C : Finset Nat) : List Nat :=
  if h : C ∈ S.commonClades then
    if orientation ⟨C, h⟩ then (reference C).reverse else reference C
  else reference C

theorem orientedLocalOrders_valid (reference : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders reference) (orientation : S.CommonClade → Bool) :
    S.ValidLocalOrders (S.orientedLocalOrders reference orientation) := by
  intro C inC size
  obtain ⟨hl, hr⟩ := valid C inC size
  simp only [orientedLocalOrders, dite_eq_left inC]
  cases h : orientation ⟨C, inC⟩
  · simpa [h] using And.intro hl hr
  · simpa [h] using And.intro (PlaneTree.reverse_mem_restrictedFrontiers hl) (PlaneTree.reverse_mem_restrictedFrontiers hr)

def CladePlacement.PermitsCorner {S : Tanglegram} {D : Finset Nat}
    (selected : Finset Nat → List Nat) (corner : Finset Nat → Nat) : S.CladePlacement D → Prop
  | .privateSplit cover _ _ _ _ => PortAngles.CrossesAt
      (D ∩ S.localPorts cover.clade.val) (selected cover.clade.val) (corner cover.clade.val)
  | _ => True

end Tanglegram

namespace ProtectedTree

theorem allowed_at_assembled_position {tree : ProtectedTree} (bits : AttachmentAddress → Bool)
    (address : tree.BushAddress) {cluster : PlaneTree}
    (atCluster : tree.attachmentAt address.val = some (address.bush, cluster))
    (S : Tanglegram) (selected : Finset Nat → List Nat) (valid : S.ValidLocalOrders selected)
    (assembled : tree.protectedOrder bits = S.assembledOrder selected S.labels)
    (treeSide : tree.skeleton = S.left ∨ tree.skeleton = S.right)
    (placement : S.CladePlacement cluster.leafLabels)
    (corner : Finset Nat → Nat) (side : Finset Nat → Bool)
    (permits : placement.PermitsCorner selected corner) :
    tree.IsBoundary bits address (S.absoluteGapAtPosition selected corner side placement.position) := by
  obtain ⟨bounds, found, _⟩ := ProtectedTree.gapBounds_exists address.found bits
  refine ⟨bounds, found, ?_⟩
  have common {C : S.CommonClade} (eq : cluster.leafLabels = C.val) :
      S.absoluteGapAtPosition selected corner side (.inr ⟨some C, by simp [ParentTree.withOuterRoot]⟩) = bounds.1 ∨
        S.absoluteGapAtPosition selected corner side (.inr ⟨some C, by simp [ParentTree.withOuterRoot]⟩) = bounds.2 := by
    have hc : cluster.leafLabels ∈ S.commonClades := eq.symm ▸ C.property
    rw [gapBounds_eq_assembled_common_span atCluster bits found S selected valid assembled hc, eq]
    cases h : side C.val <;> simp [Tanglegram.absoluteGapAtPosition, PortAngles.sideIndex, h]
  cases placement with
  | virtualRoot eq => exact common (C := S.cladeRoot) eq
  | commonEdge C eq proper => exact common (C := C) eq
  | privateSplit cover large size proper expanded =>
    exact absoluteGap_of_private_angle_is_real_boundary atCluster bits found S selected valid assembled
      treeSide (cluster_mem_skeleton_clades atCluster) (by
        intro hc
        have hmin := cover.least cluster.leafLabels hc Finset.Subset.rfl
        exact proper.ne (Finset.inter_eq_right.mpr (Tanglegram.localPorts_subset.trans hmin)))
      cover permits

end ProtectedTree

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-! The geometric inputs below consist only of the paths, selected corners
and edge sides, with their local admissibility and equal absolute indices. -/
def AssembledRoutes (inside : kept ⊆ T.labels) (selected : Finset Nat → List Nat) : Prop :=
    ∀ a : pair.BushVertex, ∃ u v,
      ∃ p : (pair.skeletonPair inside).subdividedSplitGraph.Walk u v,
      ∃ corner : Finset Nat → Nat, ∃ side : Finset Nat → Bool,
      (∀ i < p.length, (pair.skeletonPair inside).absoluteGapAtPosition selected corner side (p.getVert i) =
        (pair.skeletonPair inside).absoluteGapAtPosition selected corner side (p.getVert (i + 1))) ∧
      ∀ b, pair.graph.Linked a b → pair.bushPosition inside b ∈ p.support ∧
        (pair.bushPlacement inside b).PermitsCorner selected corner

theorem assignment_from_assembled_routes (inside : kept ⊆ T.labels) (selected : Finset Nat → List Nat)
    (valid : (pair.skeletonPair inside).ValidLocalOrders selected)
    (routes : pair.AssembledRoutes inside selected) :
    ∃ bl br : AttachmentAddress → Bool,
      pair.left.protectedOrder bl = pair.right.protectedOrder br ∧
        pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) := by
  let S := pair.skeletonPair inside
  obtain ⟨leftOrder, rightOrder⟩ := Finset.mem_inter.mp (S.assembledOrder_common selected valid)
  obtain ⟨bl, l⟩ := pair.left.exists_protectedOrder leftOrder
  obtain ⟨br, r⟩ := pair.right.exists_protectedOrder rightOrder
  refine ⟨bl, br, l.trans r.symm, ?_⟩
  apply pair.assignment_of_coherent_split_paths inside bl br
  intro a
  obtain ⟨u, v, p, corner, side, equal, contains⟩ := routes a
  refine ⟨u, v, p, S.absoluteGapAtPosition selected corner side, equal, fun b linked => ?_⟩
  obtain ⟨onPath, allowed⟩ := contains b linked
  refine ⟨onPath, ?_⟩
  cases b with
  | inl address =>
    exact ProtectedTree.allowed_at_assembled_position bl address (pair.vertex_attachment (.inl address))
      S selected valid l (Or.inl rfl) (pair.bushPlacement inside (.inl address)) corner side allowed
  | inr address =>
    exact ProtectedTree.allowed_at_assembled_position br address (pair.vertex_attachment (.inr address))
      S selected valid r (Or.inr rfl) (pair.bushPlacement inside (.inr address)) corner side allowed

theorem agreement_from_assembled_routes (inside : kept ⊆ T.labels) (selected : Finset Nat → List Nat)
    (valid : (pair.skeletonPair inside).ValidLocalOrders selected)
    (routes : pair.AssembledRoutes inside selected) :
    ∃ layout ∈ T.layouts, Tanglegram.AgreementOn layout kept T.labels := by
  obtain ⟨bl, br, common, assigned⟩ := pair.assignment_from_assembled_routes inside selected valid routes
  exact pair.agreementOn_from_common_order_and_gaps inside bl br common assigned

end ProtectedPair

namespace SplitGeometry

/-- The geometric certificate can be constructed from requests on the actual
common-split tree and the corresponding paths with local corner choices. -/
noncomputable def of_assembled_routes (T : Tanglegram)
    (pair : ProtectedPair T (T.labels \ T.dirtyLabels))
    (reference : Finset Nat → List Nat)
    (valid : (pair.skeletonPair Finset.sdiff_subset).ValidLocalOrders reference)
    (request : (pair.skeletonPair Finset.sdiff_subset).CommonClade → pair.BushVertex → SplitAssembly.AnglePair → Prop)
    (project : ∀ v j k p q, v ≠ (pair.skeletonPair Finset.sdiff_subset).cladeRoot →
      request v j p → request v k q → p.agreeAtExactlyOneEnd q →
      Nonempty (SplitAssembly.ConflictProjection pair.graph j k))
    (routes : ∀ orientation : (pair.skeletonPair Finset.sdiff_subset).CommonClade → Bool,
      (∀ v j p, v ≠ (pair.skeletonPair Finset.sdiff_subset).cladeRoot → request v j p →
        (orientation ((pair.skeletonPair Finset.sdiff_subset).commonSplitTree.parent v) ^^ orientation v) = p.parity) →
      pair.AssembledRoutes Finset.sdiff_subset
        ((pair.skeletonPair Finset.sdiff_subset).orientedLocalOrders reference orientation)) :
    SplitGeometry T := by
  let protectedPart := pair.skeletonPair Finset.sdiff_subset
  refine ⟨pair, protectedPart.CommonClade, protectedPart.commonSplitTree, request, project, ?_⟩
  intro orientation satisfies
  obtain ⟨bl, br, common, assignment⟩ := pair.assignment_from_assembled_routes Finset.sdiff_subset _
    (protectedPart.orientedLocalOrders_valid reference valid orientation) (routes orientation satisfies)
  exact ⟨bl, br, common, (pair.graph.admitsAssignment_iff _).mp assignment⟩

end SplitGeometry
end Tanglegrams
