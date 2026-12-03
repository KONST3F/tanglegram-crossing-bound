import Tanglegrams.ComponentPaths
import Tanglegrams.PhysicalGapSides

namespace Tanglegrams

namespace Tanglegram

variable (S : Tanglegram)

theorem lowerMidpoint_injective : Function.Injective S.lowerMidpoint := by
  intro A B eq
  exact Option.some.inj (congrArg Subtype.val (Sum.inr.inj eq))

theorem PortAt.unique_tag (C : S.CommonClade) {w : S.SplitPosition} {p q : Option Nat}
    (first : S.PortAt C w p) (second : S.PortAt C w q) : p = q := by
  cases p with
  | none =>
    cases q with
    | none => rfl
    | some z =>
      obtain ⟨D, child, _, same⟩ := second
      have eq := S.lowerMidpoint_injective (first.symm.trans same)
      subst D
      exact ((mem_localChildren.mp child).2.1.ne rfl).elim
  | some z =>
    cases q with
    | none =>
      obtain ⟨D, child, _, same⟩ := first
      have eq := S.lowerMidpoint_injective (same.symm.trans second)
      subst D
      exact ((mem_localChildren.mp child).2.1.ne rfl).elim
    | some u =>
      obtain ⟨A, _, aTag, aPos⟩ := first
      obtain ⟨B, _, bTag, bPos⟩ := second
      have eq := S.lowerMidpoint_injective (aPos.symm.trans bPos)
      subst B
      exact congrArg some (aTag.symm.trans bTag)

theorem portAt_of_adjacent (C : S.CommonClade) {w : S.SplitPosition}
    (edge : S.subdividedSplitGraph.Adj (.inl (some C)) w) : ∃ tag, S.PortAt C w tag := by
  rcases S.real_neighbour C w edge with up | ⟨D, child, down⟩
  · exact ⟨none, up⟩
  · exact ⟨some (portRepresentative D.val), D, child, rfl, down⟩

theorem selected_local_labels {selected : Finset Nat → List Nat} (valid : S.ValidLocalOrders selected)
    (C : S.CommonClade) (large : 1 < C.val.card) : (selected C.val).toFinset = S.localPorts C.val := by
  have inside : S.localPorts C.val ⊆ S.left.leafLabels :=
    Tanglegram.localPorts_subset.trans (PlaneTree.subset_leafOrder_of_mem_clades (Finset.mem_inter.mp C.property).1)
  ext x
  rw [List.mem_toFinset, PlaneTree.mem_of_restricted_frontier (valid C.val C.property large).1]
  exact ⟨And.right, fun h => ⟨inside h, h⟩⟩

theorem selected_local_length {selected : Finset Nat → List Nat} (valid : S.ValidLocalOrders selected)
    (C : S.CommonClade) (large : 1 < C.val.card) : 1 < (selected C.val).length := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one large)
  obtain ⟨A, childA, _⟩ := localChildren_cover C.property large hx
  obtain ⟨y, hy, notA⟩ := Finset.not_subset.mp (not_le_of_gt (mem_localChildren.mp childA).2.1)
  obtain ⟨B, childB, yInB⟩ := localChildren_cover C.property large hy
  have separate : A ≠ B := fun eq => notA (eq.symm ▸ yInB)
  have symbols : portRepresentative A ≠ portRepresentative B :=
    fun eq => separate (localPort_representatives_injective childA childB eq)
  have two : 1 < (S.localPorts C.val).card := Finset.one_lt_card.mpr
    ⟨_, Finset.mem_image_of_mem _ childA, _, Finset.mem_image_of_mem _ childB, symbols⟩
  rw [← S.selected_local_labels valid C large] at two
  exact lt_of_lt_of_le two (List.toFinset_card_le _)

end Tanglegram

namespace PortAngles

theorem previousPort_ne_nextPort {order : List Nat} (nd : order.Nodup) (nonempty : 0 < order.length)
    {gap : Nat} (bound : gap ≤ order.length) : previousPort order gap ≠ nextPort order gap := by
  intro same
  by_cases zero : gap = 0
  · subst gap
    have empty : order[0]? = none := by simpa [previousPort, nextPort] using same.symm
    exact (by omega : ¬ order.length ≤ 0) (List.getElem?_eq_none_iff.mp empty)
  have index : gap - 1 < order.length := by omega
  have eq : order[gap - 1]? = order[gap]? := by
    simpa [previousPort, nextPort, zero] using same
  have indices := nd.eq_of_getElem?_eq index eq
  omega

end PortAngles

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-- A reference corner accounts for every occupied direction and every private
split of its component at once. -/
structure IsReferenceCorner (inside : kept ⊆ T.labels) (reference : Finset Nat → List Nat)
    (a : pair.BushVertex) (C : (pair.skeletonPair inside).CommonClade) (gap : Nat) : Prop where
  bound : gap ≤ (reference C.val).length
  ports : ∀ {w tag}, w ∈ UnbranchedPaths.pathSpan (pair.skeletonPair inside).subdividedSplitGraph
      (pair.componentPositions inside a) → (pair.skeletonPair inside).PortAt C w tag →
      PortAngles.Incident (reference C.val) gap tag
  splits : ∀ b, pair.graph.Linked a b →
    ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C.val).Nonempty →
    PortAngles.CrossesAt ((pair.clusterOf b).leafLabels ∩ (pair.skeletonPair inside).localPorts C.val)
      (reference C.val) gap

theorem IsReferenceCorner.reflect {inside : kept ⊆ T.labels}
    {reference reflected : Finset Nat → List Nat} {a : pair.BushVertex}
    {C : (pair.skeletonPair inside).CommonClade} {gap : Nat}
    (corner : pair.IsReferenceCorner inside reference a C gap)
    (flipped : reflected C.val = (reference C.val).reverse) :
    pair.IsReferenceCorner inside reflected a C ((reference C.val).length - gap) := by
  constructor
  · rw [flipped, List.length_reverse]
    exact Nat.sub_le _ _
  · intro w tag member port
    rw [flipped]
    exact (PortAngles.incident_reverse_iff corner.bound tag).mpr (corner.ports member port)
  · intro b linked meets
    rw [flipped]
    exact (PortAngles.crossesAt_reverse_iff corner.bound _).mpr (corner.splits b linked meets)

theorem exists_reference_corner (inside : kept ⊆ T.labels) (clean : ∀ x ∈ kept, x ∉ T.dirtyLabels)
    (reference : Finset Nat → List Nat) (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    (a : pair.BushVertex) (C : (pair.skeletonPair inside).CommonClade) (large : 1 < C.val.card) :
    ∃ gap, pair.IsReferenceCorner inside reference a C gap := by
  let S := pair.skeletonPair inside
  obtain ⟨gap, bound, neighbors, splits⟩ := pair.component_neighbours_in_corner inside clean reference valid a C large
  refine ⟨gap, ⟨bound, ?_, splits⟩⟩
  intro w tag here port
  obtain ⟨otherTag, otherPort, incident⟩ := neighbors w here (Tanglegram.PortAt.adjacent S C port)
  exact (Tanglegram.PortAt.unique_tag S C otherPort port) ▸ incident

private theorem reference_corner_eq_of_mark_and_port (inside : kept ⊆ T.labels)
    {reference : Finset Nat → List Nat} (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    {a : pair.BushVertex} {C : (pair.skeletonPair inside).CommonClade}
    {g h : Nat} (first : pair.IsReferenceCorner inside reference a C g)
    (second : pair.IsReferenceCorner inside reference a C h)
    (mark : Sum.inl (some C) ∈ pair.componentPositions inside a) {tag : Option Nat}
    (incidentG : PortAngles.Incident (reference C.val) g tag)
    (incidentH : PortAngles.Incident (reference C.val) h tag) : g = h := by
  let S := pair.skeletonPair inside
  obtain ⟨b, linked, location⟩ := mark
  change (pair.bushPlacement inside b).position = _ at location
  generalize pair.bushPlacement inside b = placement at location
  cases placement with
  | virtualRoot equal => simp [Tanglegram.CladePlacement.position] at location
  | commonEdge D equal proper => simp [Tanglegram.CladePlacement.position] at location
  | privateSplit cover large count proper expanded =>
    have same := Option.some.inj (Sum.inl.inj location)
    subst C
    let t := (pair.treeOf b).skeleton
    have side : t = S.left ∨ t = S.right := by cases b <;> simp [t, S, treeOf, skeletonPair]
    have clade := ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment b)
    have notCommon : (pair.clusterOf b).leafLabels ∉ S.commonClades := by
      intro common
      have subset := cover.least _ common Finset.Subset.rfl
      exact proper.ne (Finset.inter_eq_right.mpr (Tanglegram.localPorts_subset.trans subset))
    have ports := Tanglegram.localPorts_nonempty cover.clade.property large
    have contained : S.localPorts cover.clade.val ⊆ t.leafLabels := by
      rcases side with eq | eq
      · rw [eq]
        exact Tanglegram.localPorts_subset.trans (PlaneTree.subset_leafOrder_of_mem_clades
          (Finset.mem_inter.mp cover.clade.property).1)
      · rw [eq]
        exact Tanglegram.localPorts_subset.trans (PlaneTree.subset_leafOrder_of_mem_clades
          (Finset.mem_inter.mp cover.clade.property).2)
    obtain ⟨q, pr⟩ := PlaneTree.exists_prune_of_nonempty_subset contained ports
    have order : reference cover.clade.val ∈ t.restrictedFrontiers (S.localPorts cover.clade.val) := by
      rcases side with eq | eq
      · rw [eq]
        exact (valid _ cover.clade.property large).1
      · rw [eq]
        exact (valid _ cover.clade.property large).2
    rw [PlaneTree.restrictedFrontiers_eq_prune, pr] at order
    have hit := Finset.card_pos.mp (lt_trans Nat.zero_lt_one count)
    exact Tanglegram.private_local_angle_unique side clade notCommon cover pr order
      (first.splits b linked hit) (second.splits b linked hit) incidentG incidentH

/-- The exact marked path and chosen local corners in a specified reference order. -/
structure ComponentAngles (inside : kept ⊆ T.labels) (reference : Finset Nat → List Nat)
    (a : pair.BushVertex) where
  path : pair.ComponentPath inside a
  corner : (pair.skeletonPair inside).CommonClade → Nat
  verified : ∀ C, Sum.inl (some C) ∈ path.walk.support → pair.IsReferenceCorner inside reference a C (corner C)

theorem exists_component_angles (inside : kept ⊆ T.labels) (clean : ∀ x ∈ kept, x ∉ T.dirtyLabels)
    (reference : Finset Nat → List Nat) (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    (a : pair.BushVertex) : Nonempty (pair.ComponentAngles inside reference a) := by
  classical
  obtain ⟨path⟩ := pair.clean_component_exact_split_path inside clean a
  let witness (C : (pair.skeletonPair inside).CommonClade)
      (here : Sum.inl (some C) ∈ path.walk.support) :=
    pair.exists_reference_corner inside clean reference valid a C (path.real_vertices_large C here)
  let localGap (C : (pair.skeletonPair inside).CommonClade) :=
    if h : Sum.inl (some C) ∈ path.walk.support then Classical.choose (witness C h) else 0
  refine ⟨⟨path, localGap, fun C here => ?_⟩⟩
  simpa only [localGap, dite_eq_left here] using Classical.choose_spec (witness C here)

namespace ComponentAngles

variable {pair} {inside : kept ⊆ T.labels} {reference : Finset Nat → List Nat} {a : pair.BushVertex}
  (angles : pair.ComponentAngles inside reference a)

theorem forced_corner (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    {C : (pair.skeletonPair inside).CommonClade} (here : Sum.inl (some C) ∈ angles.path.walk.support)
    {w : (pair.skeletonPair inside).SplitPosition} (other : w ∈ angles.path.walk.support)
    (edge : (pair.skeletonPair inside).subdividedSplitGraph.Adj (.inl (some C)) w)
    {g : Nat} (candidate : pair.IsReferenceCorner inside reference a C g) : angles.corner C = g := by
  let S := pair.skeletonPair inside
  have current := angles.verified C here
  by_cases marked : Sum.inl (some C) ∈ pair.componentPositions inside a
  · obtain ⟨tag, port⟩ := S.portAt_of_adjacent C edge
    have inSpan := (angles.path.support_iff w).mp other
    exact pair.reference_corner_eq_of_mark_and_port inside valid current candidate marked
      (current.ports inSpan port) (candidate.ports inSpan port)
  · obtain ⟨v₁, v₂, atFirst, atSecond, edge₁, edge₂, different⟩ := angles.path.unmarked_two_neighbours here marked
    obtain ⟨p₁, port₁⟩ := S.portAt_of_adjacent C edge₁
    obtain ⟨p₂, port₂⟩ := S.portAt_of_adjacent C edge₂
    have tags : p₁ ≠ p₂ := fun h => different (Tanglegram.PortAt.unique_vertex S C port₁ (h.symm ▸ port₂))
    have s₁ := (angles.path.support_iff v₁).mp atFirst
    have s₂ := (angles.path.support_iff v₂).mp atSecond
    have large := angles.path.real_vertices_large C here
    have nd := PlaneTree.nodup_of_mem_restrictedFrontiers S.leftNodup (valid _ C.property large).1
    exact PortAngles.gap_eq_of_two_incident_ports nd (S.selected_local_length valid C large)
      current.bound candidate.bound tags (current.ports s₁ port₁) (current.ports s₂ port₂)
      (candidate.ports s₁ port₁) (candidate.ports s₂ port₂)

theorem marked_if_missing_corner_port
    {C : (pair.skeletonPair inside).CommonClade} (here : Sum.inl (some C) ∈ angles.path.walk.support)
    {u v : (pair.skeletonPair inside).SplitPosition} {first other : Option Nat}
    (firstPort : (pair.skeletonPair inside).PortAt C u first)
    (otherPort : (pair.skeletonPair inside).PortAt C v other)
    (firstIncident : PortAngles.Incident (reference C.val) (angles.corner C) first)
    (otherIncident : PortAngles.Incident (reference C.val) (angles.corner C) other)
    (different : first ≠ other) (missing : v ∉ angles.path.walk.support) :
    Sum.inl (some C) ∈ pair.componentPositions inside a := by
  let S := pair.skeletonPair inside
  apply angles.path.marked_of_single_neighbour (w := u) here
  intro z onPath edge
  obtain ⟨tag, port⟩ := S.portAt_of_adjacent C edge
  have incident := (angles.verified C here).ports ((angles.path.support_iff z).mp onPath) port
  rcases PortAngles.incident_three_repeats firstIncident otherIncident incident with eq | eq | eq
  · exact (different eq).elim
  · exact Tanglegram.PortAt.unique_vertex S C port (eq ▸ firstPort)
  · exact (missing (Tanglegram.PortAt.unique_vertex S C port (eq ▸ otherPort) ▸ onPath)).elim

noncomputable def toReferenceRoute : pair.ReferenceRoute inside reference a where
  start := angles.path.start
  finish := angles.path.finish
  walk := angles.path.walk
  corner := angles.corner
  real := angles.path.avoids_virtual_root
  large C here := angles.path.real_vertices_large C here
  bound C here := (angles.verified C here).bound
  up C here midpoint := (angles.verified C here).ports
    ((angles.path.support_iff _).mp midpoint) (show (pair.skeletonPair inside).PortAt C _ none from rfl)
  down C D child here midpoint := (angles.verified C here).ports
    ((angles.path.support_iff _).mp midpoint) ⟨D, child, rfl, rfl⟩
  contains := by
    classical
    intro b linked
    have here := angles.path.mark_on_path (show pair.bushPosition inside b ∈ pair.componentPositions inside a from
      ⟨b, linked, rfl⟩)
    refine ⟨here, ?_⟩
    change (pair.bushPlacement inside b).position ∈ angles.path.walk.support at here
    generalize pair.bushPlacement inside b = placement at here ⊢
    cases placement with
    | virtualRoot equal => trivial
    | commonEdge D equal proper => trivial
    | privateSplit cover large size proper expanded =>
      have onClade : Sum.inl (some cover.clade) ∈ angles.path.walk.support := here
      have meets := Finset.card_pos.mp (lt_trans Nat.zero_lt_one size)
      simpa only [Tanglegram.CladePlacement.PermitsCorner, dite_eq_left cover.clade.property] using
        (angles.verified cover.clade onClade).splits b linked meets

end ComponentAngles
end ProtectedPair
end Tanglegrams
