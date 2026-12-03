import Tanglegrams.PhysicalGapSides

namespace Tanglegrams

namespace ProtectedPair
namespace ReferenceRoute

variable {T : Tanglegram} {kept : Finset Nat} {pair : ProtectedPair T kept}
  {inside : kept ⊆ T.labels} {reference : Finset Nat → List Nat} {a : pair.BushVertex}
  (route : pair.ReferenceRoute inside reference a)

local notation "S" => pair.skeletonPair inside

/-- Reflect the reference corner along with its local frontier. -/
noncomputable def orientedCorner (orientation : (S).CommonClade → Bool) (C : Finset Nat) : Nat :=
  if h : C ∈ (S).commonClades then
    if orientation ⟨C, h⟩ then (reference C).length - route.corner ⟨C, h⟩ else route.corner ⟨C, h⟩
  else 0

/-- Read the side of an occupied midpoint from an incident end of the route.
If the midpoint is the whole route, either side can be used. -/
noncomputable def midpointSide (orientation : (S).CommonClade → Bool) (C : Finset Nat) : Bool := by
  classical
  exact if h : C ∈ (S).commonClades then
    let D : (S).CommonClade := ⟨C, h⟩
    if Sum.inl (some D) ∈ route.walk.support then (route.angles D).second ^^ orientation D
    else (route.angles D).first ^^ orientation ((S).commonSplitTree.parent D)
  else false

private theorem orientedCorner_bound (orientation : (S).CommonClade → Bool)
    {C : (S).CommonClade} (onPath : Sum.inl (some C) ∈ route.walk.support) :
    route.orientedCorner orientation C.val ≤ ((S).orientedLocalOrders reference orientation C.val).length := by
  obtain ⟨C, hc⟩ := C
  have bound := route.bound ⟨C, hc⟩ onPath
  cases h : orientation ⟨C, hc⟩ <;>
    simp [orientedCorner, Tanglegram.orientedLocalOrders, hc, h, bound]

private theorem orientedCorner_incident (orientation : (S).CommonClade → Bool)
    {C : (S).CommonClade} (onPath : Sum.inl (some C) ∈ route.walk.support) {p : Option Nat}
    (hit : PortAngles.Incident (reference C.val) (route.corner C) p) :
    PortAngles.Incident ((S).orientedLocalOrders reference orientation C.val)
      (route.orientedCorner orientation C.val) p := by
  obtain ⟨C, hc⟩ := C
  cases h : orientation ⟨C, hc⟩
  · simpa only [orientedCorner, Tanglegram.orientedLocalOrders, dite_eq_left hc, h, Bool.false_eq_true,
      ite_false] using hit
  · simpa only [orientedCorner, Tanglegram.orientedLocalOrders, dite_eq_left hc, h, ite_true] using
      (PortAngles.incident_reverse_iff (route.bound ⟨C, hc⟩ onPath) p).mpr hit

private theorem orientedCorner_permits (orientation : (S).CommonClade → Bool)
    {b : pair.BushVertex} (linked : pair.graph.Linked a b) :
    (pair.bushPlacement inside b).PermitsCorner ((S).orientedLocalOrders reference orientation)
      (route.orientedCorner orientation) := by
  obtain ⟨onPath, permits⟩ := route.contains b linked
  change (pair.bushPlacement inside b).position ∈ route.walk.support at onPath
  generalize eq : pair.bushPlacement inside b = placement at onPath permits ⊢
  cases placement with
  | virtualRoot => trivial
  | commonEdge => trivial
  | privateSplit cover large size proper expanded =>
    have bound := route.bound cover.clade onPath
    have hc := cover.clade.property
    have before : PortAngles.CrossesAt ((pair.clusterOf b).leafLabels ∩ (S).localPorts cover.clade.val)
        (reference cover.clade.val) (route.corner cover.clade) := by
      simpa only [Tanglegram.CladePlacement.PermitsCorner, dite_eq_left hc] using permits
    cases h : orientation cover.clade
    · simpa only [Tanglegram.CladePlacement.PermitsCorner, orientedCorner,
        Tanglegram.orientedLocalOrders, dite_eq_left hc, Subtype.coe_eta, h, Bool.false_eq_true,
        ite_false] using before
    · simpa only [Tanglegram.CladePlacement.PermitsCorner, orientedCorner,
        Tanglegram.orientedLocalOrders, dite_eq_left hc, Subtype.coe_eta, h, ite_true] using
        (PortAngles.crossesAt_reverse_iff bound _).mpr before

private theorem oriented_upSide (valid : (S).ValidLocalOrders reference)
    (orientation : (S).CommonClade → Bool) {C : (S).CommonClade}
    (onPath : Sum.inl (some C) ∈ route.walk.support) (mid : (S).lowerMidpoint C ∈ route.walk.support) :
    PortAngles.upSide ((S).orientedLocalOrders reference orientation C.val)
      (route.orientedCorner orientation C.val) = ((route.angles C).second ^^ orientation C) := by
  obtain ⟨C, hc⟩ := C
  change _ = (PortAngles.upSide (reference C) (route.corner ⟨C, hc⟩) ^^ orientation ⟨C, hc⟩)
  cases h : orientation ⟨C, hc⟩
  · simp [Tanglegram.orientedLocalOrders, orientedCorner, hc, h]
  · simpa [Tanglegram.orientedLocalOrders, orientedCorner, hc, h] using PortAngles.upSide_reverse
      ((S).local_order_nonempty reference valid ⟨C, hc⟩ (route.large ⟨C, hc⟩ onPath))
      (route.bound ⟨C, hc⟩ onPath) (route.up ⟨C, hc⟩ onPath mid)

private theorem oriented_downSide (valid : (S).ValidLocalOrders reference)
    (orientation : (S).CommonClade → Bool) {C D : (S).CommonClade}
    (child : D.val ∈ (S).localChildren C.val)
    (onPath : Sum.inl (some C) ∈ route.walk.support) (mid : (S).lowerMidpoint D ∈ route.walk.support) :
    PortAngles.downSide ((S).orientedLocalOrders reference orientation C.val)
      (route.orientedCorner orientation C.val) (Tanglegram.portRepresentative D.val) =
      ((route.angles D).first ^^ orientation C) := by
  have parent := (S).commonSplitTree_parent_of_child C D child
  unfold angles
  dsimp only
  rw [parent]
  obtain ⟨C, hc⟩ := C
  cases h : orientation ⟨C, hc⟩
  · simp [Tanglegram.orientedLocalOrders, orientedCorner, hc, h]
  · simpa [Tanglegram.orientedLocalOrders, orientedCorner, hc, h] using PortAngles.downSide_reverse
      ((S).local_order_nodup reference valid ⟨C, hc⟩ (route.large ⟨C, hc⟩ onPath))
      (route.bound ⟨C, hc⟩ onPath) (route.down ⟨C, hc⟩ D child onPath mid)

private theorem midpointSide_eq_up (orientation : (S).CommonClade → Bool)
    {D : (S).CommonClade} (onPath : Sum.inl (some D) ∈ route.walk.support) :
    route.midpointSide orientation D.val = ((route.angles D).second ^^ orientation D) := by
  classical
  obtain ⟨D, hd⟩ := D
  simp [midpointSide, hd, onPath]

private theorem midpointSide_eq_down (orientation : (S).CommonClade → Bool)
    (satisfies : ∀ D p, D ≠ (S).cladeRoot → route.requests D p →
      (orientation ((S).commonSplitTree.parent D) ^^ orientation D) = p.parity)
    {C D : (S).CommonClade} (child : D.val ∈ (S).localChildren C.val)
    (onPath : Sum.inl (some C) ∈ route.walk.support) (mid : (S).lowerMidpoint D ∈ route.walk.support) :
    route.midpointSide orientation D.val = ((route.angles D).first ^^ orientation C) := by
  classical
  have parent := (S).commonSplitTree_parent_of_child C D child
  by_cases other : Sum.inl (some D) ∈ route.walk.support
  · have notRoot : D ≠ (S).cladeRoot := by
      intro eq
      have proper : D.val ⊂ C.val := (Tanglegram.mem_localChildren.mp child).2.1
      rw [eq] at proper
      exact (not_lt_of_ge (Finset.card_le_card ((S).clade_subset_root C))) (Finset.card_lt_card proper)
    have request : route.requests D (route.angles D) := ⟨parent.symm ▸ onPath, other, mid, rfl⟩
    have parity := satisfies D (route.angles D) notRoot request
    have sides := ((route.angles D).parity_iff_agree_after_flips _ _).mp parity
    rw [parent] at sides
    rw [route.midpointSide_eq_up orientation other, sides]
  · obtain ⟨D, hd⟩ := D
    simp [midpointSide, hd, other, parent]

private theorem agrees_near_real (valid : (S).ValidLocalOrders reference)
    (orientation : (S).CommonClade → Bool)
    (satisfies : ∀ D p, D ≠ (S).cladeRoot → route.requests D p →
      (orientation ((S).commonSplitTree.parent D) ^^ orientation D) = p.parity)
    {C : (S).CommonClade} {w : (S).SplitPosition}
    (onPath : Sum.inl (some C) ∈ route.walk.support) (nearby : w ∈ route.walk.support)
    (adjacent : (S).subdividedSplitGraph.Adj (.inl (some C)) w) :
    (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation)
      (route.orientedCorner orientation) (route.midpointSide orientation) (.inl (some C)) =
    (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation)
      (route.orientedCorner orientation) (route.midpointSide orientation) w := by
  let selected := (S).orientedLocalOrders reference orientation
  have validSelected : (S).ValidLocalOrders selected := (S).orientedLocalOrders_valid reference valid orientation
  have bound := route.orientedCorner_bound orientation onPath
  rcases (S).real_neighbour C w adjacent with rfl | ⟨D, child, rfl⟩
  · have incident := route.orientedCorner_incident orientation onPath (route.up C onPath nearby)
    have gap := (S).absoluteGap_upSide selected validSelected C (route.large C onPath) bound incident
    change _ = PortAngles.sideIndex (route.midpointSide orientation C.val) ((S).assembledOffset selected C.val)
      ((S).assembledOrder selected C.val).length
    rw [route.midpointSide_eq_up orientation onPath, ← route.oriented_upSide valid orientation onPath nearby]
    exact gap
  · have incident := route.orientedCorner_incident orientation onPath (route.down C D child onPath nearby)
    have gap := (S).absoluteGap_downSide selected validSelected C D (route.large C onPath) child bound incident
    change _ = PortAngles.sideIndex (route.midpointSide orientation D.val) ((S).assembledOffset selected D.val)
      ((S).assembledOrder selected D.val).length
    rw [route.midpointSide_eq_down orientation satisfies child onPath nearby,
      ← route.oriented_downSide valid orientation child onPath nearby]
    exact gap

private theorem agrees_along (valid : (S).ValidLocalOrders reference)
    (orientation : (S).CommonClade → Bool)
    (satisfies : ∀ D p, D ≠ (S).cladeRoot → route.requests D p →
      (orientation ((S).commonSplitTree.parent D) ^^ orientation D) = p.parity)
    {x y : (S).SplitPosition} (hx : x ∈ route.walk.support) (hy : y ∈ route.walk.support)
    (adjacent : (S).subdividedSplitGraph.Adj x y) :
    (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation)
      (route.orientedCorner orientation) (route.midpointSide orientation) x =
    (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation)
      (route.orientedCorner orientation) (route.midpointSide orientation) y := by
  cases x with
  | inl x =>
    cases x with
    | none => exact (route.real hx).elim
    | some C => exact route.agrees_near_real valid orientation satisfies hx hy adjacent
  | inr e =>
    cases y with
    | inl y =>
      cases y with
      | none => exact (route.real hy).elim
      | some C => exact (route.agrees_near_real valid orientation satisfies hy hx adjacent.symm).symm
    | inr f =>
      rcases (S).commonSplitTree.withOuterRoot.midpoint_neighbour e (.inr f) adjacent with eq | eq <;> cases eq

theorem assembled (valid : (S).ValidLocalOrders reference) (orientation : (S).CommonClade → Bool)
    (satisfies : ∀ D p, D ≠ (S).cladeRoot → route.requests D p →
      (orientation ((S).commonSplitTree.parent D) ^^ orientation D) = p.parity) :
    ∃ u v, ∃ p : (S).subdividedSplitGraph.Walk u v,
      ∃ corner : Finset Nat → Nat, ∃ side : Finset Nat → Bool,
      (∀ i < p.length, (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation) corner side
          (p.getVert i) = (S).absoluteGapAtPosition ((S).orientedLocalOrders reference orientation) corner side
          (p.getVert (i + 1))) ∧
      ∀ b, pair.graph.Linked a b → pair.bushPosition inside b ∈ p.support ∧
        (pair.bushPlacement inside b).PermitsCorner ((S).orientedLocalOrders reference orientation) corner := by
  refine ⟨route.start, route.finish, route.walk, route.orientedCorner orientation,
    route.midpointSide orientation, ?_, ?_⟩
  · intro i hi
    exact route.agrees_along valid orientation satisfies (route.walk.getVert_mem_support i)
      (route.walk.getVert_mem_support (i + 1)) (route.walk.adj_getVert_succ hi)
  · intro b linked
    exact ⟨(route.contains b linked).1, route.orientedCorner_permits orientation linked⟩

end ReferenceRoute

theorem assembledRoutes_of_reference_routes {T : Tanglegram} {kept : Finset Nat}
    (pair : ProtectedPair T kept) (inside : kept ⊆ T.labels) (reference : Finset Nat → List Nat)
    (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    (routes : ∀ a, pair.ReferenceRoute inside reference a)
    (orientation : (pair.skeletonPair inside).CommonClade → Bool)
    (satisfies : ∀ D a p, D ≠ (pair.skeletonPair inside).cladeRoot → (routes a).requests D p →
      (orientation ((pair.skeletonPair inside).commonSplitTree.parent D) ^^ orientation D) = p.parity) :
    pair.AssembledRoutes inside ((pair.skeletonPair inside).orientedLocalOrders reference orientation) := by
  intro a
  exact (routes a).assembled valid orientation (fun D p => satisfies D a p)

end ProtectedPair

namespace SplitGeometry

/-- Assemble the geometric certificate from physical reference routes and
projections that rule out the conflicting edge requests. -/
noncomputable def of_reference_routes (T : Tanglegram)
    (pair : ProtectedPair T (T.labels \ T.dirtyLabels))
    (reference : Finset Nat → List Nat)
    (valid : (pair.skeletonPair Finset.sdiff_subset).ValidLocalOrders reference)
    (routes : ∀ a, pair.ReferenceRoute Finset.sdiff_subset reference a)
    (project : ∀ v j k p q, v ≠ (pair.skeletonPair Finset.sdiff_subset).cladeRoot →
      (routes j).requests v p → (routes k).requests v q → p.agreeAtExactlyOneEnd q →
      Nonempty (SplitAssembly.ConflictProjection pair.graph j k)) : SplitGeometry T :=
  of_assembled_routes T pair reference valid (fun v j p => (routes j).requests v p) project
    (fun orientation satisfies => pair.assembledRoutes_of_reference_routes Finset.sdiff_subset reference
      valid routes orientation satisfies)

end SplitGeometry

end Tanglegrams
