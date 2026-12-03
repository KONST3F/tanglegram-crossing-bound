import Tanglegrams.PortRegions
import Tanglegrams.IncidentAngles
import Tanglegrams.FourPortProjection
import Tanglegrams.CoherentRouteData

namespace Tanglegrams

namespace PortAngles

theorem mem_terminal_image {D : Finset Nat} {p : Option Nat} :
    p ∈ D.image some ↔ OnSide D p := by
  cases p <;> simp [OnSide]

theorem isolate_in_image {D : Finset Nat} {ports : Finset (Option Nat)} {z : Option Nat}
    (present : z ∈ ports) (inside : OnSide D z)
    (others : ∀ a ∈ ports, a ≠ z → ¬ OnSide D a) : D.image some ∩ ports = {z} := by
  ext a
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := Finset.mem_inter.mp h
    exact Finset.mem_singleton.mpr (by_contra fun neq => others a hr neq (mem_terminal_image.mp hl))
  · intro h
    have eq := Finset.mem_singleton.mp h
    subst a
    exact Finset.mem_inter.mpr ⟨mem_terminal_image.mpr inside, present⟩

theorem isolate_outside_image {D : Finset Nat} {ports : Finset (Option Nat)} {z : Option Nat}
    (present : z ∈ ports) (outside : ¬ OnSide D z)
    (others : ∀ a ∈ ports, a ≠ z → OnSide D a) : ports \ D.image some = {z} := by
  ext a
  constructor
  · intro h
    obtain ⟨hl, hr⟩ := Finset.mem_sdiff.mp h
    exact Finset.mem_singleton.mpr (by_contra fun neq => hr (mem_terminal_image.mpr (others a hl neq)))
  · intro h
    have eq := Finset.mem_singleton.mp h
    subst a
    exact Finset.mem_sdiff.mpr ⟨present, fun h => outside (mem_terminal_image.mp h)⟩

theorem four_terminal_pendant {D : Finset Nat} {z b c d : Option Nat}
    (split : (OnSide D z ∧ ¬ OnSide D b ∧ ¬ OnSide D c ∧ ¬ OnSide D d) ∨
      (¬ OnSide D z ∧ OnSide D b ∧ OnSide D c ∧ OnSide D d)) :
    D.image some ∩ {z, b, c, d} = {z} ∨ {z, b, c, d} \ D.image some = {z} := by
  rcases split with ⟨hz, hb, hc, hd⟩ | ⟨hz, hb, hc, hd⟩
  · apply Or.inl (isolate_in_image (by simp) hz ?_)
    intro a ha different
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (different rfl).elim
    · exact hb
    · exact hc
    · exact hd
  · apply Or.inr (isolate_outside_image (by simp) hz ?_)
    intro a ha different
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl
    · exact (different rfl).elim
    · exact hb
    · exact hc
    · exact hd

end PortAngles

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

private theorem skeleton_clade_at_bush_side (inside : kept ⊆ T.labels) {C : Finset Nat}
    (common : C ∈ (pair.skeletonPair inside).commonClades) (b : pair.BushVertex) :
    C ∈ (pair.treeOf b).skeleton.clades := by
  cases b with
  | inl a => exact (Finset.mem_inter.mp common).1
  | inr a => exact (Finset.mem_inter.mp common).2

/-- A witnessed direction towards one marked terminal yields its physical pendant. -/
theorem pendant_from_occupied_port (inside : kept ⊆ T.labels) (C : (pair.skeletonPair inside).CommonClade)
    (p : (pair.skeletonPair inside).LocalPort C) (b : pair.BushVertex) {ports : Finset (Option Nat)}
    (included : ∀ a, some a ∈ ports → a ∈ kept) (target : p.terminal ∈ ports)
    (exclusive : ∀ a ∈ ports, a ≠ p.terminal → ¬ p.Contains a)
    (inDirection : p.AttachmentWithin (pair.clusterOf b).leafLabels) :
    FourPort.PendantWitness pair b ports p.terminal := by
  classical
  cases p with
  | up =>
    apply FourPort.pendantWitness_of_outside pair b (pair.skeleton_clade_at_bush_side inside C.property b)
      inDirection included
    exact PortAngles.isolate_outside_image target (by simp [Tanglegram.LocalPort.terminal, PortAngles.OnSide])
      (fun a ha ne => Classical.not_not.mp (exclusive a ha ne))
  | child D immediate =>
    apply FourPort.pendantWitness_of_below pair b (pair.skeleton_clade_at_bush_side inside D.property b)
      inDirection included
    exact PortAngles.isolate_in_image target (Tanglegram.portRepresentative_mem_of_localChild immediate) exclusive

private theorem skeleton_of_bush_side (inside : kept ⊆ T.labels) (b : pair.BushVertex) :
    (pair.treeOf b).skeleton = (pair.skeletonPair inside).left ∨
      (pair.treeOf b).skeleton = (pair.skeletonPair inside).right := by
  cases b
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- If the route ends at a private split, the occupied axis and the forced
corner determine a marked bush on the selected pendant of the four ports. -/
theorem pendant_from_private_corner (inside : kept ⊆ T.labels)
    (reference : Finset Nat → List Nat) (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    (corner : (pair.skeletonPair inside).CommonClade → Nat)
    (C : (pair.skeletonPair inside).CommonClade) (axis p other : (pair.skeletonPair inside).LocalPort C)
    {x y : Option Nat} (xOnAxis : axis.Contains x) (yOnAxis : axis.Contains y)
    (bush : pair.BushVertex) (atC : pair.bushPosition inside bush = .inl (some C))
    (accepts : (pair.bushPlacement inside bush).PermitsCorner reference
      (fun E => if h : E ∈ (pair.skeletonPair inside).commonClades then corner ⟨E, h⟩ else 0))
    (primary : PortAngles.Incident (reference C.val) (corner C) axis.terminal)
    (pOther : p.terminal = PortAngles.otherPort (reference C.val) (corner C) axis.terminal)
    {h : Nat} (alternate : PortAngles.Incident (reference C.val) h axis.terminal)
    (otherOther : other.terminal = PortAngles.otherPort (reference C.val) h axis.terminal)
    (different : corner C ≠ h)
    (included : ∀ a, some a ∈ ({p.terminal, other.terminal, x, y} : Finset (Option Nat)) → a ∈ kept) :
    FourPort.PendantWitness pair bush {p.terminal, other.terminal, x, y} p.terminal := by
  let S := pair.skeletonPair inside
  let D := (pair.clusterOf bush).leafLabels
  have hD : D ∈ (pair.treeOf bush).skeleton.clades :=
    ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment bush)
  have side := pair.skeleton_of_bush_side inside bush
  change (pair.bushPlacement inside bush).position = _ at atC
  generalize mark : pair.bushPlacement inside bush = place at atC accepts
  cases place with
  | virtualRoot => cases atC
  | commonEdge => cases atC
  | privateSplit cover large size proper expansion =>
    have same : cover.clade = C := Option.some.inj (Sum.inl.inj atC)
    subst C
    have notCommon : D ∉ S.commonClades := by
      intro hc
      exact proper.ne (Finset.inter_eq_right.mpr (Tanglegram.localPorts_subset.trans
        (cover.least D hc Finset.Subset.rfl)))
    have allowedG : PortAngles.CrossesAt (D ∩ S.localPorts cover.clade.val) (reference cover.clade.val)
        (corner cover.clade) := by
      simpa only [Tanglegram.CladePlacement.PermitsCorner, dite_eq_left cover.clade.property] using accepts
    have rejectsH : ¬ PortAngles.CrossesAt (D ∩ S.localPorts cover.clade.val) (reference cover.clade.val) h := by
      intro acceptedH
      obtain ⟨Q, hL, hR, _⟩ := S.exists_localTanglegram cover.clade.property large
      rcases side with l | r
      · have ho := (valid cover.clade.val cover.clade.property large).1
        rw [PlaneTree.restrictedFrontiers_eq_prune, hL] at ho
        exact different (Tanglegram.private_local_angle_unique (Or.inl l) hD notCommon cover (l.symm ▸ hL)
          ho allowedG acceptedH primary alternate)
      · have ho := (valid cover.clade.val cover.clade.property large).2
        rw [PlaneTree.restrictedFrontiers_eq_prune, hR] at ho
        exact different (Tanglegram.private_local_angle_unique (Or.inr r) hD notCommon cover (r.symm ▸ hR)
          ho allowedG acceptedH primary alternate)
    have hFirst := (PortAngles.crossesAt_iff_of_incident primary).mp allowedG
    have hSecond := fun sep => rejectsH ((PortAngles.crossesAt_iff_of_incident alternate).mpr sep)
    rw [← pOther] at hFirst
    rw [← otherOther] at hSecond
    have directions := PortAngles.separates_one_of_two_incident_angles
      (PortAngles.separatesAngle_comm.mp hFirst) hSecond
    have atP := p.on_private_side_iff side hD cover rfl p.terminal_contains
    have atOther := other.on_private_side_iff side hD cover rfl other.terminal_contains
    have atX := axis.on_private_side_iff side hD cover rfl xOnAxis
    have atY := axis.on_private_side_iff side hD cover rfl yOnAxis
    rcases directions with ⟨hp, hx, hb⟩ | ⟨hp, hx, hb⟩
    · exact FourPort.pendantWitness_of_attachment pair bush included (PortAngles.four_terminal_pendant
        (Or.inl ⟨atP.mpr hp, fun h => hb (atOther.mp h), fun h => hx (atX.mp h), fun h => hx (atY.mp h)⟩))
    · exact FourPort.pendantWitness_of_attachment pair bush included (PortAngles.four_terminal_pendant
        (Or.inr ⟨fun h => hp (atP.mp h), atOther.mpr hb, atX.mpr hx, atY.mpr hx⟩))

namespace ReferenceRoute

variable {pair} {inside : kept ⊆ T.labels} {reference : Finset Nat → List Nat} {a : pair.BushVertex}
    (route : pair.ReferenceRoute inside reference a)

local notation "S" => pair.skeletonPair inside

theorem incident_at_port {C : (S).CommonClade} (p : (S).LocalPort C)
    (present : Sum.inl (some C) ∈ route.walk.support) (mid : p.midpoint ∈ route.walk.support) :
    PortAngles.Incident (reference C.val) (route.corner C) p.terminal := by
  cases p with
  | up => exact route.up C present mid
  | child D immediate => exact route.down C D immediate present mid

/-- A request on a full edge is witnessed on a physical pendant. Either
the second direction of its corner leads to a marked bush, or the real
endpoint itself has a private attachment accepting that corner. -/
theorem pendant_from_route_corner (valid : (S).ValidLocalOrders reference)
    (inSpan : ∀ w ∈ route.walk.support, w ∈ UnbranchedPaths.pathSpan (S).subdividedSplitGraph
      (pair.componentPositions inside a))
    (markedOfSingle : ∀ {v w : (S).SplitPosition}, v ∈ route.walk.support →
      (∀ x ∈ route.walk.support, (S).subdividedSplitGraph.Adj v x → x = w) →
      v ∈ pair.componentPositions inside a)
    (C : (S).CommonClade) (axis p other : (S).LocalPort C)
    (present : Sum.inl (some C) ∈ route.walk.support) (axisOn : axis.midpoint ∈ route.walk.support)
    {x y : Option Nat} (xOnAxis : axis.Contains x) (yOnAxis : axis.Contains y)
    (pOther : p.terminal = PortAngles.otherPort (reference C.val) (route.corner C) axis.terminal)
    {h : Nat} (alternate : PortAngles.Incident (reference C.val) h axis.terminal)
    (otherOther : other.terminal = PortAngles.otherPort (reference C.val) h axis.terminal)
    (different : route.corner C ≠ h) (pNeAxis : p ≠ axis) (pNeOther : p ≠ other)
    (included : ∀ a, some a ∈ ({p.terminal, other.terminal, x, y} : Finset (Option Nat)) → a ∈ kept) :
    ∃ b, pair.graph.Linked a b ∧ FourPort.PendantWitness pair b {p.terminal, other.terminal, x, y} p.terminal := by
  have primary := route.incident_at_port axis present axisOn
  by_cases otherOn : p.midpoint ∈ route.walk.support
  · obtain ⟨b, linked, inDirection⟩ := pair.linked_bush_in_port_of_midpoint inside a C p
      (inSpan p.midpoint otherOn) p.midpoint_adj
    refine ⟨b, linked, pair.pendant_from_occupied_port inside C p b included (by simp) ?_ inDirection⟩
    intro z present' different'
    simp only [Finset.mem_insert, Finset.mem_singleton] at present'
    rcases present' with rfl | rfl | rfl | rfl
    · exact (different' rfl).elim
    · exact other.distinct_ports_disjoint _ pNeOther.symm other.terminal_contains
    · exact axis.distinct_ports_disjoint _ pNeAxis.symm xOnAxis
    · exact axis.distinct_ports_disjoint _ pNeAxis.symm yOnAxis
  · have oneNeighbour : ∀ w ∈ route.walk.support, (S).subdividedSplitGraph.Adj (.inl (some C)) w →
        w = axis.midpoint := by
      intro w hw adjacent
      have asPort : ∃ q : (S).LocalPort C, w = q.midpoint := by
        rcases (S).real_neighbour C w adjacent with eq | ⟨D, immediate, eq⟩
        · exact ⟨.up, eq⟩
        · exact ⟨.child D immediate, eq⟩
      obtain ⟨q, rfl⟩ := asPort
      have qi := route.incident_at_port q present hw
      have choice : q.terminal = axis.terminal ∨ q.terminal = p.terminal := by
        unfold PortAngles.Incident at qi
        rw [pOther]
        rcases PortAngles.ends_of_incident primary with ⟨l, r⟩ | ⟨r, l⟩
        · simpa only [l, r] using qi
        · simpa only [l, r, or_comm] using qi
      have eq : q = axis := by
        rcases choice with eq | eq
        · exact Tanglegram.LocalPort.terminal_injective eq
        · have qp := Tanglegram.LocalPort.terminal_injective eq
          exact (otherOn (qp ▸ hw)).elim
      exact congrArg Tanglegram.LocalPort.midpoint eq
    obtain ⟨b, linked, atC⟩ := markedOfSingle present oneNeighbour
    refine ⟨b, linked, pair.pendant_from_private_corner inside reference valid route.corner C axis p other
      xOnAxis yOnAxis b atC (route.contains b linked).2 primary pOther alternate otherOther different included⟩

end ReferenceRoute

end ProtectedPair
end Tanglegrams
