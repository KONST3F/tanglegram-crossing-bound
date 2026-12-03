import Tanglegrams.EdgePortChoices
import Tanglegrams.ComponentAngles
import Tanglegrams.PhysicalGapSides

namespace Tanglegrams

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)
    (inside : kept ⊆ T.labels) (reference : Finset Nat → List Nat)

private theorem component_pendant {a : pair.BushVertex}
    (angles : pair.ComponentAngles inside reference a)
    (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    {C : (pair.skeletonPair inside).CommonClade}
    (axis p other : (pair.skeletonPair inside).LocalPort C)
    (present : Sum.inl (some C) ∈ angles.toReferenceRoute.walk.support)
    (axisOn : axis.midpoint ∈ angles.toReferenceRoute.walk.support)
    {x y : Option Nat} (xOnAxis : axis.Contains x) (yOnAxis : axis.Contains y)
    (pOther : p.terminal = PortAngles.otherPort (reference C.val) (angles.toReferenceRoute.corner C) axis.terminal)
    {h : Nat} (alternate : PortAngles.Incident (reference C.val) h axis.terminal)
    (otherOther : other.terminal = PortAngles.otherPort (reference C.val) h axis.terminal)
    (different : angles.toReferenceRoute.corner C ≠ h) (pNeAxis : p ≠ axis) (pNeOther : p ≠ other)
    {ports : Finset (Option Nat)} (samePorts : {p.terminal, other.terminal, x, y} = ports)
    (included : ∀ a, some a ∈ ports → a ∈ kept) :
    ∃ b, pair.graph.Linked a b ∧ FourPort.PendantWitness pair b ports p.terminal := by
  rw [← samePorts] at included ⊢
  exact angles.toReferenceRoute.pendant_from_route_corner valid
    (fun w hw => (angles.path.support_iff w).mp hw)
    (fun present adjacent => angles.path.marked_of_single_neighbour present adjacent)
    C axis p other present axisOn xOnAxis yOnAxis pOther alternate otherOther different pNeAxis pNeOther included

private theorem project_from_pendants (clean : kept ⊆ T.labels \ T.dirtyLabels)
    (r : FourPort.Representatives) (included : ∀ a, some a ∈ r.ports → a ∈ kept)
    {j k : pair.BushVertex}
    (jAnchor : ∃ b, pair.graph.Linked j b ∧ FourPort.PendantWitness pair b r.ports r.a)
    (kAnchor : ∃ b, pair.graph.Linked k b ∧ FourPort.PendantWitness pair b r.ports r.a)
    (jTrack : ∃ b, pair.graph.Linked j b ∧ FourPort.PendantWitness pair b r.ports r.c)
    (kTrack : ∃ b, pair.graph.Linked k b ∧ FourPort.PendantWitness pair b r.ports r.d)
    (stem : FourPort.StemWitness T r.ports r.c r.d) :
    Nonempty (SplitAssembly.ConflictProjection pair.graph j k) := by
  obtain ⟨_, jAnchorLinked, jAnchorSide⟩ := jAnchor
  obtain ⟨_, kAnchorLinked, kAnchorSide⟩ := kAnchor
  obtain ⟨_, jTrackLinked, jTrackSide⟩ := jTrack
  obtain ⟨_, kTrackLinked, kTrackSide⟩ := kTrack
  let oldRoot := T.labels.sup id + 1
  have fresh : oldRoot ∉ T.labels := by
    intro member
    have bound := Finset.le_sup (f := id) member
    change oldRoot ≤ T.labels.sup id at bound
    dsimp [oldRoot] at bound
    omega
  exact FourPort.conflictProjection_of_four_pendants pair (clean.trans Finset.sdiff_subset)
    (fun a ha => (Finset.mem_sdiff.mp (clean ha)).2) r included oldRoot fresh
    jAnchorLinked kAnchorLinked jTrackLinked kTrackLinked jAnchorSide kAnchorSide jTrackSide kTrackSide stem

/-- Opposite parity requests agree on one corner and use different corners at
the other end. The shared corner supplies the anchor for the four-port cut. -/
theorem reference_routes_project_conflict (clean : kept ⊆ T.labels \ T.dirtyLabels)
    (valid : (pair.skeletonPair inside).ValidLocalOrders reference)
    (routes : ∀ a, pair.ComponentAngles inside reference a)
    (D : (pair.skeletonPair inside).CommonClade) (j k : pair.BushVertex)
    (p q : SplitAssembly.AnglePair) (notRoot : D ≠ (pair.skeletonPair inside).cladeRoot)
    (first : (routes j).toReferenceRoute.requests D p)
    (second : (routes k).toReferenceRoute.requests D q)
    (conflict : p.agreeAtExactlyOneEnd q) :
    Nonempty (SplitAssembly.ConflictProjection pair.graph j k) := by
  classical
  let S := pair.skeletonPair inside
  let C := S.commonSplitTree.parent D
  have child : D.val ∈ S.localChildren C.val := S.child_of_parent_eq D C notRoot rfl
  let parentAxis : S.LocalPort C := .child D child
  let childAxis : S.LocalPort D := .up
  let J := (routes j).toReferenceRoute
  let K := (routes k).toReferenceRoute
  obtain ⟨jParent, jChild, jMid, rfl⟩ := first
  obtain ⟨kParent, kChild, kMid, rfl⟩ := second
  have jP := J.incident_at_port parentAxis jParent jMid
  have jD := J.incident_at_port childAxis jChild jMid
  have kP := K.incident_at_port parentAxis kParent kMid
  have kD := K.incident_at_port childAxis kChild kMid
  have largeP := J.large C jParent
  have largeD := J.large D jChild
  have jpBound := J.bound C jParent
  have jdBound := J.bound D jChild
  have kpBound := K.bound C kParent
  have kdBound := K.bound D kChild
  have ndP := S.local_order_nodup reference valid C largeP
  have ndD := S.local_order_nodup reference valid D largeD
  have manyP := S.selected_local_length valid C largeP
  have manyD := S.selected_local_length valid D largeD
  have leftClade : D.val ∈ pair.left.skeleton.clades := (Finset.mem_inter.mp D.property).1
  have included (ports : S.EdgePortChoices C D child) :
      ∀ a, some a ∈ ports.parentFirst.ports → a ∈ kept := by
    intro a ha
    have inS := ports.parentFirst_in_labels a ha
    simpa only [S, pair.skeletonPair_labels inside] using inS
  rcases conflict with ⟨sameP, diffD⟩ | ⟨diffP, sameD⟩
  · have equalP : J.corner C = K.corner C :=
      PortAngles.gap_eq_of_previous_flag_eq ndP jpBound kpBound jP kP sameP
    have unequalD : J.corner D ≠ K.corner D := fun eq => diffD
      (congrArg (PortAngles.upSide (reference D.val)) eq)
    obtain ⟨alt, altBound, altNe, altP⟩ := PortAngles.exists_other_incident_gap (by omega) jpBound jP
    obtain ⟨a, b, aEq, bEq, aNe, bNe, ab⟩ :=
      S.exists_other_corner_ports reference valid C parentAxis largeP jpBound altBound jP altP altNe.symm
    obtain ⟨c, d, cEq, dEq, cNe, dNe, cd⟩ :=
      S.exists_other_corner_ports reference valid D childAxis largeD jdBound kdBound jD kD unequalD
    let ports : S.EdgePortChoices C D child := ⟨a, b, c, d, aNe, bNe, cNe, dNe, ab, cd⟩
    let r := ports.parentFirst
    have inc := included ports
    have rotate : ({c.terminal, d.terminal, a.terminal, b.terminal} : Finset _) = r.ports := by
      ext z
      change z ∈ {c.terminal, d.terminal, a.terminal, b.terminal} ↔
        z ∈ {a.terminal, b.terminal, c.terminal, d.terminal}
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
    have reverseTrack : ({d.terminal, c.terminal, a.terminal, b.terminal} : Finset _) = r.ports := by
      rw [Finset.insert_comm d.terminal c.terminal, rotate]
    refine pair.project_from_pendants clean r inc ?_ ?_ ?_ ?_ ?_
    · exact pair.component_pendant inside reference (routes j) valid parentAxis a b jParent jMid
        ports.childA_inside ports.childB_inside aEq altP bEq altNe.symm aNe ab rfl inc
    · exact pair.component_pendant inside reference (routes k) valid parentAxis a b kParent kMid
        ports.childA_inside ports.childB_inside (equalP ▸ aEq) altP bEq (equalP ▸ altNe.symm) aNe ab rfl inc
    · exact pair.component_pendant inside reference (routes j) valid childAxis c d jChild jMid
        ports.parentA_outside ports.parentB_outside cEq kD dEq unequalD cNe cd rotate inc
    · exact pair.component_pendant inside reference (routes k) valid childAxis d c kChild kMid
        ports.parentA_outside ports.parentB_outside dEq jD cEq unequalD.symm dNe cd.symm reverseTrack inc
    · exact FourPort.stemWitness_of_skeleton_clade pair leftClade inc (Or.inl ports.parentFirst_stem)
  · have unequalP : J.corner C ≠ K.corner C := fun eq => diffP
      (congrArg (fun gap => PortAngles.downSide (reference C.val) gap (Tanglegram.portRepresentative D.val)) eq)
    have equalD : J.corner D = K.corner D :=
      PortAngles.gap_eq_of_next_flag_eq ndD jdBound kdBound jD kD sameD
    obtain ⟨alt, altBound, altNe, altD⟩ := PortAngles.exists_other_incident_gap (by omega) jdBound jD
    obtain ⟨a, b, aEq, bEq, aNe, bNe, ab⟩ :=
      S.exists_other_corner_ports reference valid C parentAxis largeP jpBound kpBound jP kP unequalP
    obtain ⟨c, d, cEq, dEq, cNe, dNe, cd⟩ :=
      S.exists_other_corner_ports reference valid D childAxis largeD jdBound altBound jD altD altNe.symm
    let ports : S.EdgePortChoices C D child := ⟨a, b, c, d, aNe, bNe, cNe, dNe, ab, cd⟩
    let r := ports.childFirst
    have inc : ∀ a, some a ∈ r.ports → a ∈ kept := by
      rw [ports.childFirst_same_ports]
      exact included ports
    have rotate : ({a.terminal, b.terminal, c.terminal, d.terminal} : Finset _) = r.ports :=
      ports.childFirst_same_ports.symm
    have reverseTrack : ({b.terminal, a.terminal, c.terminal, d.terminal} : Finset _) = r.ports := by
      rw [Finset.insert_comm b.terminal a.terminal, rotate]
    refine pair.project_from_pendants clean r inc ?_ ?_ ?_ ?_ ?_
    · exact pair.component_pendant inside reference (routes j) valid childAxis c d jChild jMid
        ports.parentA_outside ports.parentB_outside cEq altD dEq altNe.symm cNe cd rfl inc
    · exact pair.component_pendant inside reference (routes k) valid childAxis c d kChild kMid
        ports.parentA_outside ports.parentB_outside (equalD ▸ cEq) altD dEq (equalD ▸ altNe.symm) cNe cd rfl inc
    · exact pair.component_pendant inside reference (routes j) valid parentAxis a b jParent jMid
        ports.childA_inside ports.childB_inside aEq kP bEq unequalP aNe ab rotate inc
    · exact pair.component_pendant inside reference (routes k) valid parentAxis b a kParent kMid
        ports.childA_inside ports.childB_inside bEq jP aEq unequalP.symm bNe ab.symm reverseTrack inc
    · exact FourPort.stemWitness_of_skeleton_clade pair leftClade inc (Or.inr ports.childFirst_stem)

end ProtectedPair
end Tanglegrams
