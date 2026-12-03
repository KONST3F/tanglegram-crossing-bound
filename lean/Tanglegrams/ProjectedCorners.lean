import Tanglegrams.ContourToGaps

namespace Tanglegrams

namespace PortAngles

theorem crossesAt_gap_le_length {C : Finset Nat} {order : List Nat} {gap : Nat}
    (crosses : CrossesAt C order gap) : gap ≤ order.length := by
  by_contra! beyond
  have prev : order[gap - 1]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  have next : order[gap]? = none := List.getElem?_eq_none_iff.mpr (by omega)
  have nonzero : gap ≠ 0 := by omega
  simp [CrossesAt, SeparatesAngle, previousPort, nextPort, OnSide, nonzero, prev, next] at crosses

theorem crossesAt_singleton_incident {order : List Nat} {gap p : Nat}
    (valid : CrossesAt {p} order gap) : Incident order gap (some p) := by
  have on {x : Option Nat} (h : OnSide ({p} : Finset Nat) x) : x = some p := by
    cases x with
    | none => exact h.elim
    | some x => exact congrArg some (Finset.mem_singleton.mp h)
  rcases valid with ⟨left, _⟩ | ⟨_, right⟩
  · exact Or.inl (on left).symm
  · exact Or.inr (on right).symm

theorem crossesAt_full_incident_up {order : List Nat} {gap : Nat}
    (valid : CrossesAt order.toFinset order gap) : Incident order gap none := by
  have noPrev (h : ¬ OnSide order.toFinset (previousPort order gap)) : previousPort order gap = none := by
    unfold previousPort
    split
    · rfl
    · cases eq : order[gap - 1]? with
      | none => rfl
      | some x =>
        have present : OnSide order.toFinset (previousPort order gap) := by
          simp only [previousPort, ite_eq_right (by assumption), eq, OnSide, List.mem_toFinset]
          exact List.mem_of_getElem? eq
        exact (h present).elim
  have noNext (h : ¬ OnSide order.toFinset (nextPort order gap)) : nextPort order gap = none := by
    unfold nextPort
    cases eq : order[gap]? with
    | none => rfl
    | some x =>
      have present : OnSide order.toFinset (nextPort order gap) := by
        simp only [nextPort, eq, OnSide, List.mem_toFinset]
        exact List.mem_of_getElem? eq
      exact (h present).elim
  rcases valid with ⟨_, right⟩ | ⟨left, _⟩
  · exact Or.inr (noNext right).symm
  · exact Or.inl (noPrev left).symm

/-- A pendant direction has the singleton cluster of that port. The direction
toward the cut has the full cluster of the other terminals. -/
def directionalCluster (order : List Nat) : Option Nat → Finset Nat
  | none => order.toFinset
  | some p => {p}

theorem crossesAt_directional_incident {order : List Nat} {gap : Nat} {port : Option Nat}
    (valid : CrossesAt (directionalCluster order port) order gap) : Incident order gap port := by
  cases port with
  | none => exact crossesAt_full_incident_up valid
  | some p => exact crossesAt_singleton_incident valid

theorem incident_three_repeats {order : List Nat} {g : Nat} {a b c : Option Nat}
    (ha : Incident order g a) (hb : Incident order g b) (hc : Incident order g c) :
    a = b ∨ a = c ∨ b = c := by
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> simp

end PortAngles

namespace ProtectedPair

variable {T R : Tanglegram} {kept retained : Finset Nat}
    (pair : ProtectedPair T kept) (target : ProtectedPair R retained)

/-- A gap of a projected component separates the attachment clusters of
the images of every old member. -/
theorem projected_component_corner (project : pair.graph.Hom target.graph)
    (bl br : AttachmentAddress → Bool)
    (common : target.left.protectedOrder bl = target.right.protectedOrder br)
    (nd : (target.left.protectedOrder bl).Nodup)
    (assigned : target.graph.AdmitsAssignment (target.boundaryAllowed bl br))
    (a : pair.BushVertex) :
    ∃ gap : Nat, ∀ b, pair.graph.Linked a b →
      PortAngles.CrossesAt (target.clusterOf (project.bush b)).leafLabels
        (target.left.protectedOrder bl) gap := by
  obtain ⟨gap, each⟩ := (target.graph.admitsAssignment_iff _).mp assigned (project.bush a)
  refine ⟨gap, fun b linked => ?_⟩
  have allowed := each (project.bush b) (project.linked_image linked)
  generalize eq : project.bush b = image at allowed ⊢
  cases image with
  | inl address =>
    exact (ProtectedTree.crossesAt_iff_isBoundary bl address (target.vertex_attachment (.inl address)) nd gap).mpr allowed
  | inr address =>
    rw [common] at nd ⊢
    exact (ProtectedTree.crossesAt_iff_isBoundary br address (target.vertex_attachment (.inr address)) nd gap).mpr allowed

/-- If each occupied directional track has a witness in the projected component,
the single corner meets every such direction. -/
theorem projected_component_incident_directions (project : pair.graph.Hom target.graph)
    (bl br : AttachmentAddress → Bool)
    (common : target.left.protectedOrder bl = target.right.protectedOrder br)
    (nd : (target.left.protectedOrder bl).Nodup)
    (assigned : target.graph.AdmitsAssignment (target.boundaryAllowed bl br))
    (a : pair.BushVertex) (directions : Set (Option Nat))
    (witness : ∀ port ∈ directions, ∃ b, pair.graph.Linked a b ∧
      (target.clusterOf (project.bush b)).leafLabels =
        PortAngles.directionalCluster (target.left.protectedOrder bl) port) :
    ∃ gap, ∀ port ∈ directions, PortAngles.Incident (target.left.protectedOrder bl) gap port := by
  obtain ⟨gap, each⟩ := pair.projected_component_corner target project bl br common nd assigned a
  refine ⟨gap, fun port present => ?_⟩
  obtain ⟨b, linked, labels⟩ := witness port present
  exact PortAngles.crossesAt_directional_incident (labels ▸ each b linked)

end ProtectedPair
end Tanglegrams
