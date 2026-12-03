import Tanglegrams.ForcedCorners

namespace Tanglegrams

namespace PortAngles

variable {Port : Type} {children : List Port}

theorem distinct_ends_of_corner (nd : children.Nodup) (nonempty : 0 < children.length)
    {g : Nat} (bound : g ≤ children.length) : previousPort children g ≠ nextPort children g := by
  intro eq
  by_cases zero : g = 0
  · have last := (next_none_iff bound).mp (eq.symm.trans ((previous_none_iff bound).mpr zero))
    omega
  · have same := nd.eq_of_getElem?_eq (show g - 1 < children.length by omega)
      (by simpa only [previousPort, nextPort, ite_eq_right zero] using eq)
    omega

theorem gap_eq_of_next_eq (nd : children.Nodup) {g h : Nat}
    (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    (eq : nextPort children g = nextPort children h) : g = h := by
  by_cases last : g = children.length
  · exact last.trans ((next_none_iff hBound).mp (eq.symm.trans ((next_none_iff gBound).mpr last))).symm
  · exact nd.eq_of_getElem?_eq (by omega) eq

/-- A port has two distinct incident corners. For an interior port they sit
immediately before and after the same list entry. -/
theorem exists_other_incident_gap (nonempty : 0 < children.length) {e : Option Port} {g : Nat}
    (bound : g ≤ children.length) (atG : Incident children g e) :
    ∃ h ≤ children.length, h ≠ g ∧ Incident children h e := by
  rcases atG with previous | next
  · by_cases zero : g = 0
    · have atEnd : nextPort children children.length = none := (next_none_iff (Nat.le_refl _)).mpr rfl
      refine ⟨children.length, Nat.le_refl _, by omega, Or.inr ?_⟩
      exact (previous.trans ((previous_none_iff bound).mpr zero)).trans atEnd.symm
    · exact ⟨g - 1, by omega, by omega, Or.inr (by simpa [previousPort, nextPort, zero] using previous)⟩
  · by_cases atEnd : g = children.length
    · have atStart : previousPort children 0 = none := rfl
      exact ⟨0, Nat.zero_le _, by omega, Or.inl ((next.trans ((next_none_iff bound).mpr atEnd)).trans atStart.symm)⟩
    · exact ⟨g + 1, by omega, by omega, Or.inl (by simpa [previousPort, nextPort] using next)⟩

theorem previous_some_mem {g : Nat} {x : Port} (found : previousPort children g = some x) : x ∈ children := by
  unfold previousPort at found
  split at found
  · contradiction
  · exact List.mem_of_getElem? found

theorem next_some_mem {g : Nat} {x : Port} (found : nextPort children g = some x) : x ∈ children :=
  List.mem_of_getElem? found

theorem incident_some_mem {g : Nat} {x : Port} (found : Incident children g (some x)) : x ∈ children := by
  rcases found with h | h
  · exact previous_some_mem h.symm
  · exact next_some_mem h.symm

variable [DecidableEq Port]

/-- The other port of a corner already known to meet a specified port. -/
def otherPort (children : List Port) (gap : Nat) (axis : Option Port) : Option Port :=
  if previousPort children gap = axis then nextPort children gap else previousPort children gap

theorem ends_of_incident {g : Nat} {e : Option Port} (h : Incident children g e) :
    (previousPort children g = e ∧ nextPort children g = otherPort children g e) ∨
      (nextPort children g = e ∧ previousPort children g = otherPort children g e) := by
  by_cases before : previousPort children g = e
  · exact Or.inl ⟨before, by simp [otherPort, before]⟩
  · exact Or.inr ⟨(h.resolve_left (fun eq => before eq.symm)).symm, by simp [otherPort, before]⟩

theorem otherPort_incident (g : Nat) (e : Option Port) : Incident children g (otherPort children g e) := by
  unfold otherPort
  split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem otherPort_ne (nd : children.Nodup) (nonempty : 0 < children.length)
    {g : Nat} (bound : g ≤ children.length) {e : Option Port} (atG : Incident children g e) :
    otherPort children g e ≠ e := by
  intro same
  have different := distinct_ends_of_corner nd nonempty bound
  rcases ends_of_incident atG with ⟨left, right⟩ | ⟨right, left⟩
  · exact different (left.trans (right.trans same).symm)
  · exact different ((left.trans same).trans right.symm)

theorem otherPort_ne_of_gap_ne (nd : children.Nodup) (large : 1 < children.length)
    {g h : Nat} (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    {e : Option Port} (atG : Incident children g e) (atH : Incident children h e) (ne : g ≠ h) :
    otherPort children g e ≠ otherPort children h e := by
  intro same
  exact ne (gap_eq_of_two_incident_ports nd large gBound hBound (otherPort_ne nd (by omega) gBound atG).symm
    atG (otherPort_incident g e) atH (same.symm ▸ otherPort_incident h e))

theorem gap_eq_of_previous_flag_eq (nd : children.Nodup) {g h : Nat}
    (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    {e : Option Port} (atG : Incident children g e) (atH : Incident children h e)
    (same : decide (previousPort children g = e) = decide (previousPort children h = e)) : g = h := by
  by_cases before : previousPort children g = e
  · have beforeH : previousPort children h = e := by simpa [before, eq_comm] using same
    exact gap_eq_of_previous_eq nd gBound hBound (before.trans beforeH.symm)
  · have beforeH : ¬ previousPort children h = e := by simpa [before, eq_comm] using same
    exact gap_eq_of_next_eq nd gBound hBound
      ((atG.resolve_left (fun h => before h.symm)).symm.trans (atH.resolve_left (fun h => beforeH h.symm)))

theorem gap_eq_of_next_flag_eq (nd : children.Nodup) {g h : Nat}
    (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    {e : Option Port} (atG : Incident children g e) (atH : Incident children h e)
    (same : decide (nextPort children g = e) = decide (nextPort children h = e)) : g = h := by
  by_cases after : nextPort children g = e
  · have afterH : nextPort children h = e := by simpa [after, eq_comm] using same
    exact gap_eq_of_next_eq nd gBound hBound (after.trans afterH.symm)
  · have afterH : ¬ nextPort children h = e := by simpa [after, eq_comm] using same
    exact gap_eq_of_previous_eq nd gBound hBound
      ((atG.resolve_right (fun h => after h.symm)).symm.trans (atH.resolve_right (fun h => afterH h.symm)))

omit [DecidableEq Port] in
theorem separatesAngle_comm {side : Finset Port} {x y : Option Port} :
    SeparatesAngle side x y ↔ SeparatesAngle side y x := by
  unfold SeparatesAngle
  tauto

theorem crossesAt_iff_of_incident {side : Finset Port} {g : Nat} {e : Option Port}
    (incident : Incident children g e) :
    CrossesAt side children g ↔ SeparatesAngle side e (otherPort children g e) := by
  unfold CrossesAt
  rcases ends_of_incident incident with ⟨left, right⟩ | ⟨right, left⟩
  · rw [left, right]
  · rw [left, right, separatesAngle_comm]

end PortAngles
end Tanglegrams
