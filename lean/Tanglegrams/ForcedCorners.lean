import Tanglegrams.AttachmentPlacement

namespace Tanglegrams

namespace PortAngles

variable {Port : Type} {children : List Port}

theorem previous_none_iff {g : Nat} (bound : g ≤ children.length) :
    previousPort children g = none ↔ g = 0 := by
  by_cases zero : g = 0
  · simp [previousPort, zero]
  · have index : g - 1 < children.length := by omega
    simp [previousPort, zero, List.getElem?_eq_getElem index]

theorem next_none_iff {g : Nat} (bound : g ≤ children.length) :
    nextPort children g = none ↔ g = children.length := by
  by_cases last : g = children.length
  · simp [nextPort, last]
  · have index : g < children.length := by omega
    simp [nextPort, last, List.getElem?_eq_getElem index]

theorem gap_eq_of_previous_eq (nd : children.Nodup) {g h : Nat}
    (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    (eq : previousPort children g = previousPort children h) : g = h := by
  by_cases zero : g = 0
  · exact zero.trans ((previous_none_iff hBound).mp (eq.symm.trans ((previous_none_iff gBound).mpr zero))).symm
  · have nzero : h ≠ 0 := fun hh => zero ((previous_none_iff gBound).mp (eq.trans ((previous_none_iff hBound).mpr hh)))
    have same := nd.eq_of_getElem?_eq (show g - 1 < children.length by omega)
      (by simpa only [previousPort, ite_eq_right zero, ite_eq_right nzero] using eq)
    omega

private theorem no_reversed_angles (nd : children.Nodup) (large : 1 < children.length)
    {g h : Nat} (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    (first : previousPort children g = nextPort children h)
    (second : nextPort children g = previousPort children h) : False := by
  have zeroImpossible {a b : Nat} (ha : a ≤ children.length) (hb : b ≤ children.length)
      (zero : a = 0) (first : previousPort children a = nextPort children b)
      (second : nextPort children a = previousPort children b) : False := by
    have last := (next_none_iff hb).mp (first.symm.trans ((previous_none_iff ha).mpr zero))
    have positive : b ≠ 0 := by omega
    have same := nd.eq_of_getElem?_eq (show 0 < children.length by omega)
      (by simpa only [zero, nextPort, previousPort, ite_eq_right positive] using second)
    omega
  by_cases zeroG : g = 0
  · exact zeroImpossible gBound hBound zeroG first second
  by_cases zeroH : h = 0
  · exact zeroImpossible hBound gBound zeroH second.symm first.symm
  have l := nd.eq_of_getElem?_eq (show g - 1 < children.length by omega)
    (by simpa only [previousPort, nextPort, ite_eq_right zeroG] using first)
  have r := nd.eq_of_getElem?_eq (show h - 1 < children.length by omega)
    (by simpa only [previousPort, nextPort, ite_eq_right zeroH] using second.symm)
  omega

/-- Two distinct occupied directions determine a unique corner in a cyclic
order with at least three ports, counting the up port. -/
theorem gap_eq_of_two_incident_ports (nd : children.Nodup) (large : 1 < children.length)
    {g h : Nat} (gBound : g ≤ children.length) (hBound : h ≤ children.length)
    {a b : Option Port} (distinct : a ≠ b)
    (ag : Incident children g a) (bg : Incident children g b)
    (ah : Incident children h a) (bh : Incident children h b) : g = h := by
  have order : previousPort children g = previousPort children h ∨
      (previousPort children g = nextPort children h ∧ nextPort children g = previousPort children h) := by
    unfold Incident at ag bg ah bh
    grind
  rcases order with eq | ⟨first, second⟩
  · exact gap_eq_of_previous_eq nd gBound hBound eq
  · exact (no_reversed_angles nd large gBound hBound first second).elim

theorem previousPort_reverse {g : Nat} (bound : g ≤ children.length) :
    previousPort children.reverse (children.length - g) = nextPort children g := by
  by_cases last : g = children.length
  · have hm := (next_none_iff bound).mpr last
    rw [show children.length - g = 0 by omega, previousPort, ite_eq_left rfl]
    exact hm.symm
  · have positive : children.length - g ≠ 0 := by omega
    rw [previousPort, ite_eq_right positive, nextPort]
    exact List.getElem?_reverse' (by omega)

theorem nextPort_reverse {g : Nat} (bound : g ≤ children.length) :
    nextPort children.reverse (children.length - g) = previousPort children g := by
  have h : children.length - g ≤ children.reverse.length := by simp
  have eq := previousPort_reverse (children := children.reverse) h
  rw [List.reverse_reverse, List.length_reverse, show children.length - (children.length - g) = g by omega] at eq
  exact eq.symm

/-- Reflecting the chosen local frontier preserves the unordered corner. -/
theorem incident_reverse_iff {g : Nat} (bound : g ≤ children.length) (p : Option Port) :
    Incident children.reverse (children.length - g) p ↔ Incident children g p := by
  simp only [Incident, previousPort_reverse bound, nextPort_reverse bound, or_comm]

theorem crossesAt_reverse_iff {g : Nat} (bound : g ≤ children.length)
    (split : Finset Port) :
    CrossesAt split children.reverse (children.length - g) ↔ CrossesAt split children g := by
  simp only [CrossesAt, previousPort_reverse bound, nextPort_reverse bound, SeparatesAngle]
  tauto

end PortAngles

namespace Tanglegram

/-- At an endpoint on a private split, the one occupied direction selects
at most one of the two allowed local corners. -/
theorem private_local_angle_unique {T : Tanglegram} {t q : PlaneTree} {D : Finset Nat}
    (hside : t = T.left ∨ t = T.right) (hD : D ∈ t.clades)
    (hprivate : D ∉ T.commonClades) (cover : T.CommonCover D)
    (hpr : t.prune (T.localPorts cover.clade.val) = some q)
    {order : List Nat} (ho : order ∈ q.frontiers) {g h : Nat} {port : Option Nat}
    (allowsG : PortAngles.CrossesAt (D ∩ T.localPorts cover.clade.val) order g)
    (allowsH : PortAngles.CrossesAt (D ∩ T.localPorts cover.clade.val) order h)
    (atG : PortAngles.Incident order g port) (atH : PortAngles.Incident order h port) : g = h := by
  obtain ⟨lo, hi, _, _, allowed, disjoint⟩ := private_local_angles hside hD hprivate cover hpr ho
  rcases (allowed g).mp allowsG with rfl | rfl <;> rcases (allowed h).mp allowsH with rfl | rfl
  · rfl
  · exact (disjoint port ⟨atG, atH⟩).elim
  · exact (disjoint port ⟨atH, atG⟩).elim
  · rfl

end Tanglegram
end Tanglegrams
