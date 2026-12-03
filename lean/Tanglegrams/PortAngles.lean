import Mathlib.Data.List.Nodup
import Mathlib.Data.Finset.Card

/-! Angles of the cyclic order obtained by putting the up port just before
the linear order of the child ports. -/

namespace Tanglegrams
namespace PortAngles

variable {Port : Type*} [DecidableEq Port]

/-- In the cyclic order, gap zero has the up port immediately before it. -/
def previousPort (children : List Port) (gap : Nat) : Option Port :=
  if gap = 0 then none else children[gap - 1]?

/-- The gap after the last child has the up port immediately after it. -/
def nextPort (children : List Port) (gap : Nat) : Option Port :=
  children[gap]?

def OnSide (side : Finset Port) : Option Port → Prop
  | none => False
  | some a => a ∈ side

def SeparatesAngle (side : Finset Port) (a b : Option Port) : Prop :=
  (OnSide side a ∧ ¬ OnSide side b) ∨ (¬ OnSide side a ∧ OnSide side b)

def CrossesAt (side : Finset Port) (children : List Port) (gap : Nat) : Prop :=
  SeparatesAngle side (previousPort children gap) (nextPort children gap)

def Incident (children : List Port) (gap : Nat) (port : Option Port) : Prop :=
  port = previousPort children gap ∨ port = nextPort children gap

omit [DecidableEq Port] in
/-- If the split accepts (a,e) but rejects (e,b), it separates a from e and b
in the three-port projection. -/
theorem separates_one_of_two_incident_angles {side : Finset Port} {a e b : Option Port}
    (hAE : SeparatesAngle side a e) (hEB : ¬ SeparatesAngle side e b) :
    (OnSide side a ∧ ¬ OnSide side e ∧ ¬ OnSide side b) ∨
      (¬ OnSide side a ∧ OnSide side e ∧ OnSide side b) := by
  classical
  rcases hAE with ⟨ha, he⟩ | ⟨ha, he⟩
  · exact Or.inl ⟨ha, he, fun hb => hEB (Or.inr ⟨he, hb⟩)⟩
  · refine Or.inr ⟨ha, he, ?_⟩
    by_contra hb
    exact hEB (Or.inl ⟨he, hb⟩)

private theorem indexed_inside_interval (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) (i : Nat) :
    OnSide mid.toFinset ((pre ++ (mid ++ post))[i]?) ↔
      pre.length ≤ i ∧ i < pre.length + mid.length := by
  obtain ⟨_, htail, hdPre⟩ := List.nodup_append.mp hn
  have hdPost := (List.nodup_append.mp htail).2.2
  by_cases hleft : i < pre.length
  · rw [List.getElem?_append_left hleft]
    have hnot : ¬ OnSide mid.toFinset pre[i]? := by
      cases ht : pre[i]? with
      | none => simp [OnSide]
      | some a =>
          intro ha
          exact hdPre a (List.mem_of_getElem? ht) a
            (List.mem_append_left _ (List.mem_toFinset.mp ha)) rfl
    simp [hnot, Nat.not_le.mpr hleft]
  · have hge := Nat.le_of_not_gt hleft
    rw [List.getElem?_append_right hge]
    by_cases hmid : i - pre.length < mid.length
    · rw [List.getElem?_append_left hmid, List.getElem?_eq_getElem hmid]
      have hlt : i < pre.length + mid.length := by omega
      simp [OnSide, List.getElem_mem, hge, hlt]
    · have hpost := Nat.le_of_not_gt hmid
      rw [List.getElem?_append_right hpost]
      have hnot : ¬ OnSide mid.toFinset post[i - pre.length - mid.length]? := by
        cases ht : post[i - pre.length - mid.length]? with
        | none => simp [OnSide]
        | some a =>
            intro ha
            exact hdPost a (List.mem_toFinset.mp ha) a (List.mem_of_getElem? ht) rfl
      have hright : ¬ i < pre.length + mid.length := by omega
      simp [hnot, hright]

/-- The two allowed angles are exactly the two ends of the interval. This
also covers a boundary adjacent to the up port. -/
theorem crossesAt_iff_boundaries (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) (hm : 0 < mid.length) (gap : Nat) :
    CrossesAt mid.toFinset (pre ++ (mid ++ post)) gap ↔
      gap = pre.length ∨ gap = pre.length + mid.length := by
  cases gap with
  | zero =>
      change (False ∧ ¬ OnSide mid.toFinset ((pre ++ (mid ++ post))[0]?)) ∨
        (¬ False ∧ OnSide mid.toFinset ((pre ++ (mid ++ post))[0]?)) ↔
          0 = pre.length ∨ 0 = pre.length + mid.length
      simp only [false_and, false_or, not_false_eq_true, true_and]
      rw [indexed_inside_interval pre mid post hn]
      omega
  | succ i =>
      simp only [CrossesAt, SeparatesAngle, previousPort, nextPort, Nat.succ_ne_zero, ite_false,
        Nat.succ_sub_one, indexed_inside_interval pre mid post hn]
      omega

private theorem previous_boundary_outside (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) :
    ¬ OnSide mid.toFinset (previousPort (pre ++ (mid ++ post)) pre.length) := by
  by_cases hz : pre.length = 0
  · simp [previousPort, hz, OnSide]
  · rw [previousPort, ite_eq_right hz, indexed_inside_interval pre mid post hn]
    omega

private theorem next_boundary_inside (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) (hm : 0 < mid.length) :
    OnSide mid.toFinset (nextPort (pre ++ (mid ++ post)) pre.length) := by
  rw [nextPort, indexed_inside_interval pre mid post hn]
  omega

private theorem previous_end_inside (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) (hm : 0 < mid.length) :
    OnSide mid.toFinset (previousPort (pre ++ (mid ++ post)) (pre.length + mid.length)) := by
  rw [previousPort, ite_eq_right (by omega), indexed_inside_interval pre mid post hn]
  omega

private theorem next_end_outside (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) :
    ¬ OnSide mid.toFinset (nextPort (pre ++ (mid ++ post)) (pre.length + mid.length)) := by
  rw [nextPort, indexed_inside_interval pre mid post hn]
  omega

/-- If both boundary angles meet one port, the interval or its cyclic
complement is a singleton. The complement includes the up port. -/
theorem singleton_or_complement_singleton_of_shared_port (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup) (hm : 0 < mid.length) {port : Option Port}
    (hfirst : Incident (pre ++ (mid ++ post)) pre.length port)
    (hlast : Incident (pre ++ (mid ++ post)) (pre.length + mid.length) port) :
    mid.length = 1 ∨ pre.length + post.length = 0 := by
  let children := pre ++ (mid ++ post)
  rcases hfirst with hl | hl <;> rcases hlast with hr | hr
  · have inside := previous_end_inside pre mid post hn hm
    exact (previous_boundary_outside pre mid post hn (hl ▸ (hr.symm ▸ inside))).elim
  · have eq : previousPort children pre.length = nextPort children (pre.length + mid.length) :=
      hl.symm.trans hr
    by_cases hpre : pre.length = 0
    · right
      by_cases hpost : post.length = 0
      · omega
      · have hb : pre.length + mid.length < children.length := by
          simp [children]
          omega
        rw [previousPort, ite_eq_left hpre, nextPort, List.getElem?_eq_getElem hb] at eq
        cases eq
    · have hlive : pre.length - 1 < children.length := by simp [children]; omega
      by_cases hpost : post.length = 0
      · have hlen : pre.length + mid.length = children.length := by simp [children, hpost]
        rw [previousPort, ite_eq_right hpre, nextPort, hlen, List.getElem?_eq_getElem hlive] at eq
        simp at eq
      · have hindex : pre.length - 1 = pre.length + mid.length :=
          hn.eq_of_getElem?_eq hlive (by simpa [previousPort, hpre, nextPort] using eq)
        omega
  · have hlive : pre.length < children.length := by simp [children]; omega
    have hindex : pre.length = pre.length + mid.length - 1 :=
      hn.eq_of_getElem?_eq hlive (by
        have heq : nextPort children pre.length =
            previousPort children (pre.length + mid.length) := hl.symm.trans hr
        rw [nextPort, previousPort, ite_eq_right (show pre.length + mid.length ≠ 0 by omega)] at heq
        exact heq)
    omega
  · have inside := next_boundary_inside pre mid post hn hm
    exact (next_end_outside pre mid post hn (hr ▸ (hl.symm ▸ inside))).elim

/-- A private interval of at least two child ports that omits a child port
cannot allow both angles incident to any one port. -/
theorem private_boundaries_disjoint (pre mid post : List Port)
    (hn : (pre ++ (mid ++ post)).Nodup)
    (hmid : 1 < mid.length) (houtside : 0 < pre.length + post.length)
    {port : Option Port} :
    ¬ (Incident (pre ++ (mid ++ post)) pre.length port ∧
      Incident (pre ++ (mid ++ post)) (pre.length + mid.length) port) := by
  rintro ⟨hfirst, hlast⟩
  have hs := singleton_or_complement_singleton_of_shared_port pre mid post hn
    (lt_trans Nat.zero_lt_one hmid) hfirst hlast
  omega

end PortAngles
end Tanglegrams
