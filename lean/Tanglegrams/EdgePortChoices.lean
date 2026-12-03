import Tanglegrams.CornerWitnesses
import Tanglegrams.ComponentAngles

namespace Tanglegrams

namespace Tanglegram

/-- The two other ports at each end of one full common edge. -/
structure EdgePortChoices (S : Tanglegram) (C D : S.CommonClade)
    (child : D.val ∈ S.localChildren C.val) where
  parentA : S.LocalPort C
  parentB : S.LocalPort C
  childA : S.LocalPort D
  childB : S.LocalPort D
  parentA_ne : parentA ≠ .child D child
  parentB_ne : parentB ≠ .child D child
  childA_ne : childA ≠ .up
  childB_ne : childB ≠ .up
  differentParent : parentA ≠ parentB
  differentChild : childA ≠ childB

namespace EdgePortChoices

variable {S : Tanglegram} {C D : S.CommonClade} {child : D.val ∈ S.localChildren C.val}
  (ports : S.EdgePortChoices C D child)

theorem parentA_outside : ¬ PortAngles.OnSide D.val ports.parentA.terminal :=
  LocalPort.child_up_contains_parent_terminal child ports.parentA ports.parentA_ne

theorem parentB_outside : ¬ PortAngles.OnSide D.val ports.parentB.terminal :=
  LocalPort.child_up_contains_parent_terminal child ports.parentB ports.parentB_ne

theorem childA_inside : PortAngles.OnSide D.val ports.childA.terminal :=
  LocalPort.childPort_contains child ports.childA ports.childA_ne

theorem childB_inside : PortAngles.OnSide D.val ports.childB.terminal :=
  LocalPort.childPort_contains child ports.childB ports.childB_ne

noncomputable def parentFirst : FourPort.Representatives where
  a := ports.parentA.terminal
  b := ports.parentB.terminal
  c := ports.childA.terminal
  d := ports.childB.terminal
  ab := fun eq => ports.differentParent (LocalPort.terminal_injective eq)
  ac := fun eq => ports.parentA_outside (eq.symm ▸ ports.childA_inside)
  ad := fun eq => ports.parentA_outside (eq.symm ▸ ports.childB_inside)
  bc := fun eq => ports.parentB_outside (eq.symm ▸ ports.childA_inside)
  bd := fun eq => ports.parentB_outside (eq.symm ▸ ports.childB_inside)
  cd := fun eq => ports.differentChild (LocalPort.terminal_injective eq)

noncomputable def childFirst : FourPort.Representatives where
  a := ports.childA.terminal
  b := ports.childB.terminal
  c := ports.parentA.terminal
  d := ports.parentB.terminal
  ab := ports.parentFirst.cd
  ac := ports.parentFirst.ac.symm
  ad := ports.parentFirst.bc.symm
  bc := ports.parentFirst.ad.symm
  bd := ports.parentFirst.bd.symm
  cd := ports.parentFirst.ab

theorem childFirst_same_ports : ports.childFirst.ports = ports.parentFirst.ports := by
  ext x
  simp only [childFirst, parentFirst, FourPort.Representatives.ports, Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem parentFirst_in_labels (a : Nat) (member : some a ∈ ports.parentFirst.ports) : a ∈ S.labels := by
  change some a ∈ {ports.parentA.terminal, ports.parentB.terminal, ports.childA.terminal, ports.childB.terminal} at member
  simp only [Finset.mem_insert, Finset.mem_singleton] at member
  rcases member with h | h | h | h
  · exact ports.parentA.terminal_some_in_labels h.symm
  · exact ports.parentB.terminal_some_in_labels h.symm
  · exact ports.childA.terminal_some_in_labels h.symm
  · exact ports.childB.terminal_some_in_labels h.symm

theorem parentFirst_stem : D.val.image some ∩ ports.parentFirst.ports = {ports.parentFirst.c, ports.parentFirst.d} := by
  ext x
  simp only [parentFirst, FourPort.Representatives.ports, Finset.mem_inter, Finset.mem_insert,
    Finset.mem_singleton, PortAngles.mem_terminal_image]
  constructor
  · rintro ⟨hit, rfl | rfl | rfl | rfl⟩
    · exact (ports.parentA_outside hit).elim
    · exact (ports.parentB_outside hit).elim
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨ports.childA_inside, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact ⟨ports.childB_inside, Or.inr (Or.inr (Or.inr rfl))⟩

theorem childFirst_stem : ports.childFirst.ports \ D.val.image some = {ports.childFirst.c, ports.childFirst.d} := by
  rw [ports.childFirst_same_ports]
  ext x
  simp only [parentFirst, childFirst, FourPort.Representatives.ports, Finset.mem_sdiff, Finset.mem_insert,
    Finset.mem_singleton, PortAngles.mem_terminal_image]
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl, no⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact (no ports.childA_inside).elim
    · exact (no ports.childB_inside).elim
  · rintro (rfl | rfl)
    · exact ⟨Or.inl rfl, ports.parentA_outside⟩
    · exact ⟨Or.inr (Or.inl rfl), ports.parentB_outside⟩

end EdgePortChoices

/-- Two distinct corners incident to one port have distinct other ports. -/
theorem exists_other_corner_ports (S : Tanglegram) (reference : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders reference) (C : S.CommonClade) (axis : S.LocalPort C)
    (large : 1 < C.val.card) {g h : Nat}
    (gBound : g ≤ (reference C.val).length) (hBound : h ≤ (reference C.val).length)
    (gHit : PortAngles.Incident (reference C.val) g axis.terminal)
    (hHit : PortAngles.Incident (reference C.val) h axis.terminal) (different : g ≠ h) :
    ∃ p q : S.LocalPort C,
      p.terminal = PortAngles.otherPort (reference C.val) g axis.terminal ∧
      q.terminal = PortAngles.otherPort (reference C.val) h axis.terminal ∧
      p ≠ axis ∧ q ≠ axis ∧ p ≠ q := by
  have localLabels := S.selected_local_labels valid C large
  have childCount := S.selected_local_length valid C large
  have nonempty : 0 < (reference C.val).length := lt_trans Nat.zero_lt_one childCount
  have nodup := PlaneTree.nodup_of_mem_restrictedFrontiers S.leftNodup (valid _ C.property large).1
  have realize (gap : Nat) : ∃ p : S.LocalPort C,
      p.terminal = PortAngles.otherPort (reference C.val) gap axis.terminal := by
    apply LocalPort.exists_of_label_on_port
    intro x terminal
    rw [← localLabels, List.mem_toFinset]
    exact PortAngles.incident_some_mem
      (terminal ▸ PortAngles.otherPort_incident gap axis.terminal)
  obtain ⟨p, hp⟩ := realize g
  obtain ⟨q, hq⟩ := realize h
  refine ⟨p, q, hp, hq, ?_, ?_, ?_⟩
  · intro eq
    exact PortAngles.otherPort_ne nodup nonempty gBound gHit
      (hp.symm.trans (congrArg LocalPort.terminal eq))
  · intro eq
    exact PortAngles.otherPort_ne nodup nonempty hBound hHit
      (hq.symm.trans (congrArg LocalPort.terminal eq))
  · intro eq
    exact PortAngles.otherPort_ne_of_gap_ne nodup childCount gBound hBound gHit hHit different
      (hp.symm.trans ((congrArg LocalPort.terminal eq).trans hq))

end Tanglegram
end Tanglegrams
