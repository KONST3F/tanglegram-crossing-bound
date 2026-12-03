import Tanglegrams.CoherentRouteData

namespace Tanglegrams

namespace PortAngles

private theorem previous_ne_next_at_port {order : List Nat} (nodup : order.Nodup)
    {gap port : Nat} (bound : gap ≤ order.length)
    (before : previousPort order gap = some port) (after : nextPort order gap = some port) : False := by
  have pos : gap ≠ 0 := by
    intro zero
    simp [previousPort, zero] at before
  have index : gap - 1 < order.length := by omega
  have same := nodup.eq_of_getElem?_eq index
    (by simpa only [previousPort, nextPort, ite_eq_right pos] using before.trans after.symm)
  omega

private theorem previous_none {order : List Nat} {gap : Nat} (bound : gap ≤ order.length)
    (h : previousPort order gap = none) : gap = 0 := by
  by_contra pos
  have index : gap - 1 < order.length := by omega
  simp [previousPort, pos, List.getElem?_eq_getElem index] at h

private theorem next_none {order : List Nat} {gap : Nat} (bound : gap ≤ order.length)
    (h : nextPort order gap = none) : gap = order.length := by
  by_contra different
  have index : gap < order.length := by omega
  simp [nextPort, List.getElem?_eq_getElem index] at h

private theorem previous_ne_next_at_up {order : List Nat} (nonempty : 0 < order.length)
    {gap : Nat} (bound : gap ≤ order.length)
    (before : previousPort order gap = none) (after : nextPort order gap = none) : False := by
  have first := previous_none bound before
  have last := next_none bound after
  omega

theorem downSide_reverse {order : List Nat} (nodup : order.Nodup) {gap port : Nat}
    (bound : gap ≤ order.length) (hit : Incident order gap (some port)) :
    downSide order.reverse (order.length - gap) port = (downSide order gap port ^^ true) := by
  unfold downSide
  rw [previousPort_reverse bound]
  rcases hit with before | after
  · have noAfter : nextPort order gap ≠ some port := previous_ne_next_at_port nodup bound before.symm
    simp [before.symm, noAfter]
  · have noBefore : previousPort order gap ≠ some port :=
      fun h => previous_ne_next_at_port nodup bound h after.symm
    simp [after.symm, noBefore]

theorem upSide_reverse {order : List Nat} (nonempty : 0 < order.length) {gap : Nat}
    (bound : gap ≤ order.length) (hit : Incident order gap none) :
    upSide order.reverse (order.length - gap) = (upSide order gap ^^ true) := by
  unfold upSide
  rw [nextPort_reverse bound]
  rcases hit with before | after
  · have noAfter : nextPort order gap ≠ none := previous_ne_next_at_up nonempty bound before.symm
    simp [before.symm, noAfter]
  · have noBefore : previousPort order gap ≠ none :=
      fun h => previous_ne_next_at_up nonempty bound h after.symm
    simp [after.symm, noBefore]

theorem gap_eq_downSide {pre post : List Nat} {port gap : Nat}
    (nodup : (pre ++ port :: post).Nodup) (bound : gap ≤ (pre ++ port :: post).length)
    (hit : Incident (pre ++ port :: post) gap (some port)) :
    gap = sideIndex (downSide (pre ++ port :: post) gap port) pre.length 1 := by
  have index : pre.length < (pre ++ port :: post).length := by simp
  have entry : (pre ++ port :: post)[pre.length]? = some port := by simp
  rcases hit with before | after
  · have pos : gap ≠ 0 := by
      intro zero
      simp [previousPort, zero] at before
    have same := nodup.eq_of_getElem?_eq index
      (by simpa only [previousPort, ite_eq_right pos] using entry.trans before)
    simpa [downSide, before.symm, sideIndex] using (show gap = pre.length + 1 from by omega)
  · have same := nodup.eq_of_getElem?_eq index (by simpa only [nextPort] using entry.trans after)
    have noBefore : previousPort (pre ++ port :: post) gap ≠ some port :=
      fun h => previous_ne_next_at_port nodup bound h after.symm
    simpa [downSide, noBefore, sideIndex] using same.symm

theorem gap_eq_upSide {order : List Nat} {gap : Nat}
    (nonempty : 0 < order.length) (bound : gap ≤ order.length) (hit : Incident order gap none) :
    gap = sideIndex (upSide order gap) 0 order.length := by
  rcases hit with before | after
  · have noAfter : nextPort order gap ≠ none := previous_ne_next_at_up nonempty bound before.symm
    simpa [upSide, noAfter, sideIndex] using previous_none bound before.symm
  · simpa [upSide, after.symm, sideIndex] using next_none bound after.symm

end PortAngles

namespace Tanglegram

variable (S : Tanglegram)

theorem local_order_nodup (selected : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders selected) (C : S.CommonClade) (large : 1 < C.val.card) :
    (selected C.val).Nodup :=
  PlaneTree.nodup_of_mem_restrictedFrontiers S.leftNodup (valid C.val C.property large).1

theorem local_order_nonempty (selected : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders selected) (C : S.CommonClade) (large : 1 < C.val.card) :
    0 < (selected C.val).length := by
  apply List.length_pos_iff.mpr
  intro empty
  have leaves := S.assembledOrder_labels selected valid C.property
  rw [S.assembledOrder_eq_flatMap selected large, empty, List.flatMap_nil, List.toFinset_nil] at leaves
  exact (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp C.property).1).ne_empty leaves.symm

/-- At a parent corner the side of the child slot determines the actual gap. -/
theorem absoluteGap_downSide (selected : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders selected) (C D : S.CommonClade) (large : 1 < C.val.card)
    (child : D.val ∈ S.localChildren C.val) {gap : Nat}
    (bound : gap ≤ (selected C.val).length)
    (hit : PortAngles.Incident (selected C.val) gap (some (portRepresentative D.val))) :
    PortAngles.absoluteGap (S.assembledOffset selected C.val) (selected C.val)
      (S.wordAtPort C.val (fun E => S.assembledOrder selected E.val)) gap =
    PortAngles.sideIndex (PortAngles.downSide (selected C.val) gap (portRepresentative D.val))
      (S.assembledOffset selected D.val) (S.assembledOrder selected D.val).length := by
  let words : S.LocalChild C.val → List Nat := fun E => S.assembledOrder selected E.val
  let blocks := S.wordAtPort C.val words
  let port := portRepresentative D.val
  let side := PortAngles.downSide (selected C.val) gap port
  obtain ⟨pre, post, order, offset⟩ := S.assembledOffset_child selected valid C.property large child
  have nd := S.local_order_nodup selected valid C large
  have index : gap = PortAngles.sideIndex side pre.length 1 := by
    dsimp [side, port]
    rw [order] at nd bound hit ⊢
    exact PortAngles.gap_eq_downSide nd bound hit
  have block : blocks port = S.assembledOrder selected D.val :=
    S.wordAtPort_representative words ⟨D.val, child⟩
  change PortAngles.absoluteGap (S.assembledOffset selected C.val) (selected C.val) blocks gap =
    PortAngles.sideIndex side (S.assembledOffset selected D.val) (S.assembledOrder selected D.val).length
  calc
    _ = PortAngles.absoluteGap (S.assembledOffset selected C.val) (pre ++ port :: post) blocks
          (PortAngles.sideIndex side pre.length 1) := by rw [← index, ← order]
    _ = PortAngles.sideIndex side (S.assembledOffset selected C.val + (pre.flatMap blocks).length)
          (blocks port).length := PortAngles.absoluteGap_at_parent_port _ _ _ _ _ _
    _ = _ := by rw [← offset, block]

/-- At an exterior child corner the gap is the same side of its own block. -/
theorem absoluteGap_upSide (selected : Finset Nat → List Nat)
    (valid : S.ValidLocalOrders selected) (C : S.CommonClade) (large : 1 < C.val.card)
    {gap : Nat} (bound : gap ≤ (selected C.val).length)
    (hit : PortAngles.Incident (selected C.val) gap none) :
    PortAngles.absoluteGap (S.assembledOffset selected C.val) (selected C.val)
      (S.wordAtPort C.val (fun E => S.assembledOrder selected E.val)) gap =
    PortAngles.sideIndex (PortAngles.upSide (selected C.val) gap)
      (S.assembledOffset selected C.val) (S.assembledOrder selected C.val).length := by
  have index := PortAngles.gap_eq_upSide (S.local_order_nonempty selected valid C large) bound hit
  generalize eq : PortAngles.upSide (selected C.val) gap = side at index ⊢
  cases side
  · rw [show gap = 0 by simpa [PortAngles.sideIndex] using index]
    simp [PortAngles.sideIndex]
  · rw [show gap = (selected C.val).length by simpa [PortAngles.sideIndex] using index,
      PortAngles.absoluteGap_length, S.assembledOrder_eq_flatMap selected large]
    simp [PortAngles.sideIndex]

end Tanglegram
end Tanglegrams
