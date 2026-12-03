import Tanglegrams.AttachmentPlacement

/-! Absolute gaps in a grafted frontier. Expanding one port into its leaf
block identifies the two ends of the parent slot with the two exterior
ends of the child expansion. -/

namespace Tanglegrams
namespace PortAngles

variable {Port Label : Type*}

/-- Convert a gap in a port order to a global gap, measured from the
start of that local expansion. -/
def absoluteGap (start : Nat) (children : List Port) (blocks : Port → List Label)
    (localGap : Nat) : Nat :=
  start + ((children.take localGap).flatMap blocks).length

@[simp] theorem absoluteGap_zero (start : Nat) (children : List Port)
    (blocks : Port → List Label) : absoluteGap start children blocks 0 = start := by
  simp [absoluteGap]

@[simp] theorem absoluteGap_length (start : Nat) (children : List Port)
    (blocks : Port → List Label) :
    absoluteGap start children blocks children.length = start + (children.flatMap blocks).length := by
  simp [absoluteGap]

theorem absoluteGap_at_append (start : Nat) (pre post : List Port)
    (blocks : Port → List Label) :
    absoluteGap start (pre ++ post) blocks pre.length = start + (pre.flatMap blocks).length := by
  rw [absoluteGap, List.take_append_length]

theorem absoluteGap_after_interval (start : Nat) (pre mid post : List Port)
    (blocks : Port → List Label) :
    absoluteGap start (pre ++ (mid ++ post)) blocks (pre.length + mid.length) =
      start + (pre.flatMap blocks).length + (mid.flatMap blocks).length := by
  rw [← List.append_assoc, ← List.length_append, absoluteGap_at_append,
    List.flatMap_append, List.length_append, Nat.add_assoc]

/-- A Boolean selects the lower or the upper boundary of a block. -/
def sideIndex (side : Bool) (start width : Nat) : Nat :=
  if side then start + width else start

/-- A parent corner incident to a given child port is at one of the two
absolute boundaries of that child's leaf block. -/
theorem absoluteGap_at_parent_port (start : Nat) (pre post : List Port)
    (port : Port) (blocks : Port → List Label) (side : Bool) :
    absoluteGap start (pre ++ port :: post) blocks (sideIndex side pre.length 1) =
      sideIndex side (start + (pre.flatMap blocks).length) (blocks port).length := by
  cases side
  · simp [sideIndex, absoluteGap_at_append]
  · simpa [sideIndex] using absoluteGap_after_interval start pre [port] post blocks

/-- The exterior angles of the child project to the same parent-slot
boundaries, where the parent must use the same side of the slot. -/
theorem parent_child_same_absolute_gap_iff
    {ChildPort : Type*} (start : Nat) (pre post : List Port) (port : Port)
    (blocks : Port → List Label) (children : List ChildPort)
    (childBlocks : ChildPort → List Label)
    (hgraft : children.flatMap childBlocks = blocks port) (hwidth : 0 < (blocks port).length)
    (parentSide childSide : Bool) :
    absoluteGap start (pre ++ port :: post) blocks (sideIndex parentSide pre.length 1) =
        absoluteGap (start + (pre.flatMap blocks).length) children childBlocks
          (sideIndex childSide 0 children.length) ↔ parentSide = childSide := by
  rw [absoluteGap_at_parent_port]
  have htrue : sideIndex true 0 children.length = children.length := by simp [sideIndex]
  cases parentSide <;> cases childSide
  · rw [show sideIndex false 0 children.length = 0 by rfl, absoluteGap_zero]
    simp [sideIndex]
  · rw [htrue, absoluteGap_length, hgraft]
    change (start + (pre.flatMap blocks).length =
      start + (pre.flatMap blocks).length + (blocks port).length) ↔ false = true
    constructor
    · exact fun heq => (Nat.ne_of_lt (Nat.lt_add_of_pos_right hwidth) heq).elim
    · intro heq
      cases heq
  · rw [show sideIndex false 0 children.length = 0 by rfl, absoluteGap_zero]
    change (start + (pre.flatMap blocks).length + (blocks port).length =
      start + (pre.flatMap blocks).length) ↔ true = false
    constructor
    · exact fun heq => (Nat.ne_of_lt (Nat.lt_add_of_pos_right hwidth) heq.symm).elim
    · intro heq
      cases heq
  · rw [htrue, absoluteGap_length, hgraft]
    simp [sideIndex]

variable [DecidableEq Label]

/-- When a private interval is expanded by whole leaf blocks, the two real
angles of the expanded clade have the two computed absolute gap indices. -/
theorem crossesAt_graft_iff_absolute_boundaries
    (outerLeft outerRight : List Label) (pre mid post : List Port)
    (blocks : Port → List Label)
    (hn : (outerLeft ++ ((pre ++ (mid ++ post)).flatMap blocks ++ outerRight)).Nodup)
    (hmid : 0 < (mid.flatMap blocks).length) (gap : Nat) :
    CrossesAt (mid.flatMap blocks).toFinset
        (outerLeft ++ ((pre ++ (mid ++ post)).flatMap blocks ++ outerRight)) gap ↔
      gap = absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks pre.length ∨
      gap = absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks
        (pre.length + mid.length) := by
  have hOrder : outerLeft ++ ((pre ++ (mid ++ post)).flatMap blocks ++ outerRight) =
      (outerLeft ++ pre.flatMap blocks) ++ (mid.flatMap blocks ++ (post.flatMap blocks ++ outerRight)) := by
    simp [List.append_assoc]
  have hleft := absoluteGap_at_append outerLeft.length pre (mid ++ post) blocks
  have hright := absoluteGap_after_interval outerLeft.length pre mid post blocks
  rw [hOrder, hleft, hright]
  have hCross := crossesAt_iff_boundaries (outerLeft ++ pre.flatMap blocks)
    (mid.flatMap blocks) (post.flatMap blocks ++ outerRight) (hOrder ▸ hn) hmid gap
  simpa only [List.length_append] using hCross

end PortAngles

namespace ProtectedTree

/-- In an actual annotated tree, when the protected cluster is produced by
grafting the middle local ports, the computed absolute gaps are exactly the
two entries returned by `gapBounds`. -/
theorem gapBounds_eq_absolute_ports {tree : ProtectedTree} {path : AttachmentAddress}
    {bush cluster : PlaneTree} (found : tree.attachmentAt path = some (bush, cluster))
    (branches : AttachmentAddress → Bool) {bounds : Nat × Nat}
    (hBounds : tree.gapBounds branches path = some bounds)
    (hn : (tree.protectedOrder branches).Nodup)
    (outerLeft outerRight pre mid post : List Nat) (blocks : Nat → List Nat)
    (hOrder : tree.protectedOrder branches =
      outerLeft ++ ((pre ++ (mid ++ post)).flatMap blocks ++ outerRight))
    (hLabels : (mid.flatMap blocks).toFinset = cluster.leafLabels) :
    bounds = (PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks pre.length,
      PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks
        (pre.length + mid.length)) := by
  let lo := PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks pre.length
  let hi := PortAngles.absoluteGap outerLeft.length (pre ++ (mid ++ post)) blocks
    (pre.length + mid.length)
  have hmid : 0 < (mid.flatMap blocks).length := by
    obtain ⟨a, ha⟩ := cluster.leafLabels_nonempty
    rw [← hLabels] at ha
    apply List.length_pos_iff.mpr
    intro he
    simp [he] at ha
  have hcalc (gap : Nat) :
      PortAngles.CrossesAt cluster.leafLabels (tree.protectedOrder branches) gap ↔
        gap = lo ∨ gap = hi := by
    rw [hOrder, ← hLabels]
    exact PortAngles.crossesAt_graft_iff_absolute_boundaries outerLeft outerRight pre mid post
      blocks (hOrder ▸ hn) hmid gap
  have hreal (gap : Nat) :=
    crossesAt_iff_gapBounds found branches hBounds hn gap
  have hstrict : lo < hi := by
    dsimp [lo, hi]
    rw [PortAngles.absoluteGap_at_append, PortAngles.absoluteGap_after_interval]
    omega
  have hBoundsStrict : bounds.1 < bounds.2 := by
    obtain ⟨prior, middle, _, _, hperm, rfl⟩ := cluster_at_gap_bounds found branches hBounds
    have hlen : 0 < middle.length := by
      rw [hperm.length_eq]
      exact List.length_pos_iff.mpr cluster.leafOrder_nonempty
    change prior.length < prior.length + middle.length
    omega
  have hfirst := (hcalc bounds.1).mp ((hreal bounds.1).mpr (Or.inl rfl))
  have hsecond := (hcalc bounds.2).mp ((hreal bounds.2).mpr (Or.inr rfl))
  change bounds = (lo, hi)
  exact Prod.ext (by change bounds.1 = lo; omega) (by change bounds.2 = hi; omega)

end ProtectedTree

namespace Tanglegram

/-- The expanded labels of a projected port order are exactly the union of
the whole child clades indicated by that order. -/
theorem labels_of_expanded_port_order {T : Tanglegram} {C : Finset Nat}
    (ports : List Nat) (orders : Nat → List Nat)
    (hsub : ports.toFinset ⊆ T.localPorts C)
    (hlabels : ∀ B ∈ T.localChildren C, (orders (portRepresentative B)).toFinset = B) :
    (ports.flatMap orders).toFinset = T.expandPorts C ports.toFinset := by
  classical
  ext a
  constructor
  · intro hm
    obtain ⟨p, hp, ha⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hm)
    obtain ⟨B, hB, heq⟩ := Finset.mem_image.mp (hsub (List.mem_toFinset.mpr hp))
    have haB : a ∈ B := by
      rw [← hlabels B hB, heq]
      exact List.mem_toFinset.mpr ha
    apply Finset.mem_biUnion.mpr
    exact ⟨B, Finset.mem_filter.mpr ⟨hB, heq.symm ▸ List.mem_toFinset.mpr hp⟩, haB⟩
  · intro hm
    obtain ⟨B, hB, haB⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hChild, hPort⟩ := Finset.mem_filter.mp hB
    refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_)
    refine ⟨portRepresentative B, List.mem_toFinset.mp hPort, List.mem_toFinset.mp ?_⟩
    rw [hlabels B hChild]
    exact haB

end Tanglegram
end Tanglegrams
