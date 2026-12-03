import Tanglegrams.SplitDirections

namespace Tanglegrams

namespace Tanglegram

/-- A port at a common clade is its outside direction or one immediate child. -/
inductive LocalPort (S : Tanglegram) (C : S.CommonClade) where
  | up
  | child (D : S.CommonClade) (immediate : D.val ∈ S.localChildren C.val)

namespace LocalPort

variable {S : Tanglegram} {C : S.CommonClade}

/-- The virtual root represents the outside direction. A fixed leaf
represents each child direction. -/
noncomputable def terminal : S.LocalPort C → Option Nat
  | .up => none
  | .child D _ => some (Tanglegram.portRepresentative D.val)

def midpoint : S.LocalPort C → S.SplitPosition
  | .up => S.lowerMidpoint C
  | .child D _ => S.lowerMidpoint D

/-- A cyclic terminal belongs to the branch of the indicated port. -/
def Contains : S.LocalPort C → Option Nat → Prop
  | .up, a => ¬ PortAngles.OnSide C.val a
  | .child D _, a => PortAngles.OnSide D.val a

/-- Which attachment clusters occur in the direction of a port. -/
def AttachmentWithin : S.LocalPort C → Finset Nat → Prop
  | .up, D => Disjoint D C.val ∨ C.val ⊆ D
  | .child E _, D => D ⊆ E.val

theorem terminal_injective : Function.Injective (terminal : S.LocalPort C → Option Nat) := by
  intro p q eq
  cases p with
  | up => cases q <;> first | rfl | cases eq
  | child D immediate =>
    cases q with
    | up => cases eq
    | child E immediate' =>
      have he : D = E := Subtype.ext (localPort_representatives_injective immediate immediate'
        (Option.some.inj eq))
      subst E
      rfl

private theorem lowerMidpoint_injective (S : Tanglegram) : Function.Injective S.lowerMidpoint := by
  intro D E he
  exact Option.some.inj (congrArg Subtype.val (Sum.inr.inj he))

theorem midpoint_injective : Function.Injective (midpoint : S.LocalPort C → S.SplitPosition) := by
  intro p q eq
  cases p with
  | up =>
    cases q with
    | up => rfl
    | child D immediate =>
      have same := lowerMidpoint_injective S eq
      exact ((mem_localChildren.mp immediate).2.1.ne (congrArg Subtype.val same.symm)).elim
  | child D immediate =>
    cases q with
    | up =>
      have same := lowerMidpoint_injective S eq
      exact ((mem_localChildren.mp immediate).2.1.ne (congrArg Subtype.val same)).elim
    | child E immediate' =>
      have same := lowerMidpoint_injective S eq
      subst E
      rfl

theorem midpoint_adj (p : S.LocalPort C) : S.subdividedSplitGraph.Adj (.inl (some C)) p.midpoint := by
  classical
  cases p with
  | up =>
    apply Or.inr
    exact ⟨by simp [ParentTree.subdivide, ParentTree.withOuterRoot], by
      simp [midpoint, ParentTree.subdivide, ParentTree.withOuterRoot, lowerMidpoint]⟩
  | child D hD =>
    apply Or.inl
    exact ⟨by simp [midpoint, lowerMidpoint, ParentTree.subdivide], S.lower_branch_barrier C D hD⟩

theorem at_own_terminal (p : S.LocalPort C) : S.PortAt C p.midpoint p.terminal := by
  cases p with
  | up => rfl
  | child D immediate => exact ⟨D, immediate, rfl, rfl⟩

theorem terminal_contains (p : S.LocalPort C) : p.Contains p.terminal := by
  cases p with
  | up => simp [Contains, terminal, PortAngles.OnSide]
  | child D hd => exact portRepresentative_mem_of_localChild hd

theorem terminal_some_in_labels (p : S.LocalPort C) {a : Nat} (h : p.terminal = some a) : a ∈ S.labels := by
  cases p with
  | up => cases h
  | child D immediate =>
    have eq := Option.some.inj h
    rw [← eq]
    exact S.clade_subset_root D (portRepresentative_mem_of_localChild immediate)

theorem terminal_some_mem_ports (p : S.LocalPort C) {a : Nat} (h : p.terminal = some a) :
    a ∈ S.localPorts C.val := by
  cases p with
  | up => cases h
  | child D immediate =>
    have eq := Option.some.inj h
    rw [← eq]
    exact Finset.mem_image_of_mem _ immediate

theorem exists_of_label_on_port {a : Option Nat} (valid : ∀ x, a = some x → x ∈ S.localPorts C.val) :
    ∃ p : S.LocalPort C, p.terminal = a := by
  cases a with
  | none => exact ⟨.up, rfl⟩
  | some a =>
    obtain ⟨D, child, rfl⟩ := Finset.mem_image.mp (valid a rfl)
    exact ⟨.child ⟨D, (mem_localChildren.mp child).1⟩ child, rfl⟩

theorem distinct_ports_disjoint (p q : S.LocalPort C) (different : p ≠ q) {a : Option Nat}
    (inP : p.Contains a) : ¬ q.Contains a := by
  intro inQ
  cases p with
  | up =>
    cases q with
    | up => exact different rfl
    | child E immediate =>
      cases a with
      | none => exact inQ
      | some a => exact inP ((mem_localChildren.mp immediate).2.1.le inQ)
  | child D immediate =>
    cases q with
    | up =>
      cases a with
      | none => exact inP
      | some a => exact inQ ((mem_localChildren.mp immediate).2.1.le inP)
    | child E immediate' =>
      have neq : D.val ≠ E.val := fun eq => different (by
        have same : D = E := Subtype.ext eq
        cases same
        rfl)
      cases a with
      | none => exact inP
      | some a => exact (Finset.disjoint_left.mp (localChildren_disjoint immediate immediate' neq)) inP inQ

theorem childPort_contains {D : S.CommonClade} (child : D.val ∈ S.localChildren C.val)
    (p : S.LocalPort D) (notUp : p ≠ .up) : ((LocalPort.child D child : S.LocalPort C)).Contains p.terminal := by
  cases p with
  | up => exact (notUp rfl).elim
  | child E immediate => exact (mem_localChildren.mp immediate).2.1.le (portRepresentative_mem_of_localChild immediate)

theorem child_up_contains_parent_terminal {D : S.CommonClade} (child : D.val ∈ S.localChildren C.val)
    (p : S.LocalPort C) (different : p ≠ .child D child) :
    (LocalPort.up : S.LocalPort D).Contains p.terminal :=
  p.distinct_ports_disjoint (.child D child) different p.terminal_contains

theorem terminal_in_split_iff (p : S.LocalPort C) (D : Finset Nat) :
    PortAngles.OnSide (D ∩ S.localPorts C.val) p.terminal ↔ PortAngles.OnSide D p.terminal := by
  cases p with
  | up => rfl
  | child E immediate =>
    change (portRepresentative E.val ∈ D ∩ S.localPorts C.val) ↔ portRepresentative E.val ∈ D
    exact ⟨fun h => (Finset.mem_inter.mp h).1,
      fun h => Finset.mem_inter.mpr ⟨h, Finset.mem_image_of_mem _ immediate⟩⟩

/-- Every terminal in one port has the same side of a private split as the
chosen representative of that port. -/
theorem on_private_side_iff (p : S.LocalPort C) {t : PlaneTree} {D : Finset Nat}
    (side : t = S.left ∨ t = S.right) (Dclade : D ∈ t.clades) (cover : S.CommonCover D)
    (atC : cover.clade = C) {a : Option Nat} (inPort : p.Contains a) :
    PortAngles.OnSide D a ↔ PortAngles.OnSide (D ∩ S.localPorts C.val) p.terminal := by
  have inCover : D ⊆ C.val := atC ▸ cover.contains
  rw [p.terminal_in_split_iff]
  cases p with
  | up =>
    cases a with
    | none => rfl
    | some a => exact iff_false_intro fun ha => inPort (inCover ha)
  | child E immediate =>
    cases a with
    | none => exact inPort.elim
    | some a =>
      have Eclade : E.val ∈ t.clades := by
        rcases side with rfl | rfl
        · exact (Finset.mem_inter.mp E.property).1
        · exact (Finset.mem_inter.mp E.property).2
      have nd : t.leafOrder.Nodup := by
        rcases side with rfl | rfl
        · exact S.leftNodup
        · exact S.rightNodup
      have notInside : ¬ D ⊆ E.val := by
        intro h
        have hsub := cover.least E.val E.property h
        rw [atC] at hsub
        exact (not_lt_of_ge (Finset.card_le_card hsub)) (Finset.card_lt_card (mem_localChildren.mp immediate).2.1)
      rcases PlaneTree.clades_laminar nd Dclade Eclade with below | above | opposite
      · exact (notInside below).elim
      · exact ⟨fun _ => above (portRepresentative_mem_of_localChild immediate), fun _ => above inPort⟩
      · exact ⟨fun ha => ((Finset.disjoint_left.mp opposite) ha inPort).elim,
          fun hr => ((Finset.disjoint_left.mp opposite) hr (portRepresentative_mem_of_localChild immediate)).elim⟩

end LocalPort
end Tanglegram

namespace ProtectedPair

theorem linked_bush_in_port_of_midpoint {T : Tanglegram} {kept : Finset Nat}
    (pair : ProtectedPair T kept) (inside : kept ⊆ T.labels) (a : pair.BushVertex)
    (C : (pair.skeletonPair inside).CommonClade) (p : (pair.skeletonPair inside).LocalPort C)
    (present : p.midpoint ∈ UnbranchedPaths.pathSpan (pair.skeletonPair inside).subdividedSplitGraph
      (pair.componentPositions inside a))
    (adjacent : (pair.skeletonPair inside).subdividedSplitGraph.Adj (.inl (some C)) p.midpoint) :
    ∃ b, pair.graph.Linked a b ∧ p.AttachmentWithin (pair.clusterOf b).leafLabels := by
  let S := pair.skeletonPair inside
  obtain ⟨_, ⟨b, linked, rfl⟩, route, _, avoids⟩ :=
    UnbranchedPaths.marked_in_direction adjacent present
  refine ⟨b, linked, ?_⟩
  cases p with
  | up =>
    have clade := ProtectedTree.cluster_mem_skeleton_clades (pair.vertex_attachment b)
    cases b with
    | inl address =>
      exact S.attachment_outside_of_walk_from_midpoint C (Or.inl rfl) clade
        (pair.bushPlacement inside (.inl address)) route avoids
    | inr address =>
      exact S.attachment_outside_of_walk_from_midpoint C (Or.inr rfl) clade
        (pair.bushPlacement inside (.inr address)) route avoids
  | child D immediate =>
    have noBarrier : S.branchBarrier D false ∉ route.support := by
      rwa [S.lower_branch_barrier C D immediate]
    exact S.attachment_below_of_walk_from_midpoint D (pair.bushPlacement inside b) route noBarrier

end ProtectedPair
end Tanglegrams
