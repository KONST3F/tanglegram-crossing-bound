import Tanglegrams.AbsoluteGaps
import Tanglegrams.SplitAssembly
import Tanglegrams.SubdividedSplitTree

namespace Tanglegrams

namespace SplitAssembly

theorem AnglePair.parity_iff_agree_after_flips (p : AnglePair) (parentFlip childFlip : Bool) :
    (parentFlip ^^ childFlip) = p.parity ↔ (p.first ^^ parentFlip) = (p.second ^^ childFlip) := by
  obtain ⟨parentSide, childSide⟩ := p
  cases parentSide <;> cases childSide <;> cases parentFlip <;> cases childFlip <;> decide

/-- The parity required by one edge makes the two corresponding corners of a
physical parent-child graft have the same absolute gap. -/
theorem matched_absolute_gap_after_flips {Port ChildPort Label : Type}
    (start : Nat) (pre post : List Port) (port : Port) (blocks : Port → List Label)
    (children : List ChildPort) (childBlocks : ChildPort → List Label)
    (graft : children.flatMap childBlocks = blocks port) (width : 0 < (blocks port).length)
    (p : AnglePair) (parentFlip childFlip : Bool) (orient : (parentFlip ^^ childFlip) = p.parity) :
    PortAngles.absoluteGap start (pre ++ port :: post) blocks
        (PortAngles.sideIndex (p.first ^^ parentFlip) pre.length 1) =
      PortAngles.absoluteGap (start + (pre.flatMap blocks).length) children childBlocks
        (PortAngles.sideIndex (p.second ^^ childFlip) 0 children.length) :=
  (PortAngles.parent_child_same_absolute_gap_iff start pre post port blocks children childBlocks
    graft width _ _).mpr ((p.parity_iff_agree_after_flips parentFlip childFlip).mp orient)

end SplitAssembly

private theorem value_along_walk {V : Type} {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (value : V → Nat) (same : ∀ i < p.length, value (p.getVert i) = value (p.getVert (i + 1)))
    {x : V} (onPath : x ∈ p.support) : value u = value x := by
  classical
  have fromStart (i : Nat) (inside : i ≤ p.length) : value u = value (p.getVert i) := by
    induction i with
    | zero => rw [p.getVert_zero]
    | succ i ih => exact (ih (by omega)).trans (same i (by omega))
  have index := List.idxOf_lt_length_of_mem onPath
  rw [p.length_support] at index
  rw [← p.getVert_support_idxOf onPath]
  exact fromStart _ (by omega)

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-- Propagating the equality of absolute gaps along the split path of each
component suffices to realize those components in the full trees. -/
theorem assignment_of_coherent_split_paths (inside : kept ⊆ T.labels) (bl br : AttachmentAddress → Bool)
    (routes : ∀ a : pair.BushVertex, ∃ u v,
      ∃ p : (pair.skeletonPair inside).subdividedSplitGraph.Walk u v,
      ∃ gapAt : (pair.skeletonPair inside).SplitPosition → Nat,
        (∀ i < p.length, gapAt (p.getVert i) = gapAt (p.getVert (i + 1))) ∧
        ∀ b, pair.graph.Linked a b →
          pair.bushPosition inside b ∈ p.support ∧ pair.boundaryAllowed bl br b (gapAt (pair.bushPosition inside b))) :
    pair.graph.AdmitsAssignment (pair.boundaryAllowed bl br) := by
  apply (pair.graph.admitsAssignment_iff _).mpr
  intro a
  obtain ⟨u, v, p, gapAt, agrees, positions⟩ := routes a
  refine ⟨gapAt u, fun b linked => ?_⟩
  obtain ⟨onPath, allowed⟩ := positions b linked
  rw [value_along_walk p gapAt agrees onPath]
  exact allowed

end ProtectedPair
end Tanglegrams
