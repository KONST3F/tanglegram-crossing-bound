import Tanglegrams.PhysicalRouteAssembly
import Tanglegrams.SplitDirections
import Tanglegrams.ForcedCorners

namespace Tanglegrams

namespace PortAngles

/-- The boundary after a child port is its upper side. -/
def downSide (order : List Nat) (gap port : Nat) : Bool :=
  decide (previousPort order gap = some port)

/-- The upper side seen from inside a clade is its exterior right boundary. -/
def upSide (order : List Nat) (gap : Nat) : Bool :=
  decide (nextPort order gap = none)

end PortAngles

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

/-- A route with real local corners measured in the reference frontiers. -/
structure ReferenceRoute (inside : kept ⊆ T.labels) (reference : Finset Nat → List Nat)
    (a : pair.BushVertex) where
  start : (pair.skeletonPair inside).SplitPosition
  finish : (pair.skeletonPair inside).SplitPosition
  walk : (pair.skeletonPair inside).subdividedSplitGraph.Walk start finish
  corner : (pair.skeletonPair inside).CommonClade → Nat
  real : (Sum.inl none : (pair.skeletonPair inside).SplitPosition) ∉ walk.support
  large : ∀ C, Sum.inl (some C) ∈ walk.support → 1 < C.val.card
  bound : ∀ C, Sum.inl (some C) ∈ walk.support → corner C ≤ (reference C.val).length
  up : ∀ C, Sum.inl (some C) ∈ walk.support →
    (pair.skeletonPair inside).lowerMidpoint C ∈ walk.support →
    PortAngles.Incident (reference C.val) (corner C) none
  down : ∀ C D, D.val ∈ (pair.skeletonPair inside).localChildren C.val →
    Sum.inl (some C) ∈ walk.support → (pair.skeletonPair inside).lowerMidpoint D ∈ walk.support →
    PortAngles.Incident (reference C.val) (corner C) (some (Tanglegram.portRepresentative D.val))
  contains : ∀ b, pair.graph.Linked a b → pair.bushPosition inside b ∈ walk.support ∧
    (pair.bushPlacement inside b).PermitsCorner reference
      (fun C => if h : C ∈ (pair.skeletonPair inside).commonClades then corner ⟨C, h⟩ else 0)

namespace ReferenceRoute

variable {pair} {inside : kept ⊆ T.labels} {reference : Finset Nat → List Nat}
  {a : pair.BushVertex}
  (route : pair.ReferenceRoute inside reference a)

/-- The parent's side of the child slot and the child's exterior side. -/
noncomputable def angles (D : (pair.skeletonPair inside).CommonClade) : SplitAssembly.AnglePair :=
  let P := (pair.skeletonPair inside).commonSplitTree.parent D
  ⟨PortAngles.downSide (reference P.val) (route.corner P) (Tanglegram.portRepresentative D.val),
    PortAngles.upSide (reference D.val) (route.corner D)⟩

/-- An edge receives a request exactly when the route passes through both
ends. Including the midpoint in the witness records all three positions. -/
def requests (D : (pair.skeletonPair inside).CommonClade) (p : SplitAssembly.AnglePair) : Prop :=
  let S := pair.skeletonPair inside
  Sum.inl (some (S.commonSplitTree.parent D)) ∈ route.walk.support ∧
    Sum.inl (some D) ∈ route.walk.support ∧ S.lowerMidpoint D ∈ route.walk.support ∧
    p = route.angles D

end ReferenceRoute
end ProtectedPair
end Tanglegrams
