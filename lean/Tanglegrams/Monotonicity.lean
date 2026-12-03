import Std

namespace Tanglegrams

/-- Which of the two rooted trees supplies a depth. -/
inductive DepthAxis where
  | left
  | right
  deriving DecidableEq

abbrev DepthPoint := Nat × Nat

def DepthAxis.other : DepthAxis → DepthAxis
  | .left => .right
  | .right => .left

@[simp] theorem DepthAxis.other_other (axis : DepthAxis) : axis.other.other = axis := by
  cases axis <;> rfl

def DepthAxis.coord (axis : DepthAxis) (point : DepthPoint) : Nat :=
  match axis with
  | .left => point.1
  | .right => point.2

/-- A passage between two adjacent edges of the depth graph changes exactly one coordinate. -/
def MovesOn (axis : DepthAxis) (p q : DepthPoint) : Prop :=
  axis.coord p ≠ axis.coord q ∧ axis.other.coord p = axis.other.coord q

def DepthPoint.height (point : DepthPoint) : Nat := point.1 + point.2

theorem DepthPoint.height_eq (point : DepthPoint) (axis : DepthAxis) :
    point.height = axis.coord point + axis.other.coord point := by
  cases axis <;> simp [DepthPoint.height, DepthAxis.coord, DepthAxis.other, Nat.add_comm]

theorem MovesOn.height_ne {axis : DepthAxis} {p q : DepthPoint} (step : MovesOn axis p q) :
    p.height ≠ q.height := by
  rw [p.height_eq axis, q.height_eq axis, step.2]
  have different := step.1
  omega

theorem MovesOn.height_lt_iff {axis : DepthAxis} {p q : DepthPoint}
    (step : MovesOn axis p q) : p.height < q.height ↔ axis.coord p < axis.coord q := by
  rw [p.height_eq axis, q.height_eq axis, step.2]
  omega

/-- The two consequences of a common order of a quartet that involve depths from its anchor.
Only the three non-anchor labels are indexed by `Fin 3`. -/
structure AnchorOrder (points : Fin 3 → DepthPoint) (rank : Fin 3 → Nat)
    (anchor : Nat) : Prop where
  equalDepthSameSide : ∀ (axis : DepthAxis) (i j : Fin 3),
    axis.coord (points i) = axis.coord (points j) →
    (rank i < anchor ↔ rank j < anchor)
  lowerDepthRanks : ∀ (axis : DepthAxis) (i j : Fin 3),
    axis.coord (points i) < axis.coord (points j) →
    (rank i < anchor ↔ rank j < anchor) →
    (rank i < anchor → rank i < rank j) ∧ (¬ rank i < anchor → rank j < rank i)

def QuartetCompatible (points : Fin 3 → DepthPoint) : Prop :=
  ∃ (rank : Fin 3 → Nat) (anchor : Nat), AnchorOrder points rank anchor

private theorem AnchorOrder.no_opposite_depths {points : Fin 3 → DepthPoint}
    {rank : Fin 3 → Nat} {anchor : Nat} (order : AnchorOrder points rank anchor)
    (first second : DepthAxis) (i j : Fin 3)
    (same : rank i < anchor ↔ rank j < anchor)
    (forward : first.coord (points i) < first.coord (points j))
    (backward : second.coord (points j) < second.coord (points i)) : False := by
  have firstOrder := order.lowerDepthRanks first i j forward same
  have secondOrder := order.lowerDepthRanks second j i backward same.symm
  by_cases before : rank i < anchor
  · have half := firstOrder.1 before
    have otherHalf := secondOrder.1 (same.mp before)
    omega
  · have half := firstOrder.2 before
    have otherHalf := secondOrder.2 (fun contra => before (same.mpr contra))
    omega

/-- An elbow in the bipartite depth graph cannot reverse direction in a planar quartet. -/
theorem adjacent_depth_steps_same_direction (points : Fin 3 → DepthPoint)
    (axis : DepthAxis) (compatible : QuartetCompatible points)
    (first : MovesOn axis (points 0) (points 1))
    (second : MovesOn axis.other (points 1) (points 2)) :
    (points 0).height < (points 1).height ↔ (points 1).height < (points 2).height := by
  obtain ⟨rank, anchor, order⟩ := compatible
  have fixedFirst := first.2
  have fixedSecond : axis.coord (points 1) = axis.coord (points 2) := by
    simpa using second.2
  have sameSide := (order.equalDepthSameSide axis.other 0 1 fixedFirst).trans
    (order.equalDepthSameSide axis 1 2 fixedSecond)
  have firstChanges := first.1
  have secondChanges := second.1
  rw [first.height_lt_iff, second.height_lt_iff]
  constructor
  · intro rises
    by_cases nextRises : axis.other.coord (points 1) < axis.other.coord (points 2)
    · exact nextRises
    · have forward : axis.coord (points 0) < axis.coord (points 2) := by omega
      have backward : axis.other.coord (points 2) < axis.other.coord (points 0) := by omega
      exact False.elim (order.no_opposite_depths axis axis.other 0 2 sameSide forward backward)
  · intro rises
    by_cases priorRises : axis.coord (points 0) < axis.coord (points 1)
    · exact priorRises
    · have forward : axis.other.coord (points 0) < axis.other.coord (points 2) := by omega
      have backward : axis.coord (points 2) < axis.coord (points 0) := by omega
      exact False.elim (order.no_opposite_depths axis.other axis 0 2 sameSide forward backward)

def depthTriple (points : Nat → DepthPoint) (start : Nat) : Fin 3 → DepthPoint :=
  fun j => points (start + j.val)

/-- The finite segment induced by an alternating walk in the depth graph.
`points` indexes its edges by their two endpoint depths. -/
structure DepthWalk (length : Nat) where
  points : Nat → DepthPoint
  axes : Nat → DepthAxis
  moves : ∀ i, i < length → MovesOn (axes i) (points i) (points (i + 1))
  alternates : ∀ i, i + 1 < length → axes (i + 1) = (axes i).other
  compatible : ∀ i, i + 1 < length → QuartetCompatible (depthTriple points i)

theorem DepthWalk.neighbor_sign {length : Nat} (walk : DepthWalk length) (i : Nat)
    (inside : i + 1 < length) :
    (walk.points i).height < (walk.points (i + 1)).height ↔
      (walk.points (i + 1)).height < (walk.points (i + 2)).height := by
  have first := walk.moves i (by omega)
  have second := walk.moves (i + 1) inside
  rw [walk.alternates i inside] at second
  simpa [depthTriple] using
    adjacent_depth_steps_same_direction (depthTriple walk.points i) (walk.axes i)
      (walk.compatible i inside) first second

theorem DepthWalk.step_sign {length : Nat} (walk : DepthWalk length) (i : Nat)
    (inside : i < length) :
    (walk.points i).height < (walk.points (i + 1)).height ↔
      (walk.points 0).height < (walk.points 1).height := by
  induction i with
  | zero => rfl
  | succ i ih =>
    exact (walk.neighbor_sign i inside).symm.trans (ih (by omega))

theorem DepthWalk.strict_increase_or_decrease {length : Nat} (walk : DepthWalk length) :
    (∀ i, i < length → (walk.points i).height < (walk.points (i + 1)).height) ∨
    (∀ i, i < length → (walk.points (i + 1)).height < (walk.points i).height) := by
  by_cases first : (walk.points 0).height < (walk.points 1).height
  · exact Or.inl (fun i inside => (walk.step_sign i inside).mpr first)
  · apply Or.inr
    intro i inside
    have unequal := (walk.moves i inside).height_ne
    have notIncreasing : ¬ (walk.points i).height < (walk.points (i + 1)).height :=
      fun increasing => first ((walk.step_sign i inside).mp increasing)
    omega

/-- Alternating depth walks with local quartet compatibility cannot close. -/
theorem DepthWalk.end_ne_start {length : Nat} (walk : DepthWalk length)
    (nonempty : 0 < length) : walk.points length ≠ walk.points 0 := by
  intro closes
  have sameHeight := congrArg DepthPoint.height closes
  obtain ⟨last, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt nonempty)
  change (walk.points (last + 1)).height = (walk.points 0).height at sameHeight
  rcases walk.strict_increase_or_decrease with rises | falls
  · have reaches : ∀ i, i ≤ last → (walk.points 0).height ≤ (walk.points i).height := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro bound
        have prior := ih (by omega)
        have next := rises i (by omega)
        omega
    have prior := reaches last (by omega)
    have next := rises last (by omega)
    omega
  · have reaches : ∀ i, i ≤ last → (walk.points i).height ≤ (walk.points 0).height := by
      intro i
      induction i with
      | zero => intro _; omega
      | succ i ih =>
        intro bound
        have prior := ih (by omega)
        have next := falls i (by omega)
        omega
    have prior := reaches last (by omega)
    have next := falls last (by omega)
    omega

/-- A route with alternating vertices and one depth point per edge. A route of `length`
coordinate steps has `length + 1` edges and `length + 2` vertices. -/
structure DepthRoute (length : Nat) where
  points : Nat → DepthPoint
  sides : Nat → DepthAxis
  stations : Nat → Nat
  alternates : ∀ i, i ≤ length → sides (i + 1) = (sides i).other
  starts : ∀ i, i ≤ length → (sides i).coord (points i) = stations i
  ends : ∀ i, i ≤ length → (sides (i + 1)).coord (points i) = stations (i + 1)
  changes : ∀ i, i < length → stations i ≠ stations (i + 2)
  compatible : ∀ i, i + 1 < length → QuartetCompatible (depthTriple points i)

private theorem DepthRoute.skip_side {length : Nat} (route : DepthRoute length) (i : Nat)
    (inside : i < length) : route.sides (i + 2) = route.sides i := by
  have first := route.alternates i (by omega)
  have second := route.alternates (i + 1) (by omega)
  simpa [first] using second

def DepthRoute.toDepthWalk {length : Nat} (route : DepthRoute length) : DepthWalk length where
  points := route.points
  axes := route.sides
  moves i inside := by
    constructor
    · rw [route.starts i (by omega), ← route.skip_side i inside, route.ends (i + 1) (by omega)]
      exact route.changes i inside
    · rw [← route.alternates i (by omega), route.ends i (by omega), route.starts (i + 1) (by omega)]
  alternates i inside := route.alternates i (by omega)
  compatible := route.compatible

theorem DepthRoute.station_step {length : Nat} (route : DepthRoute length) (i : Nat)
    (inside : i < length) :
    (route.points i).height < (route.points (i + 1)).height ↔ route.stations i < route.stations (i + 2) := by
  change (route.toDepthWalk.points i).height < (route.toDepthWalk.points (i + 1)).height ↔ _
  rw [(route.toDepthWalk.moves i inside).height_lt_iff]
  change (route.sides i).coord (route.points i) < (route.sides i).coord (route.points (i + 1)) ↔ _
  rw [route.starts i (by omega), ← route.skip_side i inside, route.ends (i + 1) (by omega)]

/-- For a route through clean-anchor depths, the first and last station steps have the same sign.
In particular, two extreme endpoints on the same side of all interior depths are impossible. -/
theorem DepthRoute.end_directions_agree {length : Nat} (route : DepthRoute length) (nonempty : 0 < length) :
    route.stations 0 < route.stations 2 ↔ route.stations (length - 1) < route.stations (length + 1) := by
  have last : length - 1 < length := by omega
  have index : length - 1 + 2 = length + 1 := by omega
  rw [← index, ← route.station_step 0 nonempty, ← route.station_step (length - 1) last]
  exact (route.toDepthWalk.step_sign (length - 1) last).symm

end Tanglegrams
