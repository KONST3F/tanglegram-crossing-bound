import Tanglegrams.ParityTree
import Tanglegrams.GapAssignments

/-!
# Assembly of the split-tree orientation constraints

The geometry is supplied as explicit projections of bush graphs with three
specified track witnesses. This module proves that such projections rule
out opposite parity requirements and hence give a compatible orientation.
-/

namespace Tanglegrams

universe u

namespace SplitAssembly

/-- The two requested angles at the endpoints of a split-tree edge. -/
structure AnglePair where
  first : Bool
  second : Bool

def AnglePair.parity (p : AnglePair) : Bool := p.first ^^ p.second

def AnglePair.agreeAtExactlyOneEnd (p q : AnglePair) : Prop :=
  (p.first = q.first ∧ p.second ≠ q.second) ∨
    (p.first ≠ q.first ∧ p.second = q.second)

theorem AnglePair.parity_ne_iff (p q : AnglePair) :
    p.parity ≠ q.parity ↔ p.agreeAtExactlyOneEnd q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [AnglePair.parity, AnglePair.agreeAtExactlyOneEnd]

variable {Label L R : Type u}

/-- A vertex lies at either endpoint of the specified matching edge. -/
def atLabel (G : BushGraph Label L R) (label : Label) (bush : Sum L R) : Prop :=
  bush = .inl (G.left label) ∨ bush = .inr (G.right label)

private theorem linked_to_leftEndpoint {G : BushGraph Label L R}
    {label : Label} {b : Sum L R} (h : atLabel G label b) :
    G.Linked (.inl (G.left label)) b := by
  rcases h with rfl | rfl
  · exact .refl _
  · exact .ofLabel label

private theorem merge_atLabel {Label' L' R' : Type u}
    {G : BushGraph Label L R} {H : BushGraph Label' L' R'} (f : G.Hom H)
    {a a' b b' : Sum L R} {label : Label'}
    (ha : G.Linked a a') (hb : G.Linked b' b)
    (anchorA : atLabel H label (f.bush a')) (anchorB : atLabel H label (f.bush b')) :
    H.Linked (f.bush a) (f.bush b) := by
  rcases anchorA with leftA | rightA <;> rcases anchorB with leftB | rightB
  · have middle : H.Linked (f.bush a') (f.bush b') := by
      rw [leftA, leftB]
      exact .refl _
    exact (f.linked_image ha).trans (middle.trans (f.linked_image hb))
  · exact f.merge_via_label ha hb leftA rightB
  · exact (f.merge_via_label hb.symm ha.symm leftB rightA).symm
  · have middle : H.Linked (f.bush a') (f.bush b') := by
      rw [rightA, rightB]
      exact .refl _
    exact (f.linked_image ha).trans (middle.trans (f.linked_image hb))

/-- For three protected terminals, track i excludes the gap opposite it.
A component admitting a common gap cannot meet all three tracks. -/
theorem not_linked_on_three_tracks {G : BushGraph Label L R}
    (allowed : Sum L R → Fin 3 → Prop) (onTrack : Sum L R → Fin 3 → Prop)
    (excludes : ∀ bush track gap, onTrack bush track → allowed bush gap → gap ≠ track)
    (admits : G.AdmitsAssignment allowed) {a b c : Sum L R}
    (hab : G.Linked a b) (hac : G.Linked a c)
    (ha : onTrack a 0) (hb : onTrack b 1) (hc : onTrack c 2) : False := by
  obtain ⟨gap, common⟩ := (G.admitsAssignment_iff allowed).mp admits a
  have h₀ : gap ≠ 0 := excludes a 0 gap ha (common a (.refl a))
  have h₁ : gap ≠ 1 := excludes b 1 gap hb (common b hab)
  have h₂ : gap ≠ 2 := excludes c 2 gap hc (common c hac)
  have v₀ : gap.val ≠ 0 := fun h => h₀ (Fin.ext h)
  have v₁ : gap.val ≠ 1 := fun h => h₁ (Fin.ext h)
  have v₂ : gap.val ≠ 2 := fun h => h₂ (Fin.ext h)
  have bound := gap.isLt
  omega

/-- Data to be constructed geometrically when two angle requests conflict.

The first projection restricts to four protected terminals. The second keeps
three terminals protected and adds the formerly protected label to the graph
of bushes. The old components have bushes attached at the common removed
terminal and at the two distinct other terminals.
-/
structure ConflictProjection (G : BushGraph Label L R) (j k : Sum L R) where
  MidLabel : Type u
  MidLeft : Type u
  MidRight : Type u
  EndLabel : Type u
  EndLeft : Type u
  EndRight : Type u
  middle : BushGraph MidLabel MidLeft MidRight
  reduced : BushGraph EndLabel EndLeft EndRight
  restrict : G.Hom middle
  forget : middle.Hom reduced
  bridge : EndLabel
  jAnchor : Sum L R
  jTrack : Sum L R
  kAnchor : Sum L R
  kTrack : Sum L R
  j_anchor_linked : G.Linked j jAnchor
  k_anchor_linked : G.Linked k kAnchor
  j_track_linked : G.Linked j jTrack
  k_track_linked : G.Linked k kTrack
  j_joins_bridge : atLabel reduced bridge (forget.bush (restrict.bush jAnchor))
  k_joins_bridge : atLabel reduced bridge (forget.bush (restrict.bush kAnchor))
  allowed : Sum EndLeft EndRight → Fin 3 → Prop
  onTrack : Sum EndLeft EndRight → Fin 3 → Prop
  excludes : ∀ bush track gap, onTrack bush track → allowed bush gap → gap ≠ track
  reduced_admits : reduced.AdmitsAssignment allowed
  bridge_on_track_zero : onTrack (.inl (reduced.left bridge)) 0
  j_on_track_one : onTrack (forget.bush (restrict.bush jTrack)) 1
  k_on_track_two : onTrack (forget.bush (restrict.bush kTrack)) 2

/-- Projecting the two components and joining them through the bridge would
force one component to meet all three tracks in the reduced graph. -/
theorem ConflictProjection.impossible {G : BushGraph Label L R} {j k : Sum L R}
    (witness : ConflictProjection G j k) : False := by
  have hj := witness.restrict.linked_image
    (witness.j_track_linked.symm.trans witness.j_anchor_linked)
  have hk := witness.restrict.linked_image
    (witness.k_anchor_linked.symm.trans witness.k_track_linked)
  have htracks := merge_atLabel witness.forget hj hk
    witness.j_joins_bridge witness.k_joins_bridge
  have hbridge := (linked_to_leftEndpoint witness.j_joins_bridge).trans
    (witness.forget.linked_image hj.symm)
  exact not_linked_on_three_tracks witness.allowed witness.onTrack witness.excludes
    witness.reduced_admits hbridge (hbridge.trans htracks) witness.bridge_on_track_zero
    witness.j_on_track_one witness.k_on_track_two

variable {Vertex : Type u}

/-- Forget which bush component requested a parity and retain the required bit. -/
def requestedParity (request : Vertex → Sum L R → AnglePair → Prop)
    (v : Vertex) (sign : Bool) : Prop :=
  ∃ bush p, request v bush p ∧ p.parity = sign

/-- If opposite angle requests admit the indicated geometric projections,
there is an orientation satisfying every request. -/
theorem exists_orientation_of_projections (T : ParentTree Vertex) (G : BushGraph Label L R)
    (request : Vertex → Sum L R → AnglePair → Prop) (rootBit : Bool)
    (project : ∀ v j k p q, v ≠ T.root → request v j p → request v k q →
      p.agreeAtExactlyOneEnd q → Nonempty (ConflictProjection G j k)) :
    ∃ o : Vertex → Bool, o T.root = rootBit ∧
      ∀ v j p, v ≠ T.root → request v j p → (o (T.parent v) ^^ o v) = p.parity := by
  have compatible : ∀ v b c, v ≠ T.root →
      requestedParity request v b → requestedParity request v c → b = c := by
    rintro v b c hv ⟨j, p, hp, rfl⟩ ⟨k, q, hq, rfl⟩
    by_cases h : p.parity = q.parity
    · exact h
    · obtain ⟨witness⟩ := project v j k p q hv hp hq ((p.parity_ne_iff q).mp h)
      exact witness.impossible.elim
  obtain ⟨o, ho, satisfies⟩ :=
    (T.exists_orientation_iff (requestedParity request) rootBit).mpr compatible
  exact ⟨o, ho, fun v j p hv hp => satisfies v p.parity hv ⟨j, p, hp, rfl⟩⟩

end SplitAssembly
end Tanglegrams
