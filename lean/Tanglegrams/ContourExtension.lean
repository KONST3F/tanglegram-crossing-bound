import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Tanglegrams

namespace Contour

variable {V : Type} {G : SimpleGraph V} (turn : V → V → V → Prop)

/-- A walk follows the indicated corners at all its internal vertices. -/
def Follows {a b : V} (p : G.Walk a b) : Prop :=
  ∀ i, i + 2 ≤ p.length → turn (p.getVert i) (p.getVert (i + 1)) (p.getVert (i + 2))

private theorem concat_getVert {a b c : V} (p : G.Walk a b) (edge : G.Adj b c)
    {i : Nat} (hi : i ≤ p.length) : (p.concat edge).getVert i = p.getVert i := by
  rw [SimpleGraph.Walk.concat_eq_append, SimpleGraph.Walk.getVert_append', ite_eq_left hi]

theorem follows_concat {a b c : V} {p : G.Walk a b} (nonempty : 0 < p.length)
    (prior : Follows turn p) (edge : G.Adj b c) (corner : turn p.penultimate b c) :
    Follows turn (p.concat edge) := by
  intro i hi
  rw [SimpleGraph.Walk.length_concat] at hi
  by_cases inside : i + 2 ≤ p.length
  · rw [concat_getVert p edge (by omega), concat_getVert p edge (by omega), concat_getVert p edge inside]
    exact prior i inside
  · have last : i + 2 = p.length + 1 := by omega
    have mid : i + 1 = p.length := by omega
    have first : i = p.length - 1 := by omega
    rw [concat_getVert p edge (by omega), concat_getVert p edge (by omega), first]
    rw [show p.length - 1 + 1 = p.length by omega, p.getVert_length]
    rw [show p.length - 1 + 2 = (p.concat edge).length by
      rw [SimpleGraph.Walk.length_concat]; omega, SimpleGraph.Walk.getVert_length]
    exact corner

/-- If an arrival at a nonleaf has an outgoing corner without backtracking,
any prescribed directed contour segment in a finite forest extends to a leaf. -/
theorem extend_to_leaf [Fintype V] (acyclic : G.IsAcyclic)
    (continues : ∀ {prev curr : V}, G.Adj prev curr → (∃ next, G.Adj curr next ∧ next ≠ prev) →
      ∃ next, G.Adj curr next ∧ next ≠ prev ∧ turn prev curr next)
    {a b : V} (p : G.Walk a b) (simple : p.IsPath) (nonempty : 0 < p.length) (prior : Follows turn p) :
    ∃ c, ∃ q : G.Walk a c, q.IsPath ∧ Follows turn q ∧ p.support <+: q.support ∧
      (∀ w, G.Adj c w → w = q.penultimate) := by
  classical
  have size {x y : V} {walk : G.Walk x y} (simple : walk.IsPath) : walk.length < Fintype.card V := by
    have h := Finset.card_le_univ (s := walk.support.toFinset)
    rw [List.toFinset_card_of_nodup simple.support_nodup, walk.length_support] at h
    omega
  suffices advance : ∀ (fuel : Nat) (b : V) (q : G.Walk a b), q.IsPath → 0 < q.length →
      Follows turn q → Fintype.card V - q.length ≤ fuel →
      ∃ c, ∃ out : G.Walk a c, out.IsPath ∧ Follows turn out ∧ q.support <+: out.support ∧
        (∀ w, G.Adj c w → w = out.penultimate) by
    exact advance _ b p simple nonempty prior (Nat.le_refl _)
  intro fuel
  induction fuel with
  | zero =>
    intro b q simple _ _ bound
    have h := size simple
    omega
  | succ fuel ih =>
    intro b q simple nonempty follows bound
    by_cases leaf : ∀ w, G.Adj b w → w = q.penultimate
    · exact ⟨b, q, simple, follows, ⟨[], by simp⟩, leaf⟩
    · push Not at leaf
      obtain ⟨next, edge, distinct, corner⟩ :=
        continues (q.adj_penultimate (SimpleGraph.Walk.not_nil_iff_lt_length.mpr nonempty)) leaf
      have fresh : next ∉ q.support := fun h => distinct (acyclic.eq_penultimate_of_adj_end simple edge h)
      have length := q.length_concat edge
      obtain ⟨c, out, outSimple, outFollows, pre, last⟩ := ih next (q.concat edge)
        (simple.concat fresh edge) (by omega) (follows_concat turn nonempty follows edge corner) (by omega)
      exact ⟨c, out, outSimple, outFollows, (q.support_prefix_support_concat edge).trans pre, last⟩

end Contour
end Tanglegrams
