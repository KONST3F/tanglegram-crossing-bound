import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Defs
import Mathlib.Order.Fin.Basic

/-!
# A crossing bound for a pair of caterpillar orders

The left depth order is the standard order on Fin n. A permutation supplies
the right depth ranks. Each leaf's bit specifies whether it precedes all
leaves of larger depth on that side. The chosen bits satisfy every inversion
of the two depth orders. Each remaining crossing determines a distinct
unsatisfiable four-element restriction.
-/

namespace Tanglegrams.Caterpillars

variable {n : Nat}

abbrev Ranks (n : Nat) := Equiv.Perm (Fin n)
abbrev Bits (n : Nat) := Fin n → Bool

/-- Agreement of the two comparison bits, for a pair in increasing left depth. -/
def NoCross (rank : Ranks n) (left right : Bits n) (i j : Fin n) : Prop :=
  if rank i < rank j then left i = right i else left i ≠ right j

/-- Put the true bits before the end of the spine in increasing depth order,
and the false bits after that point in decreasing depth order. -/
def orderKey (rank : Ranks n) (bits : Bits n) (i : Fin n) : Nat :=
  if bits i then (rank i).val else 2 * n - (rank i).val

theorem orderKey_injective (rank : Ranks n) (bits : Bits n) :
    Function.Injective (orderKey rank bits) := by
  intro i j h
  apply rank.injective
  apply Fin.ext
  have ib := (rank i).isLt
  have jb := (rank j).isLt
  cases hi : bits i <;> cases hj : bits j <;> simp [orderKey, hi, hj] at h <;> omega

/-- Each bit controls its leaf's order relative to every deeper leaf. -/
theorem orderKey_lt_iff_of_rank_lt (rank : Ranks n) (bits : Bits n) {i j : Fin n}
    (h : rank i < rank j) :
    orderKey rank bits i < orderKey rank bits j ↔ bits i = true := by
  have lt : (rank i).val < (rank j).val := h
  have ib := (rank i).isLt
  have jb := (rank j).isLt
  cases hi : bits i <;> cases hj : bits j <;> simp [orderKey, hi, hj] <;> omega

private theorem orderKey_lt_iff_of_rank_gt (rank : Ranks n) (bits : Bits n)
    {i j : Fin n} (h : rank j < rank i) :
    orderKey rank bits i < orderKey rank bits j ↔ bits j = false := by
  have lt : (rank j).val < (rank i).val := h
  have ib := (rank i).isLt
  have jb := (rank j).isLt
  cases hi : bits i <;> cases hj : bits j <;> simp [orderKey, hi, hj] <;> omega

/-- The sign equation is exactly agreement of the induced leaf comparisons. -/
theorem noCross_iff_orderKeys_agree (rank : Ranks n) (left right : Bits n)
    {i j : Fin n} (hij : i < j) :
    NoCross rank left right i j ↔
      (orderKey (Equiv.refl _) left i < orderKey (Equiv.refl _) left j ↔
        orderKey rank right i < orderKey rank right j) := by
  rw [orderKey_lt_iff_of_rank_lt (Equiv.refl _) left hij]
  by_cases h : rank i < rank j
  · rw [NoCross, ite_eq_left h, orderKey_lt_iff_of_rank_lt rank right h]
    cases left i <;> cases right i <;> decide
  · have inv : rank j < rank i := lt_of_le_of_ne (le_of_not_gt h) fun eq =>
      hij.ne (rank.injective eq.symm)
    rw [NoCross, ite_eq_right h, orderKey_lt_iff_of_rank_gt rank right inv]
    cases left i <;> cases right j <;> decide

def InversionBefore (rank : Ranks n) (i : Fin n) : Prop :=
  ∃ a, a < i ∧ rank i < rank a

def InversionAfter (rank : Ranks n) (i : Fin n) : Prop :=
  ∃ b, i < b ∧ rank b < rank i

noncomputable def chosenLeft (rank : Ranks n) (i : Fin n) : Bool := by
  classical
  exact decide (InversionBefore rank i ∧ ¬ InversionAfter rank i)

noncomputable def chosenRight (rank : Ranks n) (i : Fin n) : Bool := by
  classical
  exact decide (InversionBefore rank i)

theorem chosen_noCross_of_inversion (rank : Ranks n) {i j : Fin n}
    (hij : i < j) (hji : rank j < rank i) :
    NoCross rank (chosenLeft rank) (chosenRight rank) i j := by
  classical
  have after : InversionAfter rank i := ⟨j, hij, hji⟩
  have before : InversionBefore rank j := ⟨i, hij, hji⟩
  simp [NoCross, not_lt_of_gt hji, chosenLeft, chosenRight, after, before]

theorem chosen_cross_of_concordance_iff (rank : Ranks n) {i j : Fin n}
    (hij : rank i < rank j) :
    ¬ NoCross rank (chosenLeft rank) (chosenRight rank) i j ↔
      InversionBefore rank i ∧ InversionAfter rank i := by
  classical
  by_cases before : InversionBefore rank i <;> by_cases after : InversionAfter rank i <;>
    simp [NoCross, hij, chosenLeft, chosenRight, before, after]

noncomputable def crossings (rank : Ranks n) (left right : Bits n) : Finset (Fin n × Fin n) := by
  classical
  exact Finset.univ.filter fun p => p.1 < p.2 ∧ ¬ NoCross rank left right p.1 p.2

theorem mem_crossings {rank : Ranks n} {left right : Bits n} {i j : Fin n} :
    (i, j) ∈ crossings rank left right ↔ i < j ∧ ¬ NoCross rank left right i j := by
  classical
  simp [crossings]

def SatisfiableOn (rank : Ranks n) (leaves : Finset (Fin n)) : Prop :=
  ∃ left right : Bits n, ∀ i ∈ leaves, ∀ j ∈ leaves, i < j → NoCross rank left right i j

noncomputable def badQuartets (rank : Ranks n) : Finset (Finset (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard 4).filter fun s => ¬ SatisfiableOn rank s

theorem mem_badQuartets {rank : Ranks n} {s : Finset (Fin n)} :
    s ∈ badQuartets rank ↔ s.card = 4 ∧ ¬ SatisfiableOn rank s := by
  classical
  simp [badQuartets, Finset.mem_powersetCard]

/-- The four leaves certifying a sacrificed concordant comparison.
The early leaf has higher right rank, and the two later leaves straddle the center's rank. -/
structure BadPattern (rank : Ranks n) where
  early : Fin n
  center : Fin n
  low : Fin n
  high : Fin n
  early_before : early < center
  low_after : center < low
  high_after : center < high
  early_right_high : rank center < rank early
  low_right : rank low < rank center
  high_right : rank center < rank high

namespace BadPattern

variable {rank : Ranks n} (p : BadPattern rank)

def support : Finset (Fin n) := {p.early, p.center, p.low, p.high}

theorem mem_support {i : Fin n} :
    i ∈ p.support ↔ i = p.early ∨ i = p.center ∨ i = p.low ∨ i = p.high := by
  simp [support]

theorem support_card : p.support.card = 4 := by
  have low_ne_high : p.low ≠ p.high := by
    intro eq
    exact (lt_asymm p.low_right) (eq ▸ p.high_right)
  simp [support, p.early_before.ne, (p.early_before.trans p.low_after).ne,
    (p.early_before.trans p.high_after).ne, p.low_after.ne, p.high_after.ne, low_ne_high]

theorem not_satisfiable : ¬ SatisfiableOn rank p.support := by
  rintro ⟨left, right, agreement⟩
  have ea := agreement p.early (p.mem_support.mpr (Or.inl rfl)) p.center
    (p.mem_support.mpr (Or.inr (Or.inl rfl))) p.early_before
  have eb := agreement p.early (p.mem_support.mpr (Or.inl rfl)) p.low
    (p.mem_support.mpr (Or.inr (Or.inr (Or.inl rfl)))) (p.early_before.trans p.low_after)
  have cb := agreement p.center (p.mem_support.mpr (Or.inr (Or.inl rfl))) p.low
    (p.mem_support.mpr (Or.inr (Or.inr (Or.inl rfl)))) p.low_after
  have ch := agreement p.center (p.mem_support.mpr (Or.inr (Or.inl rfl))) p.high
    (p.mem_support.mpr (Or.inr (Or.inr (Or.inr rfl)))) p.high_after
  simp only [NoCross, ite_eq_right (not_lt_of_gt p.early_right_high),
    ite_eq_right (not_lt_of_gt (p.low_right.trans p.early_right_high)),
    ite_eq_right (not_lt_of_gt p.low_right), ite_eq_left p.high_right] at ea eb cb ch
  cases h₁ : left p.early <;> cases h₂ : left p.center <;>
    cases h₃ : right p.center <;> cases h₄ : right p.low <;> simp_all

theorem support_mem_badQuartets : p.support ∈ badQuartets rank :=
  mem_badQuartets.mpr ⟨p.support_card, p.not_satisfiable⟩

theorem early_le_of_mem {x : Fin n} (hx : x ∈ p.support) : p.early ≤ x := by
  rcases p.mem_support.mp hx with rfl | rfl | rfl | rfl
  · exact le_rfl
  · exact p.early_before.le
  · exact (p.early_before.trans p.low_after).le
  · exact (p.early_before.trans p.high_after).le

theorem center_le_of_mem {x : Fin n} (hx : x ∈ p.support) (hne : x ≠ p.early) :
    p.center ≤ x := by
  rcases p.mem_support.mp hx with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact le_rfl
  · exact p.low_after.le
  · exact p.high_after.le

theorem high_eq_of_mem {x : Fin n} (hx : x ∈ p.support) (later : p.center < x)
    (higher : rank p.center < rank x) : x = p.high := by
  rcases p.mem_support.mp hx with rfl | rfl | rfl | rfl
  · exact (lt_asymm later p.early_before).elim
  · exact ((lt_irrefl _) later).elim
  · exact (lt_asymm higher p.low_right).elim
  · rfl

/-- A bad four-set determines the comparison that it certifies. -/
theorem center_high_eq_of_support_eq {q : BadPattern rank} (same : p.support = q.support) :
    p.center = q.center ∧ p.high = q.high := by
  have early : p.early = q.early := by
    apply le_antisymm
    · apply p.early_le_of_mem
      rw [same]
      exact q.mem_support.mpr (Or.inl rfl)
    · apply q.early_le_of_mem
      rw [← same]
      exact p.mem_support.mpr (Or.inl rfl)
  have center : p.center = q.center := by
    apply le_antisymm
    · apply p.center_le_of_mem
      · rw [same]
        exact q.mem_support.mpr (Or.inr (Or.inl rfl))
      · exact early ▸ q.early_before.ne.symm
    · apply q.center_le_of_mem
      · rw [← same]
        exact p.mem_support.mpr (Or.inr (Or.inl rfl))
      · exact early ▸ p.early_before.ne.symm
  refine ⟨center, q.high_eq_of_mem ?_ (center ▸ p.high_after) (center ▸ p.high_right)⟩
  rw [← same]
  exact p.mem_support.mpr (Or.inr (Or.inr (Or.inr rfl)))

end BadPattern

private noncomputable def patternOfCrossing (rank : Ranks n) {i j : Fin n}
    (crossing : (i, j) ∈ crossings rank (chosenLeft rank) (chosenRight rank)) :
    BadPattern rank := by
  obtain ⟨later, cross⟩ := mem_crossings.mp crossing
  have concordant : rank i < rank j := by
    by_contra h
    have inv : rank j < rank i := lt_of_le_of_ne (le_of_not_gt h) fun eq =>
      later.ne (rank.injective eq.symm)
    exact cross (chosen_noCross_of_inversion rank later inv)
  obtain ⟨before, after⟩ := (chosen_cross_of_concordance_iff rank concordant).mp cross
  exact ⟨Classical.choose before, i, Classical.choose after, j,
    (Classical.choose_spec before).1, (Classical.choose_spec after).1, later,
    (Classical.choose_spec before).2, (Classical.choose_spec after).2, concordant⟩

/-- An explicit choice of orientations has at most as many crossings as
there are unsatisfiable four-element restrictions. -/
theorem chosen_crossings_card_le_badQuartets (rank : Ranks n) :
    (crossings rank (chosenLeft rank) (chosenRight rank)).card ≤ (badQuartets rank).card := by
  classical
  let source := crossings rank (chosenLeft rank) (chosenRight rank)
  let encode (pair : Fin n × Fin n) : Finset (Fin n) :=
    if h : pair ∈ source then (patternOfCrossing rank h).support else ∅
  apply Finset.card_le_card_of_injOn encode
  · intro pair hp
    change pair ∈ source at hp
    change encode pair ∈ badQuartets rank
    simpa only [encode, dite_eq_left hp] using (patternOfCrossing rank hp).support_mem_badQuartets
  · rintro ⟨i, j⟩ hp ⟨i', j'⟩ hq same
    change (i, j) ∈ source at hp
    change (i', j') ∈ source at hq
    simp only [encode, dite_eq_left hp, dite_eq_left hq] at same
    have equal := (patternOfCrossing rank hp).center_high_eq_of_support_eq same
    exact Prod.ext equal.1 equal.2

theorem exists_bits_crossings_card_le_badQuartets (rank : Ranks n) :
    ∃ left right : Bits n, (crossings rank left right).card ≤ (badQuartets rank).card :=
  ⟨chosenLeft rank, chosenRight rank, chosen_crossings_card_le_badQuartets rank⟩

end Tanglegrams.Caterpillars
