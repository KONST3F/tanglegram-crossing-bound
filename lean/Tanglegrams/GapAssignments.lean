import Std

/-!
# Gap assignments for the two families of bushes

Every unprotected label joins the left bush containing it to the right bush
containing it. Its two occurrences must occupy the same gap in the common
order of the protected labels. The resulting equality constraints are
solvable precisely when each connected component has a common permitted gap.
-/

namespace Tanglegrams

universe u v w g u' v' w'

/-- The two endpoint maps of the matching graph on left and right bushes. -/
structure BushGraph (Label : Type u) (L : Type v) (R : Type w) where
  left : Label → L
  right : Label → R

namespace BushGraph

variable {Label : Type u} {L : Type v} {R : Type w} {Gap : Type g}

/-- Two bushes are linked if they lie in the same connected component. -/
inductive Linked (G : BushGraph Label L R) : Sum L R → Sum L R → Prop
  | refl (bush : Sum L R) : Linked G bush bush
  | ofLabel (label : Label) : Linked G (.inl (G.left label)) (.inr (G.right label))
  | symm {a b : Sum L R} : Linked G a b → Linked G b a
  | trans {a b c : Sum L R} : Linked G a b → Linked G b c → Linked G a c

variable (G : BushGraph Label L R)

def componentSetoid : Setoid (Sum L R) where
  r := G.Linked
  iseqv := ⟨Linked.refl, Linked.symm, Linked.trans⟩

/-- A connected component of the graph of bushes. -/
def Component : Type (max v w) := Quotient G.componentSetoid

def component (bush : Sum L R) : G.Component :=
  Quotient.mk G.componentSetoid bush

theorem component_eq_iff {a b : Sum L R} :
    G.component a = G.component b ↔ G.Linked a b :=
  ⟨Quotient.exact, fun h => @Quotient.sound _ G.componentSetoid a b h⟩

/-- Every matching label has a single gap, and each bush uses an admissible gap. -/
def AdmitsAssignment (allowed : Sum L R → Gap → Prop) : Prop :=
  ∃ gap : Sum L R → Gap,
    (∀ bush, allowed bush (gap bush)) ∧
      ∀ a, gap (.inl (G.left a)) = gap (.inr (G.right a))

theorem Linked.assigned_gap_eq {gap : Sum L R → Gap} {a b : Sum L R}
    (linked : G.Linked a b)
    (agree : ∀ label, gap (.inl (G.left label)) = gap (.inr (G.right label))) :
    gap a = gap b := by
  induction linked with
  | refl bush => rfl
  | ofLabel label => exact agree label
  | symm _ ih => exact ih.symm
  | trans _ _ iha ihb => exact iha.trans ihb

/-- Solving the matching equalities is equivalent to choosing a common
permitted gap in every connected component. -/
theorem admitsAssignment_iff (allowed : Sum L R → Gap → Prop) :
    G.AdmitsAssignment allowed ↔
      ∀ a, ∃ gap, ∀ b, G.Linked a b → allowed b gap := by
  constructor
  · rintro ⟨gap, permitted, agree⟩ a
    refine ⟨gap a, fun b linked => ?_⟩
    rw [linked.assigned_gap_eq G agree]
    exact permitted b
  · intro nonempty
    classical
    have h : ∀ c : G.Component, ∃ gap, ∀ b, G.component b = c → allowed b gap := by
      intro c
      refine Quotient.inductionOn c ?_
      intro a
      obtain ⟨gap, permitted⟩ := nonempty a
      exact ⟨gap, fun b hb => permitted b ((G.component_eq_iff.mp hb).symm)⟩
    let chooseGap (c : G.Component) := Classical.choose (h c)
    refine ⟨fun b => chooseGap (G.component b), ?_, ?_⟩
    · intro b
      exact Classical.choose_spec (h (G.component b)) b rfl
    · intro label
      exact congrArg chooseGap (G.component_eq_iff.mpr (.ofLabel label))

/-- A gap is specified by the number of preceding protected labels. Two gaps
agree exactly when the same protected labels precede them. -/
theorem protected_comparisons_iff_gap_eq {width : Nat} {left right : Fin (width + 1)} :
    (∀ rank : Fin width, rank.val < left.val ↔ rank.val < right.val) ↔ left = right := by
  constructor
  · intro agrees
    apply Fin.ext
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro h
      have inRange := Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ left.isLt)
      exact (Nat.lt_irrefl _) ((agrees ⟨right.val, inRange⟩).mp h)
    · apply Nat.le_of_not_gt
      intro h
      have inRange := Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ right.isLt)
      exact (Nat.lt_irrefl _) ((agrees ⟨left.val, inRange⟩).mpr h)
  · rintro rfl _
    exact Iff.rfl

/-- In the common protected order, a label has matching comparisons with
every protected rank precisely when its two bushes choose the same gap. -/
theorem exists_protected_comparison_iff {width : Nat}
    (allowed : Sum L R → Fin (width + 1) → Prop) :
    (∃ gap : Sum L R → Fin (width + 1),
      (∀ bush, allowed bush (gap bush)) ∧ ∀ label (rank : Fin width),
        rank.val < (gap (.inl (G.left label))).val ↔
          rank.val < (gap (.inr (G.right label))).val) ↔
    ∀ a, ∃ gap, ∀ b, G.Linked a b → allowed b gap := by
  rw [← G.admitsAssignment_iff]
  constructor
  · rintro ⟨gap, permitted, agrees⟩
    exact ⟨gap, permitted, fun label => protected_comparisons_iff_gap_eq.mp (agrees label)⟩
  · rintro ⟨gap, permitted, agrees⟩
    exact ⟨gap, permitted, fun label => protected_comparisons_iff_gap_eq.mpr (agrees label)⟩

variable {Label' : Type u'} {L' : Type v'} {R' : Type w'}

/-- A projection of bushes and labels preserves the matching incidence. -/
structure Hom (H : BushGraph Label' L' R') where
  label : Label → Label'
  left : L → L'
  right : R → R'
  mapLeft : ∀ a, left (G.left a) = H.left (label a)
  mapRight : ∀ a, right (G.right a) = H.right (label a)

namespace Hom

variable {G} {H : BushGraph Label' L' R'} (f : G.Hom H)

def bush : Sum L R → Sum L' R'
  | .inl a => .inl (f.left a)
  | .inr b => .inr (f.right b)

/-- Projecting bushes can merge old components, but cannot split one. -/
theorem linked_image {a b : Sum L R} (h : G.Linked a b) :
    H.Linked (f.bush a) (f.bush b) := by
  induction h with
  | refl a => exact .refl _
  | ofLabel a =>
      simpa only [bush, f.mapLeft a, f.mapRight a] using
        (Linked.ofLabel (G := H) (f.label a))
  | symm _ ih => exact ih.symm
  | trans _ _ ha hb => exact ha.trans hb

/-- If the images of two old bushes contain the endpoints of a new matching
label, that label joins both old components in the new graph. -/
theorem merge_via_label {a a' b b' : Sum L R} {label : Label'}
    (ha : G.Linked a a') (hb : G.Linked b' b)
    (hl : f.bush a' = .inl (H.left label))
    (hr : f.bush b' = .inr (H.right label)) :
    H.Linked (f.bush a) (f.bush b) := by
  apply (f.linked_image ha).trans
  apply Linked.trans _ (f.linked_image hb)
  rw [hl, hr]
  exact .ofLabel label

end Hom
end BushGraph
end Tanglegrams
