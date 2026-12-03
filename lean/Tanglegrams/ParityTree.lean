import Std

/-!
# Signed orientations on a tree

Each nonroot vertex represents its edge to its unique parent. The depth
decreases along parent edges, so a specified root orientation extends
recursively to every vertex. Multiple requirements on an edge are allowed
provided they agree.
-/

namespace Tanglegrams

universe u

/-- A rooted tree presented by its parent map and a decreasing depth. -/
structure ParentTree (α : Type u) where
  root : α
  parent : α → α
  depth : α → Nat
  parent_depth_lt : ∀ {v : α}, v ≠ root → depth (parent v) < depth v

namespace ParentTree

variable {α : Type u}

/-- Extend the root orientation by XOR with the label of each parent edge. -/
def orient [DecidableEq α] (T : ParentTree α) (label : α → Bool) (rootBit : Bool)
    (v : α) : Bool :=
  if _h : v = T.root then rootBit else T.orient label rootBit (T.parent v) ^^ label v
termination_by T.depth v
decreasing_by exact T.parent_depth_lt _h

@[simp] theorem orient_root [DecidableEq α] (T : ParentTree α) (label : α → Bool)
    (rootBit : Bool) : T.orient label rootBit T.root = rootBit := by
  rw [orient]
  simp

theorem orient_parent_xor [DecidableEq α] (T : ParentTree α) (label : α → Bool)
    (rootBit : Bool) {v : α} (hv : v ≠ T.root) :
    (T.orient label rootBit (T.parent v) ^^ T.orient label rootBit v) = label v := by
  have child : T.orient label rootBit v =
      (T.orient label rootBit (T.parent v) ^^ label v) := by
    rw [orient, dite_eq_right hv]
  rw [child]
  cases T.orient label rootBit (T.parent v) <;> cases label v <;> rfl

/-- A system of requirements is satisfiable exactly when parallel requirements agree.
The orientation at the root may be fixed arbitrarily. -/
theorem exists_orientation_iff (T : ParentTree α) (requires : α → Bool → Prop)
    (rootBit : Bool) :
    (∃ o : α → Bool, o T.root = rootBit ∧
      ∀ v b, v ≠ T.root → requires v b → (o (T.parent v) ^^ o v) = b) ↔
    ∀ v b c, v ≠ T.root → requires v b → requires v c → b = c := by
  constructor
  · rintro ⟨o, _, ho⟩ v b c hv hb hc
    exact (ho v b hv hb).symm.trans (ho v c hv hc)
  · intro compatible
    classical
    let label (v : α) : Bool := if requires v true then true else false
    refine ⟨T.orient label rootBit, T.orient_root label rootBit, ?_⟩
    intro v b hv hb
    rw [T.orient_parent_xor label rootBit hv]
    by_cases h : requires v true
    · simpa [label, h] using compatible v true b hv h hb
    · cases b with
      | false => simp [label, h]
      | true => exact (h hb).elim

end ParentTree

/-- An edge-labelled walk, indexed by its start, end and XOR of all edge labels. -/
inductive SignedWalk {α : Type u} (edge : α → α → Bool → Prop) : α → α → Bool → Prop
  | nil (u : α) : SignedWalk edge u u false
  | cons {u v w : α} {sign tailSign : Bool} (head : edge u v sign)
      (tail : SignedWalk edge v w tailSign) : SignedWalk edge u w (sign ^^ tailSign)

namespace SignedWalk

variable {α : Type u} {edge : α → α → Bool → Prop} {u v : α} {sign : Bool}

/-- Any satisfying orientation fixes the total XOR along a walk. -/
theorem orientation_xor (walk : SignedWalk edge u v sign) (o : α → Bool)
    (satisfies : ∀ a b t, edge a b t → (o a ^^ o b) = t) :
    (o u ^^ o v) = sign := by
  induction walk with
  | nil a => exact Bool.xor_self (o a)
  | @cons a b c t s h _ ih =>
    rw [← satisfies a b t h, ← ih]
    cases o a <;> cases o b <;> cases o c <;> rfl

/-- A closed walk of odd parity certifies inconsistency. -/
theorem not_satisfiable_of_odd_closed_walk (walk : SignedWalk edge u u true) :
    ¬ ∃ o : α → Bool, ∀ a b t, edge a b t → (o a ^^ o b) = t := by
  rintro ⟨o, ho⟩
  have h := walk.orientation_xor o ho
  rw [Bool.xor_self] at h
  contradiction

end SignedWalk

namespace ParentTree

variable {α : Type u}

/-- The requirements on parent edges, read as an undirected signed relation. -/
def edgeRequires (T : ParentTree α) (constraint : α → Bool → Prop)
    (u v : α) (sign : Bool) : Prop :=
  (v ≠ T.root ∧ T.parent v = u ∧ constraint v sign) ∨
  (u ≠ T.root ∧ T.parent u = v ∧ constraint u sign)

/-- A signed tree with consistent requirements has no odd closed walk. -/
theorem no_odd_closed_walk (T : ParentTree α) (requires : α → Bool → Prop)
    (compatible : ∀ v b c, v ≠ T.root → requires v b → requires v c → b = c)
    (u : α) : ¬ SignedWalk (T.edgeRequires requires) u u true := by
  intro walk
  obtain ⟨o, _, satisfies⟩ :=
    (T.exists_orientation_iff requires false).mpr compatible
  apply walk.not_satisfiable_of_odd_closed_walk
  refine ⟨o, ?_⟩
  intro a b sign edge
  rcases edge with ⟨hv, rfl, hs⟩ | ⟨hv, rfl, hs⟩
  · exact satisfies b sign hv hs
  · rw [Bool.xor_comm]
    exact satisfies a sign hv hs

end ParentTree
end Tanglegrams
