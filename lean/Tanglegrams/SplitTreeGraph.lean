import Tanglegrams.ContourExtension
import Tanglegrams.SplitTree

namespace Tanglegrams

open scoped Sym2

namespace ParentTree

variable {V : Type} (T : ParentTree V)

/-- Read the parent relation as edges of a simple graph. -/
def graph : SimpleGraph V where
  Adj u v := (v ≠ T.root ∧ T.parent v = u) ∨ (u ≠ T.root ∧ T.parent u = v)
  symm.symm _ _ h := h.symm
  loopless := ⟨fun _ h => by
    rcases h with ⟨nonroot, eq⟩ | ⟨nonroot, eq⟩ <;>
      have order := T.parent_depth_lt nonroot <;> rw [eq] at order <;> exact (Nat.lt_irrefl _ order)⟩

theorem adj_parent {v : V} (nonroot : v ≠ T.root) : T.graph.Adj v (T.parent v) :=
  Or.inr ⟨nonroot, rfl⟩

private inductive Below (a : V) : V → Prop
  | here : Below a a
  | child {v : V} (nonroot : v ≠ T.root) : Below a (T.parent v) → Below a v

private theorem below_depth {a b : V} (down : T.Below a b) : T.depth a ≤ T.depth b := by
  induction down with
  | here => exact Nat.le_refl _
  | child h _ ih => exact ih.trans (T.parent_depth_lt h).le

private theorem below_parent_iff {a v : V} (different : v ≠ a) (nonroot : v ≠ T.root) :
    T.Below a v ↔ T.Below a (T.parent v) := by
  constructor
  · intro reaches
    cases reaches with
    | here => exact (different rfl).elim
    | child _ chain => exact chain
  · exact .child nonroot

private theorem parent_edge_isBridge {a : V} (nonroot : a ≠ T.root) :
    T.graph.IsBridge s(a, T.parent a) := by
  rw [SimpleGraph.isBridge_iff]
  rintro ⟨walk⟩
  have invariant {u v : V} (p : (T.graph.deleteEdges {s(a, T.parent a)}).Walk u v) :
      T.Below a u ↔ T.Below a v := by
    induction p with
    | nil => exact Iff.rfl
    | @cons u w v edge tail ih =>
      have ⟨edge, avoided⟩ := SimpleGraph.deleteEdges_adj.mp edge
      have step : T.Below a u ↔ T.Below a w := by
        rcases edge with ⟨nw, eq⟩ | ⟨nu, eq⟩
        · have distinct : w ≠ a := by
            intro same
            subst w
            exact avoided (eq ▸ (by simp [Sym2.eq_swap]))
          rw [← eq]
          exact (T.below_parent_iff distinct nw).symm
        · have distinct : u ≠ a := by
            intro same
            subst u
            apply avoided
            rw [← eq]
            exact Set.mem_singleton _
          rw [← eq]
          exact T.below_parent_iff distinct nu
      exact step.trans ih
  have below := T.below_depth ((invariant walk).mp .here)
  have above := T.parent_depth_lt nonroot
  omega

theorem isAcyclic_graph : T.graph.IsAcyclic := by
  rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
  intro u v edge
  rcases edge with ⟨nonroot, eq⟩ | ⟨nonroot, eq⟩
  · rw [← eq, Sym2.eq_swap]
    exact T.parent_edge_isBridge nonroot
  · rw [← eq]
    exact T.parent_edge_isBridge nonroot

private theorem reachable_root (v : V) : T.graph.Reachable v T.root := by
  by_cases root : v = T.root
  · subst v
    exact SimpleGraph.Reachable.rfl
  · exact (T.adj_parent root).reachable.trans (reachable_root (T.parent v))
termination_by T.depth v
decreasing_by exact T.parent_depth_lt root

theorem isTree_graph : T.graph.IsTree := by
  rw [SimpleGraph.isTree_iff, SimpleGraph.connected_iff]
  exact ⟨⟨fun u v => (T.reachable_root u).trans (T.reachable_root v).symm, ⟨T.root⟩⟩,
    T.isAcyclic_graph⟩

/-- Attach one outer leaf to the old root and take that leaf as root. -/
def withOuterRoot [DecidableEq V] : ParentTree (Option V) where
  root := none
  parent
    | none => none
    | some v => if v = T.root then none else some (T.parent v)
  depth
    | none => 0
    | some v => T.depth v + 1
  parent_depth_lt := by
    intro v nonroot
    cases v with
    | none => exact (nonroot rfl).elim
    | some v =>
      by_cases root : v = T.root
      · simp [root]
      · have lt := T.parent_depth_lt root
        simp [root, lt]

end ParentTree

namespace Tanglegram

/-- The common-split tree with a leaf at the original root. -/
noncomputable def commonSplitGraph (T : Tanglegram) : SimpleGraph (Option T.CommonClade) :=
  T.commonSplitTree.withOuterRoot.graph

theorem commonSplitGraph_isTree (T : Tanglegram) : T.commonSplitGraph.IsTree :=
  T.commonSplitTree.withOuterRoot.isTree_graph

end Tanglegram
end Tanglegrams
