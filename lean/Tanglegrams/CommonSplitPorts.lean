import Tanglegrams.LocalCladeGeometry
import Tanglegrams.SplitTreeGraph

namespace Tanglegrams

namespace Tanglegram

theorem commonSplitTree_parent_of_child (T : Tanglegram) (C D : T.CommonClade)
    (child : D.val ∈ T.localChildren C.val) : T.commonSplitTree.parent D = C := by
  obtain ⟨_, proper, maximal⟩ := mem_localChildren.mp child
  have node : D ≠ T.cladeRoot := by
    intro eq
    rw [eq] at proper
    exact (not_lt_of_ge (Finset.card_le_card (T.clade_subset_root C))) (Finset.card_lt_card proper)
  change (if h : D = T.cladeRoot then T.cladeRoot else Classical.choose (T.exists_least_superclade D h)) = C
  rw [dite_eq_right node]
  let P := Classical.choose (T.exists_least_superclade D node)
  have hP := Classical.choose_spec (T.exists_least_superclade D node)
  have subset := hP.2 C proper
  apply Subtype.ext
  by_contra ne
  exact maximal P.val P.property hP.1 (subset.ssubset_of_ne ne)

theorem commonSplitGraph_adj_child (T : Tanglegram) (C D : T.CommonClade)
    (child : D.val ∈ T.localChildren C.val) : T.commonSplitGraph.Adj (some C) (some D) := by
  have hparent := T.commonSplitTree_parent_of_child C D child
  have proper := (mem_localChildren.mp child).2.1
  have notRoot : D ≠ T.cladeRoot := by
    intro eq
    rw [eq] at proper
    exact (not_lt_of_ge (Finset.card_le_card (T.clade_subset_root C))) (Finset.card_lt_card proper)
  change T.commonSplitTree.withOuterRoot.graph.Adj (some C) (some D)
  have eq : T.commonSplitTree.withOuterRoot.parent (some D) = some C := by
    change (if D = T.cladeRoot then none else some (T.commonSplitTree.parent D)) = some C
    simp [notRoot, hparent]
  rw [← eq]
  exact (T.commonSplitTree.withOuterRoot.adj_parent (v := some D) (by simp [ParentTree.withOuterRoot])).symm

/-- A contour reaching a degree-one vertex of the common-split tree reaches
either the root leaf or a singleton clade. -/
theorem commonSplitGraph_terminal (T : Tanglegram) {v prev : Option T.CommonClade}
    (terminal : ∀ w, T.commonSplitGraph.Adj v w → w = prev) :
    v = none ∨ ∃ C : T.CommonClade, v = some C ∧ C.val.card = 1 := by
  cases v with
  | none => exact Or.inl rfl
  | some C =>
    right
    have nonempty := PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp C.property).1
    refine ⟨C, rfl, Nat.le_antisymm ?_ (Finset.card_pos.mpr nonempty)⟩
    by_contra! internal
    obtain ⟨x, hx⟩ := nonempty
    obtain ⟨D, child, _⟩ := localChildren_cover C.property internal hx
    let node : T.CommonClade := ⟨D, (mem_localChildren.mp child).1⟩
    let U := T.commonSplitTree.withOuterRoot
    have below : T.commonSplitGraph.Adj (some C) (some node) :=
      T.commonSplitGraph_adj_child C node child
    have above : T.commonSplitGraph.Adj (some C) (U.parent (some C)) := U.adj_parent (by simp [U, ParentTree.withOuterRoot])
    have same := (terminal _ above).trans (terminal _ below).symm
    have rise := U.parent_depth_lt (v := some C) (by simp [U, ParentTree.withOuterRoot])
    have fall := U.parent_depth_lt (v := some node) (by simp [U, ParentTree.withOuterRoot])
    have parentNode : U.parent (some node) = some C := by
      have notRoot : node ≠ T.cladeRoot := by
        intro eq
        have proper := (mem_localChildren.mp child).2.1
        change node.val ⊂ C.val at proper
        rw [eq] at proper
        exact (not_lt_of_ge (Finset.card_le_card (T.clade_subset_root C))) (Finset.card_lt_card proper)
      change (if node = T.cladeRoot then none else some (T.commonSplitTree.parent node)) = some C
      simp [notRoot, T.commonSplitTree_parent_of_child C node child]
    rw [same] at rise
    rw [parentNode] at fall
    omega

theorem commonSplitGraph_extend_to_terminal (T : Tanglegram)
    (turn : Option T.CommonClade → Option T.CommonClade → Option T.CommonClade → Prop)
    (continues : ∀ {prev curr}, T.commonSplitGraph.Adj prev curr →
      (∃ next, T.commonSplitGraph.Adj curr next ∧ next ≠ prev) →
      ∃ next, T.commonSplitGraph.Adj curr next ∧ next ≠ prev ∧ turn prev curr next)
    {a b} (p : T.commonSplitGraph.Walk a b) (simple : p.IsPath) (nonempty : 0 < p.length)
    (follows : Contour.Follows turn p) :
    ∃ c, ∃ q : T.commonSplitGraph.Walk a c, q.IsPath ∧ Contour.Follows turn q ∧
      p.support <+: q.support ∧ (c = none ∨ ∃ C : T.CommonClade, c = some C ∧ C.val.card = 1) := by
  classical
  let _ : Fintype T.CommonClade := Fintype.ofFinset T.commonClades (fun _ => Iff.rfl)
  obtain ⟨c, q, simple, follows, contains, terminal⟩ :=
    Contour.extend_to_leaf turn T.commonSplitGraph_isTree.isAcyclic continues p simple nonempty follows
  exact ⟨c, q, simple, follows, contains, T.commonSplitGraph_terminal terminal⟩

end Tanglegram
end Tanglegrams
