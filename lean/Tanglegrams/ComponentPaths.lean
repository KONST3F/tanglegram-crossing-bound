import Tanglegrams.SplitDirections

namespace Tanglegrams

namespace UnbranchedPaths

variable {V : Type} {G : SimpleGraph V} {marked : Set V}

/-- A simple path whose support is precisely the span, with both endpoints marked. -/
structure ExactMarkedPath (G : SimpleGraph V) (marked : Set V) where
  start : V
  finish : V
  walk : G.Walk start finish
  simple : walk.IsPath
  start_marked : start ∈ marked
  finish_marked : finish ∈ marked
  support_iff : ∀ x, x ∈ walk.support ↔ x ∈ pathSpan G marked

/-- Trim a covering path down to the span. In a tree, the result covers every
path between marks since each such simple path is unique. -/
theorem exists_exact_marked_path (acyclic : G.IsAcyclic) (nonempty : marked.Nonempty)
    (covers : ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ marked, x ∈ p.support) :
    Nonempty (ExactMarkedPath G marked) := by
  classical
  let usable (n : Nat) := ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧
    (∀ x ∈ marked, x ∈ p.support) ∧ p.length = n
  have somePath : ∃ n, usable n := by
    obtain ⟨u, v, p, simple, covers⟩ := covers
    exact ⟨p.length, u, v, p, simple, covers, rfl⟩
  obtain ⟨u, v, p, simple, retains, lengthEq⟩ := Nat.find_spec somePath
  have minimal {x y : V} (q : G.Walk x y) (simpleQ : q.IsPath)
      (keeps : ∀ t ∈ marked, t ∈ q.support) : p.length ≤ q.length := by
    rw [lengthEq]
    exact Nat.find_min' somePath ⟨x, y, q, simpleQ, keeps, rfl⟩
  have endpoints : u ∈ marked ∧ v ∈ marked := by
    by_cases emptyPath : p.Nil
    · obtain ⟨x, mark⟩ := nonempty
      have one : u = x := by
        have h := retains x mark
        cases p with
        | nil => simpa [eq_comm] using h
        | cons h q => simp at emptyPath
      have same := simple.nil_iff_eq.mp emptyPath
      exact ⟨one.symm ▸ mark, same ▸ one.symm ▸ mark⟩
    · constructor
      · by_contra unmarked
        have shorter := minimal p.tail simple.tail (fun x mx => by
          have h := retains x mx
          rw [← p.cons_support_tail emptyPath] at h
          exact (List.mem_cons.mp h).resolve_left (fun eq => unmarked (eq ▸ mx)))
        have hlength := p.length_tail_add_one emptyPath
        omega
      · by_contra unmarked
        have shorter := minimal p.dropLast simple.dropLast (fun x mx => by
          have h := retains x mx
          rw [← p.support_dropLast_concat emptyPath] at h
          exact (List.mem_append.mp h).resolve_right (fun here => by
            have eq : x = v := by simpa using here
            exact unmarked (eq ▸ mx)))
        have hlength := p.length_dropLast_add_one emptyPath
        omega
  refine ⟨⟨u, v, p, simple, endpoints.1, endpoints.2, fun x => ?_⟩⟩
  constructor
  · intro here
    exact ⟨u, endpoints.1, v, endpoints.2, p, simple, here⟩
  · rintro ⟨a, aMarked, b, bMarked, q, simpleQ, here⟩
    let first := p.takeUntil a (retains a aMarked)
    let second := p.takeUntil b (retains b bMarked)
    let joined := first.reverse.append second
    have same : joined.bypass = q := congrArg Subtype.val (@Subsingleton.elim _ (acyclic.subsingleton_path a b)
      (⟨joined.bypass, joined.bypass_isPath⟩ : G.Path a b) ⟨q, simpleQ⟩)
    have onJoined := joined.support_bypass_subset_support (same.symm ▸ here)
    rcases (first.reverse.mem_support_append_iff second).mp onJoined with onFirst | onSecond
    · exact p.support_takeUntil_subset_support (retains a aMarked) (by simpa using onFirst)
    · exact p.support_takeUntil_subset_support (retains b bMarked) onSecond

namespace ExactMarkedPath

variable (p : ExactMarkedPath G marked)

theorem mark_on_path {v : V} (mark : v ∈ marked) : v ∈ p.walk.support :=
  (p.support_iff v).mpr ⟨v, mark, v, mark, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- A component supported at a single point has no path edges. -/
theorem nil_iff_marked_singleton : p.walk.Nil ↔ marked = {p.start} := by
  constructor
  · intro emptyPath
    ext v
    constructor
    · intro mark
      have here := p.mark_on_path mark
      obtain ⟨start, finish, walk, _, _, _, _⟩ := p
      cases walk with
      | nil => simpa using here
      | cons edge tail => simp at emptyPath
    · intro eq
      exact (Set.mem_singleton_iff.mp eq).symm ▸ p.start_marked
  · intro single
    apply p.simple.nil_iff_eq.mpr
    have endAtStart : p.finish ∈ ({p.start} : Set V) := single ▸ p.finish_marked
    exact (Set.mem_singleton_iff.mp endAtStart).symm

theorem interior_two_neighbours {v : V} (present : v ∈ p.walk.support)
    (notStart : v ≠ p.start) (notFinish : v ≠ p.finish) :
    ∃ a b, a ∈ p.walk.support ∧ b ∈ p.walk.support ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b := by
  classical
  let i := p.walk.support.idxOf v
  have bound : i ≤ p.walk.length := by
    have rank := List.idxOf_lt_length_of_mem present
    rw [p.walk.length_support] at rank
    exact Nat.le_of_lt_succ rank
  have vertex : p.walk.getVert i = v := p.walk.getVert_support_idxOf present
  have nonzero : i ≠ 0 := by
    intro zero
    rw [zero, p.walk.getVert_zero] at vertex
    exact notStart vertex.symm
  have notFull : i ≠ p.walk.length := by
    intro full
    rw [full, p.walk.getVert_length] at vertex
    exact notFinish vertex.symm
  let a := p.walk.getVert (i - 1)
  let b := p.walk.getVert (i + 1)
  have before : G.Adj v a := by
    have edge := p.walk.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, vertex] at edge
    exact edge.symm
  have after : G.Adj v b := by
    have edge := p.walk.adj_getVert_succ (i := i) (by omega)
    rwa [vertex] at edge
  exact ⟨a, b, p.walk.getVert_mem_support _, p.walk.getVert_mem_support _, before, after, fun h => by
    have eq := p.simple.getVert_injOn (show i - 1 ≤ p.walk.length by omega)
      (show i + 1 ≤ p.walk.length by omega) h
    omega⟩

theorem unmarked_two_neighbours {v : V} (present : v ∈ p.walk.support) (unmarked : v ∉ marked) :
    ∃ a b, a ∈ p.walk.support ∧ b ∈ p.walk.support ∧ G.Adj v a ∧ G.Adj v b ∧ a ≠ b :=
  p.interior_two_neighbours present (fun eq => unmarked (eq.symm ▸ p.start_marked))
    (fun eq => unmarked (eq.symm ▸ p.finish_marked))

/-- A vertex of the path with at most one possible neighbour on it is a marked endpoint. -/
theorem endpoint_of_single_neighbour {v w : V} (present : v ∈ p.walk.support)
    (neighbour : ∀ x ∈ p.walk.support, G.Adj v x → x = w) : v = p.start ∨ v = p.finish := by
  by_contra! internal
  obtain ⟨a, b, aIn, bIn, va, vb, different⟩ := p.interior_two_neighbours present internal.1 internal.2
  exact different ((neighbour a aIn va).trans (neighbour b bIn vb).symm)

theorem marked_of_single_neighbour {v w : V} (present : v ∈ p.walk.support)
    (neighbour : ∀ x ∈ p.walk.support, G.Adj v x → x = w) : v ∈ marked := by
  rcases p.endpoint_of_single_neighbour present neighbour with rfl | rfl
  · exact p.start_marked
  · exact p.finish_marked

end ExactMarkedPath
end UnbranchedPaths

namespace ProtectedPair

variable {T : Tanglegram} {kept : Finset Nat} (pair : ProtectedPair T kept)

abbrev ComponentPath (inside : kept ⊆ T.labels) (a : pair.BushVertex) :=
  UnbranchedPaths.ExactMarkedPath (pair.skeletonPair inside).subdividedSplitGraph (pair.componentPositions inside a)

theorem clean_component_exact_split_path (inside : kept ⊆ T.labels)
    (clean : ∀ a ∈ kept, a ∉ T.dirtyLabels) (a : pair.BushVertex) : Nonempty (pair.ComponentPath inside a) :=
  UnbranchedPaths.exists_exact_marked_path (pair.skeletonPair inside).subdividedSplitGraph_isTree.isAcyclic
    ⟨pair.bushPosition inside a, a, .refl a, rfl⟩ (pair.clean_component_has_split_path inside clean a)

theorem ComponentPath.real_vertices_large {pair : ProtectedPair T kept} {inside : kept ⊆ T.labels}
    {a : pair.BushVertex} (p : pair.ComponentPath inside a) (C : (pair.skeletonPair inside).CommonClade)
    (here : Sum.inl (some C) ∈ p.walk.support) : 1 < C.val.card := by
  let S := pair.skeletonPair inside
  by_contra! small
  have uniqueUp : ∀ x ∈ p.walk.support, S.subdividedSplitGraph.Adj (.inl (some C)) x →
      x = S.lowerMidpoint C := by
    intro x _ adjacent
    rcases S.real_neighbour C x adjacent with eq | ⟨D, child, _⟩
    · exact eq
    · have proper := (Tanglegram.mem_localChildren.mp child).2.1
      have positive := Finset.card_pos.mpr (PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp D.property).1)
      have less := Finset.card_lt_card proper
      omega
  obtain ⟨b, _, attachment⟩ := p.marked_of_single_neighbour here uniqueUp
  change (pair.bushPlacement inside b).position = _ at attachment
  generalize pair.bushPlacement inside b = placement at attachment
  cases placement with
  | virtualRoot equal => simp [Tanglegram.CladePlacement.position] at attachment
  | commonEdge D equal proper => simp [Tanglegram.CladePlacement.position] at attachment
  | privateSplit cover large size proper expanded =>
    have same : cover.clade = C := Option.some.inj (Sum.inl.inj attachment)
    rw [same] at large
    omega

theorem ComponentPath.avoids_virtual_root {pair : ProtectedPair T kept} {inside : kept ⊆ T.labels}
    {a : pair.BushVertex} (p : pair.ComponentPath inside a) :
    (Sum.inl none : (pair.skeletonPair inside).SplitPosition) ∉ p.walk.support := by
  intro here
  let S := pair.skeletonPair inside
  have uniqueNeighbour : ∀ x ∈ p.walk.support, S.subdividedSplitGraph.Adj (.inl none) x →
      x = S.lowerMidpoint S.cladeRoot := fun x _ edge => S.virtual_root_neighbour x edge
  obtain ⟨b, _, attachment⟩ := p.marked_of_single_neighbour here uniqueNeighbour
  change (pair.bushPlacement inside b).position = _ at attachment
  generalize pair.bushPlacement inside b = placement at attachment
  cases placement <;> simp [Tanglegram.CladePlacement.position] at attachment

end ProtectedPair
end Tanglegrams
