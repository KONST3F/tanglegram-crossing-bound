import Mathlib.Combinatorics.SimpleGraph.Acyclic

namespace Tanglegrams

namespace UnbranchedPaths

variable {V : Type} {G : SimpleGraph V}

private theorem crossing_edge {u v : V} (walk : G.Walk u v) (inside : V → Prop)
    (first : inside u) (last : ¬ inside v) :
    ∃ a b, inside a ∧ ¬ inside b ∧ G.Adj a b := by
  classical
  induction walk with
  | nil => exact (last first).elim
  | @cons a b c edge tail ih =>
    by_cases next : inside b
    · exact ih next last
    · exact ⟨a, b, first, next, edge⟩

/-- A finite connected graph without a vertex incident to three distinct
branches has a simple path containing every vertex. -/
theorem exists_spanning_path [Fintype V] (connected : G.Connected)
    (noBranching : ∀ {v a b c : V}, G.Adj v a → G.Adj v b → G.Adj v c →
      a = b ∨ a = c ∨ b = c) : ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ ∀ w, w ∈ p.support := by
  classical
  have size {x y : V} {p : G.Walk x y} (simple : p.IsPath) : p.length < Fintype.card V := by
    have h := Finset.card_le_univ (s := p.support.toFinset)
    rw [List.toFinset_card_of_nodup simple.support_nodup, p.length_support] at h
    omega
  let possible := (Finset.range (Fintype.card V)).filter (fun n =>
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ p.length = n)
  have somePath : possible.Nonempty := by
    obtain ⟨v⟩ := connected.nonempty
    have nn := size (SimpleGraph.Walk.IsPath.nil (u := v) (G := G))
    exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr nn, ⟨v, v, .nil, by simp, rfl⟩⟩⟩
  obtain ⟨length, realizable, longest⟩ := Finset.exists_max_image possible id somePath
  obtain ⟨u, v, p, simple, eq⟩ := (Finset.mem_filter.mp realizable).2
  have maximal {x y : V} (q : G.Walk x y) (simpleQ : q.IsPath) : q.length ≤ p.length := by
    rw [eq]
    exact longest q.length (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (size simpleQ),
      ⟨x, y, q, simpleQ, rfl⟩⟩)
  refine ⟨u, v, p, simple, fun w => ?_⟩
  by_contra outside
  obtain ⟨a, b, onPath, away, adjacent⟩ := crossing_edge (connected u w).some (fun x => x ∈ p.support)
    p.start_mem_support outside
  by_cases atStart : a = u
  · subst a
    have extended : (p.reverse.concat adjacent).IsPath := simple.reverse.concat (by simpa using away) adjacent
    have longer := maximal _ extended
    rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_reverse] at longer
    omega
  by_cases atEnd : a = v
  · subst a
    have longer := maximal _ (simple.concat away adjacent)
    rw [SimpleGraph.Walk.length_concat] at longer
    omega
  obtain ⟨i, inRange, atI⟩ : ∃ i ≤ p.length, p.getVert i = a := by
    let i := p.support.idxOf a
    have bound := List.idxOf_lt_length_of_mem onPath
    rw [p.length_support] at bound
    exact ⟨i, by omega, p.getVert_support_idxOf onPath⟩
  have pos : 0 < i := by
    by_contra! hz
    have zero : i = 0 := by omega
    rw [zero, p.getVert_zero] at atI
    exact atStart atI.symm
  have lt : i < p.length := by
    by_contra! hlast
    have full : i = p.length := by omega
    rw [full, p.getVert_length] at atI
    exact atEnd atI.symm
  let left := p.getVert (i - 1)
  let right := p.getVert (i + 1)
  have leftAdj : G.Adj a left := by
    have h := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [show i - 1 + 1 = i by omega, atI] at h
    exact h.symm
  have rightAdj : G.Adj a right := by
    have h := p.adj_getVert_succ lt
    rwa [atI] at h
  rcases noBranching leftAdj rightAdj adjacent with same | same | same
  · have eq := simple.getVert_injOn (show i - 1 ≤ p.length by omega)
      (show i + 1 ≤ p.length by omega) same
    omega
  · exact away (same ▸ p.getVert_mem_support (i - 1))
  · exact away (same ▸ p.getVert_mem_support (i + 1))

/-- Vertices lying on simple paths between marked vertices. -/
def pathSpan (G : SimpleGraph V) (marked : Set V) : Set V :=
  {v | ∃ a ∈ marked, ∃ b ∈ marked, ∃ p : G.Walk a b, p.IsPath ∧ v ∈ p.support}

private theorem mem_pathSpan_of_marked {marked : Set V} {v : V} (hv : v ∈ marked) :
    v ∈ pathSpan G marked :=
  ⟨v, hv, v, hv, .nil, SimpleGraph.Walk.IsPath.nil, by simp⟩

/-- From a span vertex, the direction away from an adjacent vertex contains a
mark. On a witnessing simple path, at least one endpoint can be reached without
passing through that neighbour. -/
theorem marked_in_direction {marked : Set V} {v w : V} (adjacent : G.Adj v w)
    (span : w ∈ pathSpan G marked) :
    ∃ x ∈ marked, ∃ p : G.Walk w x, p.IsPath ∧ v ∉ p.support := by
  classical
  obtain ⟨a, ma, b, mb, p, simple, onPath⟩ := span
  obtain ⟨pre, suffix, simplePrefix, simpleSuffix, eq⟩ := simple.mem_support_iff_exists_append.mp onPath
  by_cases outside : v ∉ pre.support
  · exact ⟨a, ma, pre.reverse, simplePrefix.reverse, by simpa using outside⟩
  · refine ⟨b, mb, suffix, simpleSuffix, fun onSuffix => ?_⟩
    exact ((eq ▸ simple).ne_of_mem_support_of_append adjacent.ne (Classical.not_not.mp outside) onSuffix) rfl

theorem connected_pathSpan (connected : G.Connected) {marked : Set V} (nonempty : marked.Nonempty) :
    (G.induce (pathSpan G marked)).Connected := by
  classical
  obtain ⟨root, markRoot⟩ := nonempty
  let r : pathSpan G marked := ⟨root, mem_pathSpan_of_marked markRoot⟩
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨r, fun v => ?_⟩
  obtain ⟨a, ma, b, mb, walk, simple, onWalk⟩ := v.property
  obtain ⟨base, baseSimple⟩ := connected.exists_isPath root a
  have onBase : ∀ x ∈ base.support, x ∈ pathSpan G marked :=
    fun x hx => ⟨root, markRoot, a, ma, base, baseSimple, hx⟩
  have onFirst : ∀ x ∈ (walk.takeUntil v.val onWalk).support, x ∈ pathSpan G marked :=
    fun x hx => ⟨a, ma, b, mb, walk, simple, walk.support_takeUntil_subset_support onWalk hx⟩
  exact (base.induce _ onBase).reachable.trans ((walk.takeUntil v.val onWalk).induce _ onFirst).reachable

/-- When the subtree spanned by the marked positions has no branching,
one simple path of the original tree passes through all marked positions. -/
theorem exists_path_covering_marks [Fintype V] (connected : G.Connected)
    {marked : Set V} (nonempty : marked.Nonempty)
    (noBranching : ∀ {v a b c : V}, v ∈ pathSpan G marked → a ∈ pathSpan G marked →
      b ∈ pathSpan G marked → c ∈ pathSpan G marked →
      G.Adj v a → G.Adj v b → G.Adj v c → a = b ∨ a = c ∨ b = c) :
    ∃ u v, ∃ p : G.Walk u v, p.IsPath ∧ ∀ x ∈ marked, x ∈ p.support := by
  classical
  let H := G.induce (pathSpan G marked)
  have degree {v a b c : pathSpan G marked} (ha : H.Adj v a) (hb : H.Adj v b) (hc : H.Adj v c) :
      a = b ∨ a = c ∨ b = c := by
    rcases noBranching v.property a.property b.property c.property ha hb hc with e | e | e
    · exact Or.inl (Subtype.ext e)
    · exact Or.inr (Or.inl (Subtype.ext e))
    · exact Or.inr (Or.inr (Subtype.ext e))
  obtain ⟨u, v, q, simple, spans⟩ := exists_spanning_path (connected_pathSpan connected nonempty) degree
  let embed : H →g G := (SimpleGraph.Embedding.induce (pathSpan G marked)).toHom
  exact ⟨embed u, embed v, q.map embed, simple.map (show Function.Injective embed from Subtype.val_injective), fun x hx => by
    rw [SimpleGraph.Walk.support_map]
    exact List.mem_map.mpr ⟨⟨x, mem_pathSpan_of_marked hx⟩, spans _, rfl⟩⟩

end UnbranchedPaths
end Tanglegrams
