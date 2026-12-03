import Mathlib

namespace Tanglegrams

namespace Gaps

variable {α ι : Type*} [DecidableEq α]

private theorem eq_pair_of_card_two {s : Finset α} {a b : α}
    (hs : s.card = 2) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b) :
    s = {a, b} := by
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rcases (show x = a ∨ x = b by simpa using hx) with rfl | rfl
    · exact ha
    · exact hb
  · simp [hab, hs]

private theorem exists_other_of_card_two {s : Finset α} {a : α}
    (hs : s.card = 2) (ha : a ∈ s) :
    ∃ b, a ≠ b ∧ s = {a, b} := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hs
  rcases (show a = x ∨ a = y by simpa using ha) with rfl | rfl
  · exact ⟨y, hxy, rfl⟩
  · exact ⟨x, hxy.symm, Finset.pair_comm _ _⟩

/-- Three branches with all three pairs of gaps admit no common gap. -/
theorem no_common_gap_of_three_branches {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ¬ ∃ x, x ∈ ({a, b} : Finset α) ∧ x ∈ ({a, c} : Finset α) ∧
      x ∈ ({b, c} : Finset α) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rintro ⟨x, hAB, hAC, hBC⟩
  rcases hAB with rfl | rfl
  · exact hBC.elim hab hac
  · exact hAC.elim hab.symm hbc

/-- Joining two components to a block on one branch prevents a common gap
whenever the components reach blocks on the other two branches. -/
theorem no_common_gap_after_joining_branches {G : SimpleGraph ι}
    {pairs : ι → Finset α} {l r u v : ι} {a b c : α}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hlink : G.Adj l r) (hu : G.Reachable l u) (hv : G.Reachable r v)
    (hl : pairs l = {a, b}) (hU : pairs u = {a, c}) (hV : pairs v = {b, c}) :
    ¬ ∃ x, ∀ i, G.Reachable l i → x ∈ pairs i := by
  rintro ⟨x, hx⟩
  apply no_common_gap_of_three_branches hab hac hbc
  refine ⟨x, ?_, ?_, ?_⟩
  · exact hl ▸ hx l ⟨.nil⟩
  · exact hU ▸ hx u hu
  · exact hV ▸ hx v (hlink.reachable.trans hv)

/-- An indexed family of pairs with all pairwise intersections nonempty and empty
total intersection consists of the three sides of a triangle, with all sides present. -/
theorem triangle_of_pairwise_overlap {pairs : ι → Finset α} (i₀ : ι)
    (hcard : ∀ i, (pairs i).card = 2)
    (hoverlap : ∀ i j, ∃ x, x ∈ pairs i ∧ x ∈ pairs j)
    (hno : ¬ ∃ x, ∀ i, x ∈ pairs i) :
    ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∃ i, pairs i = {a, b}) ∧ (∃ i, pairs i = {a, c}) ∧
      (∃ i, pairs i = {b, c}) ∧
      ∀ i, pairs i = {a, b} ∨ pairs i = {a, c} ∨ pairs i = {b, c} := by
  classical
  have hmissing (x : α) : ∃ i, x ∉ pairs i := by
    by_contra hn
    push Not at hn
    exact hno ⟨x, hn⟩
  obtain ⟨a, b, hab, hA⟩ := Finset.card_eq_two.mp (hcard i₀)
  obtain ⟨iB, hbB⟩ := hmissing b
  obtain ⟨x, hxA, hxB⟩ := hoverlap i₀ iB
  have haB : a ∈ pairs iB := by
    rcases (show x = a ∨ x = b by simpa [hA] using hxA) with rfl | rfl
    · exact hxB
    · exact (hbB hxB).elim
  obtain ⟨c, hac, hB⟩ := exists_other_of_card_two (hcard iB) haB
  have hbc : b ≠ c := by
    intro h
    exact hbB (by simp [hB, h])
  obtain ⟨iC, haC⟩ := hmissing a
  obtain ⟨x, hxA, hxC⟩ := hoverlap i₀ iC
  have hbC : b ∈ pairs iC := by
    rcases (show x = a ∨ x = b by simpa [hA] using hxA) with rfl | rfl
    · exact (haC hxC).elim
    · exact hxC
  obtain ⟨x, hxB, hxC⟩ := hoverlap iB iC
  have hcC : c ∈ pairs iC := by
    rcases (show x = a ∨ x = c by simpa [hB] using hxB) with rfl | rfl
    · exact (haC hxC).elim
    · exact hxC
  have hC := eq_pair_of_card_two (hcard iC) hbC hcC hbc
  refine ⟨a, b, c, hab, hac, hbc, ⟨i₀, hA⟩, ⟨iB, hB⟩, ⟨iC, hC⟩, ?_⟩
  intro i
  by_cases hai : a ∈ pairs i
  · obtain ⟨x, hxC, hxi⟩ := hoverlap iC i
    rcases (show x = b ∨ x = c by simpa [hC] using hxC) with rfl | rfl
    · exact Or.inl (eq_pair_of_card_two (hcard i) hai hxi hab)
    · exact Or.inr (Or.inl (eq_pair_of_card_two (hcard i) hai hxi hac))
  · obtain ⟨x, hxA, hxi⟩ := hoverlap i₀ i
    have hbi : b ∈ pairs i := by
      rcases (show x = a ∨ x = b by simpa [hA] using hxA) with rfl | rfl
      · exact (hai hxi).elim
      · exact hxi
    obtain ⟨x, hxB, hxi⟩ := hoverlap iB i
    have hci : c ∈ pairs i := by
      rcases (show x = a ∨ x = c by simpa [hB] using hxB) with rfl | rfl
      · exact (hai hxi).elim
      · exact hxi
    exact Or.inr (Or.inr (eq_pair_of_card_two (hcard i) hbi hci hbc))

omit [DecidableEq α] in
private theorem eq_along_walk {G : SimpleGraph ι} {colors : ι → Finset α}
    (hmono : ∀ u v, G.Adj u v → colors u = colors v) {u v : ι}
    (p : G.Walk u v) : colors u = colors v := by
  induction p with
  | nil => rfl
  | cons h _ ih => exact (hmono _ _ h).trans ih

/-- In a connected component of the hanging-block graph, empty intersection
is witnessed on the vertices of a simple path. -/
theorem exists_obstructing_path {G : SimpleGraph ι} (hconn : G.Preconnected)
    {pairs : ι → Finset α} (i₀ : ι) (hcard : ∀ i, (pairs i).card = 2)
    (hno : ¬ ∃ x, ∀ i, x ∈ pairs i) :
    ∃ u v, ∃ p : G.Walk u v,
      p.IsPath ∧ ¬ ∃ x, ∀ i ∈ p.support, x ∈ pairs i := by
  classical
  by_cases hoverlap : ∀ i j, ∃ x, x ∈ pairs i ∧ x ∈ pairs j
  · obtain ⟨a, b, c, hab, hac, hbc, ⟨iA, hA⟩, ⟨iB, hB⟩, ⟨iC, hC⟩, htypes⟩ :=
      triangle_of_pairwise_overlap i₀ hcard hoverlap hno
    have hAB : ({a, b} : Finset α) ≠ {a, c} := by
      intro heq
      have hb : b ∈ ({a, c} : Finset α) := heq ▸ by simp
      simp [hab.symm, hbc] at hb
    have hAC : ({a, b} : Finset α) ≠ {b, c} := by
      intro heq
      have ha : a ∈ ({b, c} : Finset α) := heq ▸ by simp
      simp [hab, hac] at ha
    have hBC : ({a, c} : Finset α) ≠ {b, c} := by
      intro heq
      have ha : a ∈ ({b, c} : Finset α) := heq ▸ by simp
      simp [hab, hac] at ha
    have hEdge : ∃ u v, G.Adj u v ∧ pairs u ≠ pairs v := by
      by_contra! h
      obtain ⟨p⟩ := hconn iA iB
      exact hAB (hA ▸ hB ▸ eq_along_walk h p)
    obtain ⟨u, v, huv, hne⟩ := hEdge
    have hThird : ∃ w, pairs w ≠ pairs u ∧ pairs w ≠ pairs v := by
      by_contra! h
      have ha := h iA
      have hb := h iB
      have hc := h iC
      grind
    obtain ⟨w, hwu, hwv⟩ := hThird
    have hFinish {s t : ι} {p : G.Walk s t}
        (hu : u ∈ p.support) (hv : v ∈ p.support) (hw : w ∈ p.support) :
        ¬ ∃ x, ∀ i ∈ p.support, x ∈ pairs i := by
      rintro ⟨x, hx⟩
      have hu' := hx u hu
      have hv' := hx v hv
      have hw' := hx w hw
      have hAll : x ∈ ({a, b} : Finset α) ∧ x ∈ ({a, c} : Finset α) ∧
          x ∈ ({b, c} : Finset α) := by
        rcases htypes u with hU | hU | hU <;>
          rcases htypes v with hV | hV | hV <;>
          rcases htypes w with hW | hW | hW <;> grind
      exact no_common_gap_of_three_branches hab hac hbc ⟨x, hAll⟩
    obtain ⟨p⟩ := hconn w u
    let q := p.bypass
    have hq : q.IsPath := p.bypass_isPath
    by_cases hv : v ∈ q.support
    · exact ⟨w, u, q, hq, hFinish q.end_mem_support hv q.start_mem_support⟩
    · exact ⟨w, v, q.concat huv, hq.concat hv huv,
        hFinish (q.support_subset_support_concat huv q.end_mem_support)
          (q.concat huv).end_mem_support (q.concat huv).start_mem_support⟩
  · push Not at hoverlap
    obtain ⟨u, v, huv⟩ := hoverlap
    obtain ⟨p⟩ := hconn u v
    refine ⟨u, v, p.bypass, p.bypass_isPath, ?_⟩
    rintro ⟨x, hx⟩
    exact huv x (hx u p.bypass.start_mem_support) (hx v p.bypass.end_mem_support)

/-- A shortest such path exists, even when the vertex type is not finite. -/
theorem exists_shortest_obstructing_path {G : SimpleGraph ι} (hconn : G.Preconnected)
    {pairs : ι → Finset α} (i₀ : ι) (hcard : ∀ i, (pairs i).card = 2)
    (hno : ¬ ∃ x, ∀ i, x ∈ pairs i) :
    ∃ u v, ∃ p : G.Walk u v,
      p.IsPath ∧ (¬ ∃ x, ∀ i ∈ p.support, x ∈ pairs i) ∧
      ∀ s t (q : G.Walk s t), q.IsPath →
        (¬ ∃ x, ∀ i ∈ q.support, x ∈ pairs i) → p.length ≤ q.length := by
  classical
  let candidate (n : ℕ) := ∃ u v, ∃ p : G.Walk u v,
    p.length = n ∧ p.IsPath ∧ ¬ ∃ x, ∀ i ∈ p.support, x ∈ pairs i
  have hex : ∃ n, candidate n := by
    obtain ⟨u, v, p, hp, hn⟩ := exists_obstructing_path hconn i₀ hcard hno
    exact ⟨p.length, u, v, p, rfl, hp, hn⟩
  obtain ⟨u, v, p, hlen, hp, hn⟩ := Nat.find_spec hex
  refine ⟨u, v, p, hp, hn, ?_⟩
  intro s t q hq hqn
  rw [hlen]
  exact Nat.find_min' hex ⟨s, t, q, rfl, hq, hqn⟩

/-- The interior of a shortest obstructing path has the same pair of gaps at
every vertex. The hypotheses record that deleting either endpoint yields a gap. -/
theorem interior_pairs_of_endpoint_deletion {left right : Finset α}
    {interior : ι → Finset α}
    (hcard : ∀ i, (interior i).card = 2)
    (hremoveLeft : ∃ p, p ∈ right ∧ ∀ i, p ∈ interior i)
    (hremoveRight : ∃ q, q ∈ left ∧ ∀ i, q ∈ interior i)
    (hno : ¬ ∃ x, x ∈ left ∧ x ∈ right ∧ ∀ i, x ∈ interior i) :
    ∃ p q, p ≠ q ∧ p ∉ left ∧ q ∉ right ∧ ∀ i, interior i = {p, q} := by
  obtain ⟨p, hpRight, hpInt⟩ := hremoveLeft
  obtain ⟨q, hqLeft, hqInt⟩ := hremoveRight
  have hpLeft : p ∉ left := fun hp => hno ⟨p, hp, hpRight, hpInt⟩
  have hqRight : q ∉ right := fun hq => hno ⟨q, hqLeft, hq, hqInt⟩
  have hpq : p ≠ q := by
    intro h
    exact hpLeft (h ▸ hqLeft)
  exact ⟨p, q, hpq, hpLeft, hqRight,
    fun i => eq_pair_of_card_two (hcard i) (hpInt i) (hqInt i) hpq⟩

/-- On a nonempty shortest obstructing path, the interior pairs coincide while
each endpoint excludes the gap supplied by the opposite truncation. -/
theorem interior_pairs_of_shortest_path {G : SimpleGraph ι} {u v : ι}
    {pairs : ι → Finset α} (p : G.Walk u v) (hp : p.IsPath) (hnotnil : ¬ p.Nil)
    (hcard : ∀ i, (pairs i).card = 2)
    (hno : ¬ ∃ x, ∀ i ∈ p.support, x ∈ pairs i)
    (hmin : ∀ s t (q : G.Walk s t), q.IsPath →
      (¬ ∃ x, ∀ i ∈ q.support, x ∈ pairs i) → p.length ≤ q.length) :
    ∃ a b, a ≠ b ∧ a ∉ pairs u ∧ b ∉ pairs v ∧
      ∀ i ∈ p.support, i ≠ u → i ≠ v → pairs i = {a, b} := by
  have hleft : ∃ x, ∀ i ∈ p.tail.support, x ∈ pairs i := by
    by_contra hn
    have hle := hmin _ _ p.tail hp.tail hn
    have hlen := p.length_tail_add_one hnotnil
    omega
  have hright : ∃ x, ∀ i ∈ p.dropLast.support, x ∈ pairs i := by
    by_contra hn
    have hle := hmin _ _ p.dropLast hp.dropLast hn
    have hlen := p.length_dropLast_add_one hnotnil
    omega
  let Interior := {i : ι // i ∈ p.support ∧ i ≠ u ∧ i ≠ v}
  have htail (i : Interior) : i.val ∈ p.tail.support := by
    have heq := congrArg (fun l : List ι => i.val ∈ l) (p.cons_support_tail hnotnil)
    have hi := heq.mpr i.property.1
    exact (List.mem_cons.mp hi).resolve_left i.property.2.1
  have hdrop (i : Interior) : i.val ∈ p.dropLast.support := by
    have heq := congrArg (fun l : List ι => i.val ∈ l) (p.support_dropLast_concat hnotnil)
    have hi := heq.mpr i.property.1
    exact (List.mem_append.mp hi).resolve_right (by simpa using i.property.2.2)
  obtain ⟨a, ha⟩ := hleft
  obtain ⟨b, hb⟩ := hright
  have hnoInterior : ¬ ∃ x, x ∈ pairs u ∧ x ∈ pairs v ∧
      ∀ i : Interior, x ∈ pairs i.val := by
    rintro ⟨x, hxu, hxv, hxi⟩
    apply hno
    refine ⟨x, fun i hi => ?_⟩
    by_cases hiu : i = u
    · exact hiu ▸ hxu
    by_cases hiv : i = v
    · exact hiv ▸ hxv
    exact hxi ⟨i, hi, hiu, hiv⟩
  obtain ⟨x, y, hxy, hxu, hyv, hint⟩ :=
    interior_pairs_of_endpoint_deletion (fun (i : Interior) => hcard i.val)
      ⟨a, ha v p.tail.end_mem_support, fun i => ha i.val (htail i)⟩
      ⟨b, hb u p.dropLast.start_mem_support, fun i => hb i.val (hdrop i)⟩
      hnoInterior
  exact ⟨x, y, hxy, hxu, hyv, fun i hi hiu hiv => hint ⟨i, hi, hiu, hiv⟩⟩

end Gaps

end Tanglegrams
