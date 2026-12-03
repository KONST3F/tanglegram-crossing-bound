import Tanglegrams.LocalCladeGeometry

/-! Immediate children localize proper common subclades. Filtering an
ordered graft then keeps at most one block. -/

namespace Tanglegrams

namespace Tanglegram

/-- Every proper common subclade is contained in exactly one immediate child
of a common clade. -/
theorem exists_unique_localChild_contains {T : Tanglegram} {C B : Finset Nat}
    (hC : C ∈ T.commonClades) (hB : B ∈ T.commonClades) (hsub : C ⊂ B) :
    ∃! D : Finset Nat, D ∈ T.localChildren B ∧ C ⊆ D := by
  have hNonempty := PlaneTree.nonempty_of_mem_clades (Finset.mem_inter.mp hC).1
  have hsize : 1 < B.card :=
    lt_of_le_of_lt (Finset.card_pos.mpr hNonempty) (Finset.card_lt_card hsub)
  obtain ⟨a, ha⟩ := hNonempty
  obtain ⟨D, hD, haD⟩ := localChildren_cover hB hsize (hsub.le ha)
  have hCD : C ⊆ D := by
    obtain ⟨hDCommon, _, hDmax⟩ := mem_localChildren.mp hD
    rcases PlaneTree.clades_laminar T.leftNodup (Finset.mem_inter.mp hC).1
        (Finset.mem_inter.mp hDCommon).1 with h | h | h
    · exact h
    · by_cases eq : D = C
      · exact eq.ge
      · exact (hDmax C hC (h.ssubset_of_ne eq) hsub).elim
    · exact (Finset.disjoint_left.mp h ha haD).elim
  refine ⟨D, ⟨hD, hCD⟩, ?_⟩
  rintro E ⟨hE, hCE⟩
  by_contra hne
  exact Finset.disjoint_left.mp (localChildren_disjoint hE hD hne) (hCE ha) (hCD ha)

end Tanglegram

namespace RotationIntervals

variable {Port Label : Type*}

/-- If only one block survives filtering, the filtered graft is that block's
filtered word. The no-duplicates hypothesis prevents selecting it twice. -/
theorem filter_flatMap_eq_only_block {xs : List Port} {f : Port → List Label}
    {p : Label → Bool} {port : Port} (hn : xs.Nodup) (hmem : port ∈ xs)
    (hempty : ∀ q ∈ xs, q ≠ port → (f q).filter p = []) :
    (xs.flatMap f).filter p = (f port).filter p := by
  rw [List.filter_flatMap]
  induction xs with
  | nil => simp at hmem
  | cons a xs ih =>
      have hN := List.nodup_cons.mp hn
      by_cases heq : a = port
      · subst a
        have htail : xs.flatMap (fun x => (f x).filter p) = [] := by
          apply List.flatMap_eq_nil_iff.mpr
          intro q hq
          exact hempty q (List.mem_cons_of_mem _ hq)
            (fun he => hN.1 (he ▸ hq))
        rw [List.flatMap_cons, htail, List.append_nil]
      · have ht := (List.mem_cons.mp hmem).resolve_left (Ne.symm heq)
        have hhead := hempty a List.mem_cons_self heq
        rw [List.flatMap_cons, hhead, List.nil_append]
        exact ih hN.2 ht (fun q hq => hempty q (List.mem_cons_of_mem _ hq))

theorem filter_eq_nil_of_disjoint [DecidableEq Label] {order : List Label}
    {C : Finset Label} (hd : Disjoint order.toFinset C) :
    order.filter (fun a => decide (a ∈ C)) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro a ha
  have hn : a ∉ C := fun h => Finset.disjoint_left.mp hd (List.mem_toFinset.mpr ha) h
  simp [hn]

end RotationIntervals
end Tanglegrams
