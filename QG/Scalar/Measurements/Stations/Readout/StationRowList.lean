import QG.Scalar.Measurements.Stations.Readout.StationRowCompare

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.StationFlags
open scoped Classical Matrix Matrix.Norms.L2Operator

set_option autoImplicit false

/-- Assign each port its actual exchange date or the final complement date.
The constructed path agrees with every literal list prefix. -/
theorem stationRowListPath {β Row : Type} [Fintype β] (ports : Row → Finset β) (l : List Row)
    (hd : l.Pairwise (fun i j => Disjoint (ports i) (ports j))) :
    ∃ r : β → ℕ, (∀ j, r j < l.length + 1) ∧
      (∀ (n : Fin l.length) j, j ∈ ports (l.get n) ↔ r j = n.val) ∧
      (∀ j, r j = l.length ↔ ∀ n : Fin l.length, j ∉ ports (l.get n)) ∧
      ∀ {α γ : Type} [Fintype α] [Fintype γ]
        (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
        (Z : Matrix (AxisIndex γ) (AxisIndex β) ℝ)
        (P : Matrix (AxisIndex γ) (AxisIndex α) ℝ),
      ∃ F : ℕ → Matrix (AxisIndex γ) (AxisIndex α) ℝ,
        StationRowPath X Z r (l.length + 1) F ∧
        ∀ n ≤ l.length, F n = (l.take n).foldl (fun R i =>
          let e := fun j : ↥(ports i) => j.val
          let D := stationRowRestrict X e
          R + (stationRowRestrict Z e - R*D)*symplecticAdjoint D) P := by
  let present (j : β) := ∃ n : Fin l.length, j ∈ ports (l.get n)
  let r (j : β) := if h : present j then (Classical.choose h).val else l.length
  have hUnique {j : β} {n m : Fin l.length}
      (hn : j ∈ ports (l.get n)) (hm : j ∈ ports (l.get m)) : n = m := by
    rcases lt_trichotomy n m with h | h | h
    · exact (Finset.disjoint_left.mp
        (List.pairwise_iff_getElem.mp hd n.val m.val n.isLt m.isLt h) hn hm).elim
    · exact h
    · exact (Finset.disjoint_left.mp
        (List.pairwise_iff_getElem.mp hd m.val n.val m.isLt n.isLt h) hm hn).elim
  have hBound (j : β) : r j < l.length + 1 := by
    unfold r
    split
    · rename_i h
      exact (Classical.choose h).isLt.trans (Nat.lt_succ_self _)
    · exact Nat.lt_succ_self _
  have hDate (n : Fin l.length) (j : β) : j ∈ ports (l.get n) ↔ r j = n.val := by
    by_cases hp : present j
    · rw [show r j = (Classical.choose hp).val by simp [r, hp]]
      exact ⟨fun hj => congrArg Fin.val (hUnique (Classical.choose_spec hp) hj),
        fun h => (Fin.ext h : Classical.choose hp = n) ▸ Classical.choose_spec hp⟩
    · rw [show r j = l.length by simp [r, hp]]
      exact ⟨fun hj => (hp ⟨n, hj⟩).elim, fun h => (n.isLt.ne h.symm).elim⟩
  have hLast (j : β) : r j = l.length ↔ ∀ n : Fin l.length, j ∉ ports (l.get n) := by
    constructor
    · intro h n hn
      exact n.isLt.ne (((hDate n j).mp hn).symm.trans h)
    · intro h
      exact dite_eq_right (fun ⟨n, hn⟩ => h n hn)
  refine ⟨r, hBound, hDate, hLast, ?_⟩
  intro α γ _ _ X Z P
  let complement := Finset.univ.filter (fun j : β => r j = l.length)
  let swap (I : Finset β) (R : Matrix (AxisIndex γ) (AxisIndex α) ℝ) :=
    let e := fun j : ↥I => j.val
    let D := stationRowRestrict X e
    R + (stationRowRestrict Z e - R*D)*symplecticAdjoint D
  let prefixValue (n : ℕ) := (l.take n).foldl (fun R i => swap (ports i) R) P
  let F (n : ℕ) := if l.length < n then swap complement (prefixValue n) else prefixValue n
  have hPrefix (n : ℕ) (hn : n ≤ l.length) : F n = prefixValue n := ite_eq_right (Nat.not_lt.mpr hn)
  have hFinset (I : Finset β) (j : β) :
      j ∈ Set.range (fun p : ↥I => p.val) ↔ j ∈ I := by
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.property, fun h => ⟨⟨j, h⟩, rfl⟩⟩
  refine ⟨F, ?_, hPrefix⟩
  intro n hn
  by_cases h : n < l.length
  · let I := ports l[n]
    refine ⟨↥I, inferInstance, Subtype.val, Subtype.val_injective,
      fun j => (hFinset I j).trans (hDate ⟨n, h⟩ j), ?_⟩
    rw [hPrefix _ h, hPrefix _ h.le]
    change prefixValue (n+1) = swap (ports l[n]) (prefixValue n)
    simp only [prefixValue, List.take_succ_eq_append_getElem h, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
  · have he : n = l.length := by omega
    subst n
    refine ⟨↥complement, inferInstance, Subtype.val, Subtype.val_injective,
      fun j => (hFinset complement j).trans (by simp [complement]), ?_⟩
    rw [hPrefix _ le_rfl]
    change (if l.length < l.length + 1 then swap complement (prefixValue (l.length+1))
      else prefixValue (l.length+1)) = swap complement (prefixValue l.length)
    simp only [Nat.lt_succ_self, ite_true, prefixValue, List.take_of_length_le (Nat.le_succ _),
      List.take_of_length_le le_rfl]

/-- Operator norm stability for two folds over the same disjoint chronological rows. -/
theorem stationRowList {M : ℝ} (hM : 1 ≤ M) :
    ∃ C ≥ (1:ℝ), ∀ {α β γ Row : Type} [Fintype α] [Fintype β] [Fintype γ]
      (A G B H : Matrix (AxisIndex α) (AxisIndex β) ℝ)
      (z : β → γ), Function.Injective z →
    symplecticAdjoint A * A = 1 → symplecticAdjoint B * B = 1 →
    ‖A‖ ≤ M → ‖G‖ ≤ M → ‖B‖ ≤ M → ‖H‖ ≤ M →
    ∀ (ports : Row → Finset β) (l : List Row) (k : ℕ),
    l.Pairwise (fun i j => Disjoint (ports i) (ports j)) → l.length+1 ≤ 2^k →
    ∀ {δ ν : ℝ}, ‖G-A‖ ≤ δ → ‖H-B‖ ≤ δ → ‖A-B‖ ≤ M*ν →
    δ ≤ ν → (k:ℝ)*(2*M*δ) ≤ ν → ν ≤ 1/2 →
    ∀ (P Q : Matrix (AxisIndex γ) (AxisIndex α) ℝ),
    ‖P‖ ≤ M → ‖Q‖ ≤ M → ‖P-Q‖ ≤ M*ν →
    let Z := fun i => stationStockAxes (fun j : ↥(ports i) => z j.val)
    let fold := fun (X : Matrix (AxisIndex α) (AxisIndex β) ℝ)
        (Y : Matrix (AxisIndex γ) (AxisIndex α) ℝ) =>
      l.foldl (fun R i =>
        let D := stationRowRestrict X (fun j : ↥(ports i) => j.val)
        R + (Z i-R*D)*symplecticAdjoint D) Y
    ‖fold G P‖ ≤ C ∧ ‖fold H Q‖ ≤ C ∧ ‖fold G P - fold H Q‖ ≤ C*ν := by
  obtain ⟨C, hC, hCompare⟩ := stationRowCompare hM
  refine ⟨C, hC, ?_⟩
  intro α β γ Row _ _ _ A G B H z hz hA hB ha hg hb hh ports l k hd hLen δ ν hG hH
    hab hδ hk hν P Q hp hq hpq Z fold
  let stock := stationStockAxes z
  have hStock : ‖stock‖ ≤ M := (stationStockAxes_norm z hz).trans hM
  obtain ⟨r, hr, _, _, hPath⟩ := stationRowListPath ports l hd
  obtain ⟨p, hPathP, hpPrefix⟩ := hPath G stock P
  obtain ⟨q, hPathQ, hqPrefix⟩ := hPath H stock Q
  have hp0 : p 0 = P := hpPrefix 0 (Nat.zero_le _)
  have hq0 : q 0 = Q := hqPrefix 0 (Nat.zero_le _)
  have hRestrict (i : Row) :
      stationRowRestrict stock (fun j : ↥(ports i) => j.val) = Z i := rfl
  have hpEnd : p l.length = fold G P := by
    simpa only [List.take_of_length_le le_rfl, hRestrict, fold] using hpPrefix l.length le_rfl
  have hqEnd : q l.length = fold H Q := by
    simpa only [List.take_of_length_le le_rfl, hRestrict, fold] using hqPrefix l.length le_rfl
  obtain ⟨_, hPrefixes⟩ := hCompare A G B H stock hA hB ha hg hb hh hStock r
    (l.length+1) k hr hLen hG hH hab hδ hk hν p q
    (by rwa [hp0]) (by rwa [hq0]) (by rwa [hp0, hq0]) hPathP hPathQ
  simpa only [hpEnd, hqEnd] using hPrefixes l.length (Nat.le_succ _)

end QG.Scalar.Measurements.Stations
