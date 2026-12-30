import QG.Boson.Scale

/-! A finite-order annular graph bound from all controlled families. -/

noncomputable section

open Filter

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Spectral

set_option autoImplicit false

private theorem normalizedOpeningFailure {H : Hilbert} (M : Submodule ℂ H.E)
    {A : Spectrum H} (hA : A.nonnegative) {m : ℕ} (D : Spectrum H) (U : Unitary H H)
    (a b : ℝ) {v y : H.E} (hv : v ∈ M) (hy : Graph (A.power m) v y)
    (hFail : ¬ ∃ z, Graph D.operator (U v) z ∧ ‖z - a • U v‖ ≤ b * ‖y‖) :
    ∃ w ∈ M, A.graphBound m w 1 ∧
      ¬ ∃ z, Graph D.operator (U w) z ∧ ‖z - a • U w‖ ≤ b := by
  have hNorm : ‖y‖ ≠ 0 := by
    intro hZero
    have hvNorm := powerExpansive hA (Nat.cast_nonneg m) hy
    have hvZero : v = 0 := norm_eq_zero.mp (le_antisymm (hvNorm.trans_eq hZero) (norm_nonneg _))
    apply hFail
    rw [hvZero, map_zero]
    exact ⟨0, graphMem.mpr D.operator.graph.zero_mem, by simp [hZero]⟩
  let c : ℂ := (‖y‖ : ℝ)
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr hNorm
  have hcNorm : ‖c‖ = ‖y‖ := Complex.norm_real _ |>.trans (Real.norm_of_nonneg (norm_nonneg _))
  refine ⟨c⁻¹ • v, M.smul_mem _ hv, ⟨c⁻¹ • y, ?_, ?_⟩, ?_⟩
  · exact graphMem.mpr ((A.power m).graph.smul_mem c⁻¹ (graphMem.mp hy))
  · rw [norm_smul, norm_inv, hcNorm, inv_mul_cancel₀ hNorm]
  · rintro ⟨z, hz, hzb⟩
    have hz' : Graph D.operator (c • U (c⁻¹ • v)) (c • z) :=
      graphMem.mpr (D.operator.graph.smul_mem c (graphMem.mp hz))
    rw [map_smul, smul_inv_smul₀ hc] at hz'
    have hDiff : c • (z - a • U (c⁻¹ • v)) = c • z - a • U v := by
      rw [map_smul, smul_sub, smul_comm c a, smul_inv_smul₀ hc]
    apply hFail
    refine ⟨c • z, hz', ?_⟩
    rw [← hDiff, norm_smul, hcNorm, mul_comm b]
    exact mul_le_mul_of_nonneg_left hzb (norm_nonneg _)

/-- A centred value bound on every controlled annular family yields one
finite-order graph bound on the whole annular span, eventually in the scale. -/
theorem pathOpening_annular_of_controlled {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (D : Spectrum H) (U : ℝ → Unitary H H) (a : ℝ → ℝ)
    (controlled : ∀ v : ℝ → H.E, (∀ L, v L ∈ S.annularSpan h) →
      (∀ j : ℕ, ∀ᶠ L : ℝ in atTop, (S.jointEnergy h 1).graphBound j (v L) 1) →
      ∀ᶠ L : ℝ in atTop, ∃ z, Graph D.operator (U L (v L)) z ∧
        ‖z - a L • U L (v L)‖ ≤ Real.sqrt (Real.sqrt L)) :
    ∃ m : ℕ, ∀ᶠ L : ℝ in atTop, ∀ v ∈ S.annularSpan h, ∀ y,
      Graph ((S.jointEnergy h 1).power m) v y →
        ∃ z, Graph D.operator (U L v) z ∧ ‖z - a L • U L v‖ ≤ Real.sqrt (Real.sqrt L) * ‖y‖ := by
  classical
  by_contra hNo
  let A := S.jointEnergy h 1
  let M := S.annularSpan h
  let b (L : ℝ) := Real.sqrt (Real.sqrt L)
  have hA : A.nonnegative := S.joint_nonnegative hh zero_le_one
  have hBad (m : ℕ) (r : ℝ) : ∃ L ≥ r, ∃ w ∈ M,
      A.graphBound m w 1 ∧ ¬ ∃ z, Graph D.operator (U L w) z ∧ ‖z - a L • U L w‖ ≤ b L := by
    have hNoOrder : ¬ ∀ᶠ L : ℝ in atTop, ∀ v ∈ M, ∀ y, Graph (A.power m) v y →
        ∃ z, Graph D.operator (U L v) z ∧ ‖z - a L • U L v‖ ≤ b L * ‖y‖ :=
      fun hm => hNo ⟨m, hm⟩
    obtain ⟨L, hL, hFail⟩ := frequently_atTop.mp (not_eventually.mp hNoOrder) r
    obtain ⟨v, hv⟩ := not_forall.mp hFail
    obtain ⟨hMem, hFail⟩ := not_imp.mp hv
    obtain ⟨y, hy⟩ := not_forall.mp hFail
    obtain ⟨hGraph, hFail⟩ := not_imp.mp hy
    exact ⟨L, hL, normalizedOpeningFailure M hA D (U L) (a L) (b L) hMem hGraph hFail⟩
  choose pick hPick w hMem hPower hFail using hBad
  let T : ℕ → ℝ := Nat.rec 0 fun m t => max (pick m t + 1) ((m + 1 : ℕ) : ℝ)
  let L (m : ℕ) := pick m (T m)
  have hStep (m : ℕ) : T (m + 1) = max (L m + 1) ((m + 1 : ℕ) : ℝ) := rfl
  have hTL (m : ℕ) : T m ≤ L m := hPick m (T m)
  have hStrict : StrictMono L := strictMono_nat_of_lt_succ fun m => by
    have h := hTL (m + 1)
    rw [hStep] at h
    exact (lt_add_one (L m)).trans_le ((le_max_left _ _).trans h)
  have hLower (m : ℕ) : (m : ℝ) ≤ L m := by
    refine le_trans ?_ (hTL m)
    cases m with
    | zero => simp [T]
    | succ j => rw [hStep]; exact le_max_right _ _
  have hL : Tendsto L atTop atTop := tendsto_atTop_mono hLower tendsto_natCast_atTop_atTop
  -- Only the chosen bad scales carry nonzero vectors.
  let f (t : ℝ) : H.E := if ht : t ∈ Set.range L then w ht.choose (T ht.choose) else 0
  have hf (m : ℕ) : f (L m) = w m (T m) := by
    have ht : L m ∈ Set.range L := ⟨m, rfl⟩
    simp only [f, dite_eq_left ht, show ht.choose = m from hStrict.injective ht.choose_spec]
  have hfMem (t : ℝ) : f t ∈ M := by
    by_cases ht : t ∈ Set.range L
    · obtain ⟨m, rfl⟩ := ht
      rw [hf]
      exact hMem m (T m)
    · simpa only [f, dite_eq_right ht] using M.zero_mem
  have hfPower (j : ℕ) : ∀ᶠ t : ℝ in atTop, A.graphBound j (f t) 1 :=
    (eventually_ge_atTop (L j)).mono fun t ht => by
      by_cases hRange : t ∈ Set.range L
      · obtain ⟨m, rfl⟩ := hRange
        have hjm : (j : ℝ) ≤ m := Nat.cast_le.mpr (hStrict.le_iff_le.mp ht)
        obtain ⟨y, hy, hyNorm⟩ := hPower m (T m)
        obtain ⟨z, hz, hzNorm⟩ := powerMono hA hjm hy
        rw [hf]
        exact ⟨z, hz, hzNorm.trans hyNorm⟩
      · simp only [f, dite_eq_right hRange]
        exact ⟨0, graphMem.mpr (A.power j).graph.zero_mem, by simp⟩
  obtain ⟨m, hm⟩ := (hL.eventually (controlled f hfMem hfPower)).exists
  exact hFail m (T m) (by simpa only [hf] using hm)

end QG.Scalar.Laboratory
