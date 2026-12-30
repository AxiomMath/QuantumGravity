import QG.Scalar.Measurements.Stations.Writing.PulseEnvelope

/-! Integration of the pulled cut against the literal pulse derivative. -/

noncomputable section
open QG.ScalarModel QG.ScalarModel.Shares QG.Witness MeasureTheory Set
open scoped Classical InnerProductSpace Interval

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

theorem stationAppliedWork {H : Hilbert} {σ M C ε : ℝ} {h : ℝ → ℝ}
    (hp : pulse h σ) (hb : StationPulseBounds h σ M)
    (hC : 0 ≤ C) (hε : 0 ≤ ε) (U : ℝ → Unitary H H) (F : Unitary H H)
    (B : ℝ → Op H) (A : Set H.E)
    (hcont : ∀ v ∈ A, ContinuousOn (fun t => (U t).symm (B t (U t v))) (Icc (-σ) σ))
    (hcut : ∀ t ∈ Icc (-σ) σ, ∀ v ∈ A,
      ‖(U t).symm (B t (U t v)) - F v‖ ≤ C*ε ∧
      ∀ u ∈ A, ‖⟪U t u,B t (U t v)⟫_ℂ - ⟪u,F v⟫_ℂ‖ ≤ C*ε^2) :
    let W := fun v => ∫ t in -σ..σ, deriv h t • (U t).symm (B t (U t v))
    ∀ v ∈ A, ‖W v‖ ≤ (M/σ)*(C*ε) ∧ ∀ u ∈ A, ‖⟪u,W v⟫_ℂ‖ ≤ (M/σ)*(C*ε^2) := by
  intro W
  have hOrder : -σ ≤ σ := by linarith only [hp.1]
  have hd : Continuous (deriv h) := ((hp.2.1 2).deriv' (n := 1)).continuous
  have hZero : (∫ t in -σ..σ, deriv h t) = 0 := by
    rw [intervalIntegral.integral_deriv_eq_sub
      (fun t _ => (hp.2.1 1).differentiable (by norm_num) t) (hd.intervalIntegrable _ _),
      hp.2.2.2.1 σ, sub_self]
  have hVar : (∫ t in -σ..σ, |deriv h t|) ≤ M/σ := by
    rw [intervalIntegral.integral_of_le hOrder]
    exact (setIntegral_le_integral (stationPulse_deriv_integrable hp)
      (Filter.Eventually.of_forall fun _ => abs_nonneg _)).trans hb.2
  have hWeighted {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      (g : ℝ → E) (hg : ContinuousOn g (Icc (-σ) σ)) {b : ℝ} (hNonneg : 0 ≤ b)
      (hBound : ∀ t ∈ Icc (-σ) σ, ‖g t‖ ≤ b) :
      ‖∫ t in -σ..σ, deriv h t • g t‖ ≤ (M/σ)*b := by
    have hIntegrable := (hd.continuousOn.smul hg).norm.intervalIntegrable_of_Icc (μ := volume) hOrder
    calc
      _ ≤ ∫ t in -σ..σ, ‖deriv h t • g t‖ :=
        intervalIntegral.norm_integral_le_integral_norm hOrder
      _ ≤ ∫ t in -σ..σ, b * |deriv h t| := by
        apply intervalIntegral.integral_mono_on hOrder hIntegrable
          ((continuous_const.mul hd.abs).intervalIntegrable _ _)
        intro t ht
        change ‖deriv h t • g t‖ ≤ b * |deriv h t|
        rw [norm_smul, Real.norm_eq_abs, mul_comm b]
        exact mul_le_mul_of_nonneg_left (hBound t ht) (abs_nonneg _)
      _ = b * (∫ t in -σ..σ, |deriv h t|) := intervalIntegral.integral_const_mul b _
      _ ≤ _ := by rw [mul_comm b]; exact mul_le_mul_of_nonneg_right hVar hNonneg
  intro v hv
  let Z (t : ℝ) : H.E := (U t).symm (B t (U t v))
  let g (t : ℝ) : H.E := Z t - F v
  have hZ : ContinuousOn Z (Icc (-σ) σ) := hcont v hv
  have hg : ContinuousOn g (Icc (-σ) σ) := hZ.sub continuousOn_const
  have hW : W v = ∫ t in -σ..σ, deriv h t • g t := by
    change (∫ t in -σ..σ, deriv h t • Z t) = ∫ t in -σ..σ, deriv h t • (Z t - F v)
    simp_rw [smul_sub]
    have hFirst : IntervalIntegrable (fun t => deriv h t • Z t) volume (-σ) σ :=
      (hd.continuousOn.smul hZ).intervalIntegrable_of_Icc hOrder
    have hConst : IntervalIntegrable (fun t => deriv h t • F v) volume (-σ) σ :=
      (hd.smul continuous_const).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub hFirst hConst,
      intervalIntegral.integral_smul_const, hZero, zero_smul, sub_zero]
  refine ⟨?_, ?_⟩
  · rw [hW]
    exact hWeighted g hg (mul_nonneg hC hε) fun t ht => (hcut t ht v hv).1
  · intro u hu
    have hPair (t : ℝ) : ⟪u,g t⟫_ℂ = ⟪U t u,B t (U t v)⟫_ℂ - ⟪u,F v⟫_ℂ := by
      dsimp only [g, Z]
      rw [inner_sub_right, ← (U t).inner_map_map u ((U t).symm (B t (U t v))),
        (U t).apply_symm_apply]
    have hPairIntegral : ⟪u,W v⟫_ℂ = ∫ t in -σ..σ, deriv h t • ⟪u,g t⟫_ℂ := by
      rw [hW]
      let L := (innerSL ℂ u).restrictScalars ℝ
      change L (∫ t in -σ..σ, deriv h t • g t) = _
      calc
        _ = ∫ t in -σ..σ, L (deriv h t • g t) :=
          (L.intervalIntegral_comp_comm
            ((hd.continuousOn.smul hg).intervalIntegrable_of_Icc hOrder)).symm
        _ = _ := by simp only [map_smul]; rfl
    rw [hPairIntegral]
    apply hWeighted _ (continuousOn_const.inner hg) (mul_nonneg hC (sq_nonneg ε))
    intro t ht
    rw [hPair]
    exact (hcut t ht v hv).2 u hu

end QG.Scalar.Measurements.Stations
