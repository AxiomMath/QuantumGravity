import QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowBasis

/-! Loss at the sharp opening in terms of its spatial and frequency tails. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven

variable {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀}

open private openingSpatial from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowSpectrum
open private openingProfile openingSpatial_ae from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowKernel
open private slitWeighted_band openingSpatial_norm_le_positiveBand from QG.Scalar.BlackHoles.Records.OpticalTransport.OpeningWindowBasis
open private opticalBplusLp opticalBplus_memLp opticalBplusLp_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalTransport
open private radialMemLp from QG.Scalar.BlackHoles.Records.OpticalTransport.RadialOpticalEnergy
open private L2_norm_sq_eq_integral from QG.Scalar.Scattering.LateTime.Groups.BoundedKernelColumns

private theorem norm_sq_of_wave {f : Wave} {v : ℝ →₂[volume] ℂ} (h : (v : Wave) =ᵐ[volume] f) :
    ‖v‖ ^ 2 = ∫ k, ‖f k‖ ^ 2 := by
  rw [L2_norm_sq_eq_integral]
  exact integral_congr_ae (h.mono fun _ hk => congrArg (fun z : ℂ => ‖z‖ ^ 2) hk)

/-- The two tails use the frequency multiplier of the installed slit and
the complement of the literal sharp opening. The constant is one in
squared radial Lebesgue L² norm. -/
theorem openingWindow_defect_sq_le (L : Route t) (hR : 0 < R) {y : ℝ} (hy : y ∈ Icc (1 : ℝ) 4)
    {f : Wave} (hf : positiveBand f) :
    let g := fun k => (L.slit.η k : ℂ) * f k
    ‖radialLp hf - openingWindowOperator L y (radialLp hf)‖ ^ 2 ≤
      (∫ k, (‖f k‖ ^ 2 - ‖g k‖ ^ 2)) +
      ∫ z in (openingDistanceWindow d R y)ᶜ, ‖Bplus g z‖ ^ 2 := by
  dsimp only
  let v := radialLp hf
  let S := openingSpatial L y
  let w := openingWindowOperator L y v
  let g := fun k => (L.slit.η k : ℂ) * f k
  have hg : positiveBand g := slitWeighted_band L hf
  have hw : w = S.adjoint (S v) := rfl
  have hfw := openingWindow_positiveBand L hR y (Lp.memLp v)
  have hwLp : radialLp hfw = w :=
    Lp.ext ((radialLp_ae hfw).trans (openingWindowOperator_apply_ae L hR hy v).symm)
  have hSw := openingSpatial_norm_le_positiveBand L hR hy hfw
  rw [hwLp] at hSw
  change ‖S w‖ ≤ ‖w‖ at hSw
  have hww : (⟪w, w⟫_ℂ) = ⟪S v, S w⟫_ℂ :=
    calc
      _ = ⟪S.adjoint (S v), w⟫_ℂ := congrArg (fun v' => ⟪v', w⟫_ℂ) hw
      _ = _ := S.adjoint_inner_left w (S v)
  have hs : ‖w‖ ^ 2 ≤ ‖S v‖ * ‖w‖ := by
    calc
      _ = ‖⟪w, w⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K]
        change ‖w‖ ^ 2 = ‖(↑‖w‖ : ℂ) ^ 2‖
        rw [← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
      _ ≤ ‖S v‖ * ‖S w‖ := by rw [hww]; exact norm_inner_le_norm _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hSw (norm_nonneg _)
  have hn : ‖w‖ ≤ ‖S v‖ := by
    by_contra! h
    nlinarith [mul_pos (sub_pos.mpr h) (lt_of_le_of_lt (norm_nonneg (S v)) h)]
  have hquad : (⟪v,w⟫_ℂ).re = ‖S v‖ ^ 2 :=
    (S.apply_norm_sq_eq_inner_adjoint_right v).symm
  have hdef : ‖v - w‖ ^ 2 ≤ ‖v‖ ^ 2 - ‖S v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hquad]
    nlinarith [pow_le_pow_left₀ (norm_nonneg w) hn 2]
  have hvg : Bplus (fun k => (L.slit.η k : ℂ) * v k) = Bplus g := by
    funext z
    unfold Bplus
    congr 1
    apply integral_congr_ae
    filter_upwards [radialLp_ae hf] with k hk
    rw [hk]
  have hSv : (S v : Wave) =ᵐ[volume] (openingDistanceWindow d R y).indicator (Bplus g) := by
    have h := openingSpatial_ae L hR hy v
    rw [openingProfile, hvg] at h
    exact h
  have hmeas : MeasurableSet (openingDistanceWindow d R y) := measurableSet_Ioc
  have hS : ‖S v‖ ^ 2 = ∫ z in openingDistanceWindow d R y, ‖Bplus g z‖ ^ 2 := by
    rw [norm_sq_of_wave hSv, ← integral_indicator hmeas]
    apply integral_congr_ae
    refine ae_of_all _ fun z => ?_
    by_cases hz : z ∈ openingDistanceWindow d R y
    · simp only [indicator_of_mem hz]
    · simp only [indicator_of_notMem hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0)]
  have hmem : MemLp (Bplus g) 2 volume := opticalBplus_memLp hg
  have hi := (memLp_two_iff_integrable_sq_norm hmem.aestronglyMeasurable).mp hmem
  have hgf : (∫ z, ‖Bplus g z‖ ^ 2) = ∫ k, ‖g k‖ ^ 2 := by
    rw [← norm_sq_of_wave (opticalBplus_memLp hg).coeFn_toLp]
    change ‖opticalBplusLp hg‖ ^ 2 = _
    rw [opticalBplusLp_norm, norm_sq_of_wave (radialLp_ae hg)]
  have hwhole := (integral_add_compl hmeas hi :
    (∫ z in openingDistanceWindow d R y, ‖Bplus g z‖ ^ 2) +
    (∫ z in (openingDistanceWindow d R y)ᶜ, ‖Bplus g z‖ ^ 2) = (∫ z, ‖Bplus g z‖ ^ 2))
  rw [hgf, ← hS] at hwhole
  have hfm : MemLp f 2 volume := radialMemLp hf
  have hgm : MemLp g 2 volume := radialMemLp hg
  have hfi := (memLp_two_iff_integrable_sq_norm hfm.aestronglyMeasurable).mp hfm
  have hgi := (memLp_two_iff_integrable_sq_norm hgm.aestronglyMeasurable).mp hgm
  rw [integral_sub hfi hgi]
  rw [norm_sq_of_wave (radialLp_ae hf)] at hdef
  change ‖v - w‖ ^ 2 ≤ _
  linarith

end QG.Scalar.Records
