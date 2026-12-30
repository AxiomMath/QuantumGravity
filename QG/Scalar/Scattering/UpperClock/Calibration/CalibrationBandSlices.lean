import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationBandKernel

/-! Exact divided matrix elements of the compressed calibration entry. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate InnerProductSpace
namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Recognition Canonical RadialDelay
open private width_pos from QG.Scalar.Scattering.UpperClock.Calibration.CalibrationGateBounds
open private trialCartesianAnnularRow from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialCartesianFockSeries
open private trialReverseSpinKernel_measurable trialReverseSpinKernel_bound
  trialReverseSpinKernel_support from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPairedFock

variable {c : Constants} (x : Realized c)

def gated (W : Windows) (start D : ℝ) (d : ℕ) (v : x.H.E) : x.H.E :=
  (x.F.scaling (2^d)).symm (gate x W start D d v)

theorem gated_countSwitch (W : Windows) (start D : ℝ) (d : ℕ)
    (hl : Late c W d) (v : x.H.E) :
    trialAnnularCountWindow x.F (unitBand_measurable (W.stage (2^d)))
      (countSwitch c (W.stage (2^d))) (2^d) (gated x W start D d v) = gated x W start D d v := by
  let r := (2 : ℝ)^d
  let j := W.stage r
  let G := gate x W start D d
  let A := trialAnnularCountWindow x.F (unitBand_measurable j) (countSwitch c j) r
  have hr : 0 < r := by dsimp [r]; positivity
  apply (x.F.scaling r).injective
  change x.F.scaling r (A (gated x W start D d v)) = x.F.scaling r (gated x W start D d v)
  rw [gated, LinearIsometryEquiv.apply_symm_apply, ← carryApply]
  apply wave_extensionality x.F
  intro n
  filter_upwards [carry_trialAnnularCountWindow_wave x (unitBand_measurable j) (countSwitch c j)
    (countSwitch_le c j) hr n (G v), gate_wave x W start D d n v] with k hA hG
  rw [hA]
  change (countSwitch c j (((trialActiveLegs (band d j) k).card : ℝ) / r^2) : ℂ) •
    x.F.wave n (G v) k = x.F.wave n (G v) k
  by_cases hk : gateValue c W start D d k = 0
  · rw [hG, hk, Complex.ofReal_zero, zero_smul, smul_zero]
  · rw [show countSwitch c j (((trialActiveLegs (band d j) k).card : ℝ) / r^2) = 1 from
      ite_eq_left (hl.gate_support hk).2.2.2, Complex.ofReal_one, one_smul]

/-- The unrestricted divided slice with the indicated active and inactive spectator counts. -/
def BandKernel.slice {j : ℕ} (P : BandKernel c j) (d : ℕ) (z : ℕ × ℕ) : Op x.H :=
  trialAnnularFockSlice x.F (unitBand_measurable j) (P.o+2) (P.i+2) z.1 z.2 (2^d)
    (trialCartesianAnnularRow (unitBand_measurable j) c (width_pos j).le
      P.measurable P.bound P.radius 0 z.1 z.2)

private def BandKernel.ordered {j : ℕ} (P : BandKernel c j) (d : ℕ) : Op x.H :=
  trialWindowedCartesianFockSeries x (unitBand_measurable j) (width_pos j).le
    P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j) (countSwitch c j) 0

private theorem BandKernel.paired_eq {j : ℕ} (P : BandKernel c j) (d : ℕ) :
    P.paired x d = P.ordered x d + (P.ordered x d).adjoint := by
  have hAdj := trialWindowedCartesianFockSeries_adjoint x (unitBand_measurable j) (width_pos j).le
    P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j) (countSwitch c j)
    (countSwitch_le c j) (trialReverseSpinKernel_measurable P.measurable)
    (trialReverseSpinKernel_bound P.bound) (trialReverseSpinKernel_support P.radius)
  rw [BandKernel.paired, trialPairedWindowedFockRow, BandKernel.ordered, hAdj]

private theorem BandKernel.ordered_hasSum (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d) (v w : x.H.E) :
    HasSum (fun z : ℕ × ℕ =>
      ⟪gated x W start D d w, P.slice x d z (gated x W start D d v)⟫_ℂ)
      ⟪gated x W start D d w, P.ordered x d (gated x W start D d v)⟫_ℂ := by
  let j := W.stage ((2 : ℝ)^d)
  let r := (2 : ℝ)^d
  let u := gated x W start D d v
  let t := gated x W start D d w
  have hSum := trialWindowedCartesianFockSeries_hasSum x (unitBand_measurable j)
    (width_pos j).le P.measurable P.bound P.radius (scale_ge_one d) (allowance_nonneg c j)
    (countSwitch c j) (countSwitch_le c j) (countSwitch_zero c j) 0 u
  refine ((innerSL ℂ t).hasSum hSum).congr_fun fun z => ?_
  let I := trialAnnularProjection x.F (unitBand_measurable j) (z.1+(P.i+2)) z.2
  let O := trialAnnularProjection x.F (unitBand_measurable j) (z.1+(P.o+2)) z.2
  let a := (countSwitch c j (((z.1+(P.i+2) : ℕ) : ℝ) / r^2) : ℂ)
  let b := (countSwitch c j (((z.1+(P.o+2) : ℕ) : ℝ) / r^2) : ℂ)
  let S := P.slice x d z
  have hI : I u = a • I u := by
    have h := trialAnnularProjection_window x.F (unitBand_measurable j) (countSwitch c j) r
      (countSwitch_le c j) (z.1+(P.i+2)) z.2 u
    rw [gated_countSwitch x W start D d hl v] at h
    exact h
  have hO : O t = b • O t := by
    have h := trialAnnularProjection_window x.F (unitBand_measurable j) (countSwitch c j) r
      (countSwitch_le c j) (z.1+(P.o+2)) z.2 t
    rw [gated_countSwitch x W start D d hl w] at h
    exact h
  have hInput : S (I u) = S u := by
    simp only [S, BandKernel.slice, trialAnnularFockSlice, I, trialAnnularProjection,
      smul_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp,
      trialAnnularFockLabelledInput_number, trialAnnularFockLabelledInput_activeCount]
  have hOutput : O (S u) = S u := by
    simp only [S, BandKernel.slice, trialAnnularFockSlice, O, trialAnnularProjection,
      smul_apply, ContinuousLinearMap.comp_apply, mul_apply_eq_comp, map_smul,
      trialAnnularFockLabelledInput_adjoint_activeCount, trialAnnularFockLabelledInput_adjoint_number]
  have hSelf : IsSelfAdjoint O :=
    trialAnnularProjection_selfAdjoint x.F (unitBand_measurable j) (z.1+(P.o+2)) z.2
  have hPair : ⟪O t, S (I u)⟫_ℂ = ⟪t, S u⟫_ℂ := by
    rw [hInput, ← hSelf.adjoint_eq, ContinuousLinearMap.adjoint_inner_left, hOutput]
  symm
  change ⟪t, b • (a • S u)⟫_ℂ = ⟪t, S u⟫_ℂ
  calc
    _ = b * (a * ⟪O t, S (I u)⟫_ℂ) := by rw [hPair, inner_smul_right, inner_smul_right]
    _ = ⟪b • O t, S (a • I u)⟫_ℂ := by
      rw [map_smul, inner_smul_left, inner_smul_right, show conj b = b from Complex.conj_ofReal _]
    _ = _ := by rw [← hO, ← hI, hPair]

theorem BandKernel.entry_hasSum (W : Windows) (start D : ℝ) (d : ℕ)
    (P : BandKernel c (W.stage (2^d))) (hl : Late c W d) (v w : x.H.E) :
    HasSum (fun z : ℕ × ℕ => ((((2 : ℝ)^d)^2 : ℝ) : ℂ) *
      (⟪gated x W start D d w, P.slice x d z (gated x W start D d v)⟫_ℂ +
      conj ⟪gated x W start D d v, P.slice x d z (gated x W start D d w)⟫_ℂ))
      ⟪w, P.entry x W start D d v⟫_ℂ := by
  let G := gate x W start D d
  let u := gated x W start D d v
  let t := gated x W start D d w
  let s := ((2 : ℝ)^d)^2
  have hG : IsSelfAdjoint G := gate_selfAdjoint x W start D d
  have hEntry : ⟪w, P.entry x W start D d v⟫_ℂ = (s : ℂ) * ⟪t, P.paired x d u⟫_ℂ := by
    change ⟪w, s • G (P.lab x d (G v))⟫_ℂ = _
    rw [RCLike.real_smul_eq_coe_smul (K := ℂ), inner_smul_right, ← hG.adjoint_eq,
      ContinuousLinearMap.adjoint_inner_right, hG.adjoint_eq, BandKernel.lab, carryInner]
    rfl
  rw [hEntry, P.paired_eq x d, add_apply, inner_add_right, ContinuousLinearMap.adjoint_inner_right,
    ← inner_conj_symm ((P.ordered x d) t) u]
  exact ((P.ordered_hasSum x W start D d hl v w).add
    (Complex.hasSum_conj'.mpr (P.ordered_hasSum x W start D d hl w v))).mul_left (s : ℂ)

end QG.Scalar.Scattering.ParticleCalibration
