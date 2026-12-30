import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationAnnularRow
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowBounds

/-! A fixed-stage price for the literal middle form, without any energy cap. -/

noncomputable section
set_option quotPrecheck false
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped BigOperators Classical ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields FittedTaylorWickSymmetry
open private rawActiveCut rawActiveCut_finite raw_memLp from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawBounds
open private sectorMass_le from QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowBounds

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)
    {H : Hilbert} (S : Sectors H) (m : ℕ)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε

private theorem raw_sq_le (p : ℕ) (v : H.E) :
    (∫ z : Modes p × Modes m, ‖raw (S.wave (p+m) v) z.1 z.2‖^2 ∂(dm p).prod (dm m)) ≤
      (((p+m).factorial : ℝ) / m.factorial) * ‖v‖^2 := by
  let f (z : Modes (p+m)) := ‖S.wave (p+m) v z.1 z.2‖^2
  let R := ((p+m).factorial : ℝ) / m.factorial
  have hR : 0 ≤ R := by unfold R; positivity
  have h (z : Modes p × Modes m) : ‖raw (S.wave (p+m) v) z.1 z.2‖^2 =
      R * f (joinEquiv p m z) := by
    rw [raw, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, Real.sq_sqrt hR]
    rw [joinEquiv_apply]
  have hEq : (joinEquiv p m : Modes p × Modes m → Modes (p+m)) = Function.uncurry (@join p m) :=
    funext joinEquiv_apply
  have hJoin : MeasurePreserving (joinEquiv p m) ((dm p).prod (dm m)) (dm (p+m)) :=
    hEq.symm ▸ join_preserving p m
  simp_rw [h]
  rw [integral_const_mul, hJoin.integral_comp' f]
  change R * (∫ z : Modes (p+m), ‖S.wave (p+m) v z.1 z.2‖^2 ∂dm (p+m)) ≤ _
  rw [sector_integral_sq (S.valid _ _)]
  exact mul_le_mul_of_nonneg_left (sectorMass_le S _ _) hR

set_option maxHeartbeats 350000 in
/-- At each fixed stage, the exact middle form has finite norm with the
raw factorial ratios for the two remaining sectors. -/
theorem installedPositionMiddleForm_fixed_le (hL : 0 < L) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (mark : Fin 5 → Option Bool) (b : Space3) (x y : H.E),
      ‖installedPositionMiddleForm c B L r ε S m mark b x y‖ ≤ C * (‖x‖ * ‖y‖) := by
  let p := o+1
  let n := i+1
  let F := S.fock (c.hbar/r)
  let α := dm p
  let β := dm n
  let τ := dm m
  let U := rawActiveCut j p
  let V := rawActiveCut j n
  let Rp := ((p+m).factorial : ℝ) / m.factorial
  let Rn := ((n+m).factorial : ℝ) / m.factorial
  let _ : SigmaFinite α := instSigmaFiniteModesDm p
  let _ : SigmaFinite β := instSigmaFiniteModesDm n
  let _ : SigmaFinite τ := instSigmaFiniteModesDm m
  have hU : MeasurableSet U := measurable_fst (trialLegSet_measurable (unitBand_measurable j) p)
  have hV : MeasurableSet V := measurable_fst (trialLegSet_measurable (unitBand_measurable j) n)
  obtain ⟨C, hC, hMeas, hNorm, hSupport⟩ := installedPositionMiddleKernel_bounds c B L r ε hL hr.ne'
  refine ⟨C * Real.sqrt (β.real V * Rp) * Real.sqrt (α.real U * Rn),
    mul_nonneg (mul_nonneg hC (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _), ?_⟩
  intro mark b x y
  let f (z : Modes p × Modes m) := raw (S.wave (p+m) y) z.1 z.2
  let g (z : Modes n × Modes m) := raw (S.wave (n+m) x) z.1 z.2
  let Z := (Modes p × Modes n) × Modes m
  let J (z : Z) : Space3 × (Modes p × Modes n) := (b,z.1)
  have hJ : Measurable J := measurable_const.prodMk measurable_fst
  let M := (fun z : Space3 × (Modes p × Modes n) =>
    installedPositionMiddleKernel c B L r ε mark z.1 z.2.1 z.2.2) ∘ J
  have hM : Measurable M := (hMeas mark).comp hJ
  have hMBound (z : Z) : ‖M z‖ ≤ C := hNorm mark b z.1.1 z.1.2
  have hMSupport (z : Z) : M z ≠ 0 → z.1 ∈ U ×ˢ V := hSupport mark b z.1.1 z.1.2
  have hp := responseCalibration_positionPair_bound (α := α) (β := β) (τ := τ)
    (f := f) (g := g) hU hV
    (rawActiveCut_finite j p) (rawActiveCut_finite j n) (raw_memLp F p m y) (raw_memLp F n m x)
    hC (K := M) hM.aestronglyMeasurable hMBound hMSupport
  change ‖∫ z, M z * conj (f (z.1.1,z.2)) * g (z.1.2,z.2) ∂((α.prod β).prod τ)‖ ≤ _
  refine (norm_integral_le_integral_norm (fun z => M z * conj (f (z.1.1,z.2)) * g (z.1.2,z.2))).trans
    (hp.2.trans ?_)
  have h₁ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (raw_sq_le S m p y)
    (measureReal_nonneg (μ := β) (s := V)))
  have h₂ := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (raw_sq_le S m n x)
    (measureReal_nonneg (μ := α) (s := U)))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left h₁ hC) h₂ (Real.sqrt_nonneg _)
    (mul_nonneg hC (Real.sqrt_nonneg _))).trans_eq ?_
  change C * Real.sqrt (β.real V * (Rp * ‖y‖^2)) * Real.sqrt (α.real U * (Rn * ‖x‖^2)) = _
  rw [← mul_assoc (β.real V), ← mul_assoc (α.real U),
    Real.sqrt_mul' _ (sq_nonneg ‖y‖), Real.sqrt_mul' _ (sq_nonneg ‖x‖),
    Real.sqrt_sq (norm_nonneg y), Real.sqrt_sq (norm_nonneg x)]
  ac_rfl

/-- A cap-independent bound on the eight original fixed-stage rows. The
coefficient may depend on spectator occupation, and the two exterior
factors keep their sharp annular counts. -/
theorem installedPositionRow_fixed_annular_le (hL : 0 < L) (hr : 0 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (D : ℝ) (place : Option ResponseCalibrationSevenSlots)
      (s t : ℕ) (x y : H.E),
      ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
        (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {(s : ℝ)} x = x →
      ((relativeEntry_countBandNumber (responseCalibrationOutsideAnnulus (radius B.1))
        (responseCalibration_outsideAnnulus_measurable (radius B.1))).spectral S).P {(t : ℝ)} y = y →
      let mark := responseCalibrationPositionMark ω place
      ‖responseCalibrationPositionRow (m := m) S c r D ω (installedPolarizedKernel c B L r ε) place x y‖ ≤
        (responseCalibrationMarkCost c (radius B.1) (mark (.inl 1)) *
          responseCalibrationMarkCost c (radius B.1) (mark (.inl 0))) *
        (C * Real.sqrt (installedPositionAnnularMass c B r D S m (i+1) s x) *
          Real.sqrt (installedPositionAnnularMass c B r D S m (o+1) t y)) := by
  obtain ⟨C, hC, hMiddle⟩ := installedPositionMiddleForm_fixed_le c B L r ε S m hL hr
  refine ⟨C, hC, fun D place s t x y hx hy => ?_⟩
  refine installedPositionRow_annular_le c B L r D ε S m hL hr place s t x y hx hy hC ?_
  exact fun d => ae_of_all _ fun b => hMiddle _ b _ _

end QG.Scalar.Scattering.ParticleCalibration
