import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionMarkedCoefficient
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionMiddleKernel

/-! Fixed-stage middle-column bounds from the exact installed coefficient. -/

noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 800000
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Removal Fields Recognition FittedTaylorWickSymmetry Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet
open private fourierNormalization from QG.Scalar.Geometry.Dirichlet.Fourier
open private cis_add_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

variable {j : ℕ} (c : Constants) (B : Assignment j) (L r : ℝ) (ε : Fin 3 → Bool)

local notation "o" => Fintype.card (TrialNegativeSlots ε)
local notation "i" => Fintype.card (TrialPositiveSlots ε)
local notation "ω" => responseCalibrationInstalledSlots ε
local notation "K" => responseCalibrationPolarizedPositionKernel c j (dyadicCut 0).rho step
  (patch L) r (radius B.1) (radius B.2.1) (unitBand j) (radius ∘ B.2.2) ω

abbrev installedPositionMiddleKernel :=
  responseCalibrationPositionMiddleKernel c j (dyadicCut 0).rho step (patch L) r
    (radius B.2.1) (radius ∘ B.2.2) ω

theorem installedPositionMiddleKernel_bounds (hL : 0 < L) (hr : r ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧
      (∀ mark, Measurable (fun z : Space3 × (Modes (o+1) × Modes (i+1)) =>
        installedPositionMiddleKernel c B L r ε mark z.1 z.2.1 z.2.2)) ∧
      (∀ mark b u v, ‖installedPositionMiddleKernel c B L r ε mark b u v‖ ≤ C) ∧
      ∀ mark b u v, installedPositionMiddleKernel c B L r ε mark b u v ≠ 0 →
        u.1 ∈ trialLegSet (unitBand j) (o+1) ∧ v.1 ∈ trialLegSet (unitBand j) (i+1) := by
  obtain ⟨k, hk⟩ := exists_norm_eq Space3 (radius_pos B.1).le
  have hkA : k ∈ annulus B.1 := by
    change ‖k‖ ∈ Ico _ _
    rw [hk]
    exact ⟨le_rfl, by linarith [radius_pos B.1]⟩
  have hw : 0 < einsteinOutsideWeight c B.1 k := by
    unfold einsteinOutsideWeight
    rw [ite_eq_left hkA, hk]
    exact mul_pos (lt_min one_pos (inv_pos.mpr (Real.sqrt_pos_of_pos (radius_pos B.1))))
      (Real.sqrt_pos_of_pos (mul_pos c.quantum (radius_pos B.1)))
  let w : ℂ := ((fourierNormalization * (einsteinOutsideWeight c B.1 k / r) : ℝ) : ℂ)
  have hw' : w ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    exact mul_ne_zero (by unfold fourierNormalization; positivity) (div_ne_zero hw.ne' hr)
  let q : ResponseCalibrationOutsideMode := (k, fun _ => default)
  let Z := Space3 × (Modes (o+1) × Modes (i+1))
  let J (z : Z) :=
    (z.1, (responseCalibrationJoinOuter (o+1) (q,z.2.1),
           responseCalibrationJoinOuter (i+1) (q,z.2.2)))
  have hJ : Measurable J := measurable_fst.prodMk
    (((responseCalibrationJoinOuter (o+1)).measurable.comp
        (measurable_const.prodMk measurable_snd.fst)).prodMk
      ((responseCalibrationJoinOuter (i+1)).measurable.comp
        (measurable_const.prodMk measurable_snd.snd)))
  let extend (mark : Fin 5 → Option Bool) : ResponseCalibrationSevenSlots → Option Bool :=
    Sum.elim (fun _ => none) mark
  have hfac (mark : Fin 5 → Option Bool) (z : Z) :
      K (extend mark) (J z).1 (J z).2.1 (J z).2.2 =
        w ^ 2 * installedPositionMiddleKernel c B L r ε mark z.1 z.2.1 z.2.2 := by
    change K (extend mark) z.1 (responseCalibrationJoinOuter _ (q,z.2.1))
      (responseCalibrationJoinOuter _ (q,z.2.2)) = _
    rw [responseCalibration_polarizedPositionKernel_split]
    simp only [ite_true, extend, Sum.elim_inl, Sum.elim_inr]
    change (conj (responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) none z.1 k) *
      responseCalibrationOutsideColumn c r (radius B.1) (unitBand j) none z.1 k) * _ = _
    have hc : conj (cis ⟪z.1,k⟫_ℝ) * cis ⟪z.1,k⟫_ℝ = 1 := by
      rw [show conj (cis ⟪z.1,k⟫_ℝ) = cis (-⟪z.1,k⟫_ℝ) by simp [cis, ← Complex.exp_conj]]
      rw [← cis_add_delay, neg_add_cancel]
      simp [cis]
    congr 1
    rw [installedOutsideColumn_eq, map_mul, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
    dsimp only [w]
    simp only [Complex.ofReal_mul]
    linear_combination (fourierNormalization : ℂ)^2 *
      ((einsteinOutsideWeight c B.1 k / r : ℝ) : ℂ)^2 * hc
  have hinv (mark : Fin 5 → Option Bool) (z : Z) :
      installedPositionMiddleKernel c B L r ε mark z.1 z.2.1 z.2.2 =
        (w ^ 2)⁻¹ * K (extend mark) (J z).1 (J z).2.1 (J z).2.2 := by
    rw [hfac, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hw'), one_mul]
  obtain ⟨C, hC, hB, hS⟩ := installedPolarizedMarkedKernel_fixedBound c B L r ε hL
  refine ⟨‖(w ^ 2)⁻¹‖ * C, mul_nonneg (norm_nonneg _) hC, ?_, ?_, ?_⟩
  · intro mark
    simp_rw [hinv]
    exact ((installedPolarizedMarkedKernel_measurable c B L r ε hL (extend mark)).comp hJ).const_mul _
  · intro mark b u v
    rw [hinv mark (b,u,v), norm_mul]
    exact mul_le_mul_of_nonneg_left (hB (extend mark) _ _ _) (norm_nonneg _)
  · intro mark b u v h
    have hfull : K (extend mark) (J (b,u,v)).1 (J (b,u,v)).2.1 (J (b,u,v)).2.2 ≠ 0 := by
      rw [hfac]
      exact mul_ne_zero (pow_ne_zero _ hw') h
    obtain ⟨hu, hv⟩ := hS _ _ _ _ hfull
    have htail (n : ℕ) (u : Modes n) (d : Fin n) :
        (responseCalibrationJoinOuter n (q,u)).1 (Fin.natAdd 1 d) = u.1 d := by
      rw [responseCalibrationJoinOuter, MeasurableEquiv.trans_apply, joinEquiv_apply]
      exact Fin.append_right _ _ _
    exact ⟨fun d => htail _ u d ▸ hu (Fin.natAdd 1 d), fun d => htail _ v d ▸ hv (Fin.natAdd 1 d)⟩

end QG.Scalar.Scattering.ParticleCalibration
