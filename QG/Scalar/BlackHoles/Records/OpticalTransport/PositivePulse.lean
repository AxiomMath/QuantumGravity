import QG.Canonical.AppliedControls
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.BoundedBlockSpectrum
import QG.Spectral.Calculus
import QG.Witness.Continuum
import QG.Spectral.Transport
import QG.Spectral.Translations
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-! Positive pulse generators for the installed unitaries. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Spectral
open QG.Canonical.AppliedControls
open QG.Scalar.Binding.BoundedBlockSpectrum (continuousSpectrum continuousSpectrum_bounded)

variable {H : Hilbert}

private def positiveAngle (z : ℂ) : ℝ :=
  if z.arg ≤ 0 then -z.arg else 2 * Real.pi - z.arg

private theorem positiveAngle_measurable : Measurable positiveAngle :=
  Measurable.ite (measurableSet_le Complex.measurable_arg measurable_const)
    Complex.measurable_arg.neg (measurable_const.sub Complex.measurable_arg)

private theorem positiveAngle_branch (z : ℂ) : positiveAngle z ∈ Ico 0 (2 * Real.pi) := by
  unfold positiveAngle
  split_ifs with hz
  · exact ⟨neg_nonneg.mpr hz, by linarith [Complex.neg_pi_lt_arg z, Real.pi_pos]⟩
  · exact ⟨by linarith [Complex.arg_le_pi z, Real.pi_pos], by linarith⟩

private theorem forward_positiveAngle {z : ℂ} (hz : ‖z‖ = 1) :
    forward 1 1 (positiveAngle z) = z := by
  have hf : Complex.exp ((z.arg : ℂ) * Complex.I) = z := by
    simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z
  unfold forward positiveAngle
  simp only [one_mul, div_one]
  split_ifs with ha
  · rw [show -Complex.I * ((-z.arg : ℝ) : ℂ) = (z.arg : ℂ) * Complex.I by push_cast; ring, hf]
  · rw [show -Complex.I * ((2 * Real.pi - z.arg : ℝ) : ℂ) =
      (z.arg : ℂ) * Complex.I - 2 * Real.pi * Complex.I by push_cast; ring,
      Complex.exp_sub, Complex.exp_two_pi_mul_I, div_one, hf]

private theorem unitaryOp_mem_unitary (U : Unitary H H) : unitaryOp U ∈ unitary (Op H) := by
  rw [Unitary.mem_iff]
  change (unitaryOp U).adjoint * unitaryOp U = 1 ∧
    unitaryOp U * (unitaryOp U).adjoint = 1
  rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
  exact ⟨ContinuousLinearMap.ext U.symm_apply_apply, ContinuousLinearMap.ext U.apply_symm_apply⟩

private def unitaryResolution (U : Unitary H H) :
    Spectral H (spectrum ℂ (unitaryOp U)) :=
  continuousSpectrum (cfcHom (isStarNormal_of_mem_unitary (unitaryOp_mem_unitary U)))

private theorem unitaryResolution_coordinate (U : Unitary H H) :
    (unitaryResolution U).bounded Subtype.val = unitaryOp U := by
  let hU := isStarNormal_of_mem_unitary (unitaryOp_mem_unitary U)
  let f : C(spectrum ℂ (unitaryOp U), ℂ) := ⟨Subtype.val, continuous_subtype_val⟩
  exact (continuousSpectrum_bounded (cfcHom hU) f).trans (cfcHom_id hU)

/-- Take the positive Borel logarithm on the original Hilbert space.
Its branch assigns zero to the fixed subspace of the given unitary. -/
def positiveUnitaryLog (U : Unitary H H) : Spectrum H :=
  (marginal (unitaryResolution U) (positiveAngle_measurable.comp measurable_subtype_coe)).spectral

theorem positiveUnitaryLog_branch (U : Unitary H H) :
    (positiveUnitaryLog U).P (Ico 0 (2 * Real.pi)) = 1 := by
  change (unitaryResolution U).P ((positiveAngle ∘ Subtype.val) ⁻¹' Ico 0 (2 * Real.pi)) = 1
  rw [show (positiveAngle ∘ (Subtype.val : spectrum ℂ (unitaryOp U) → ℂ)) ⁻¹'
    Ico 0 (2 * Real.pi) = univ from eq_univ_of_forall fun z => positiveAngle_branch z]
  exact (unitaryResolution U).unit

theorem positiveUnitaryLog_applied (U : Unitary H H) :
    (positiveUnitaryLog U).bounded (forward 1 1) = unitaryOp U := by
  unfold positiveUnitaryLog
  rw [marginalBounded _ _ (forwardBB 1 1)]
  convert unitaryResolution_coordinate U using 2
  ext z
  exact forward_positiveAngle (spectrum.norm_eq_one_of_unitary (unitaryOp_mem_unitary U) z.property)

private theorem clippedLog_borel :
    IsBoundedBorel (fun e : ℝ => ((min (2 * Real.pi) (max 0 e) : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, 2 * Real.pi, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (le_min (by positivity) (le_max_left _ _))]
  exact min_le_left _ _

/-- The clipped positive control is the full bounded generator on every
input of the installed operator graph. -/
theorem positiveUnitaryLog_graph (U : Unitary H H) (v : H.E) :
    Graph (positiveUnitaryLog U).operator v (logValue (positiveUnitaryLog U) v) := by
  let S := positiveUnitaryLog U
  let B := Ico (0 : ℝ) (2 * Real.pi)
  let _ := S.finite v
  have hm := S.mass v B measurableSet_Ico
  change (S.law v).real B = ‖S.P B v‖ ^ 2 at hm
  rw [show S.P B = 1 from positiveUnitaryLog_branch U, one_apply_eq_self, ← lawMass S] at hm
  have hm' := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hm
  have ha : ∀ᵐ e ∂S.law v, e ∈ B := by
    rw [ae_iff]
    change S.law v Bᶜ = 0
    rw [measure_compl measurableSet_Ico (measure_ne_top _ _), hm', tsub_self]
  change Graph (S.mult freq) v _
  apply (graphCongr S freqMeas clippedLog_borel.1 ?_).mpr (graphBounded S clippedLog_borel v)
  filter_upwards [ha] with e he
  change (e : ℂ) = ((min (2 * Real.pi) (max 0 e) : ℝ) : ℂ)
  rw [max_eq_right he.1, min_eq_right he.2.le]

theorem positiveUnitaryLog_fixed (U : Unitary H H) (v : H.E) (hv : U v = v) :
    logValue (positiveUnitaryLog U) v = 0 := by
  let S := unitaryResolution U
  let f : spectrum ℂ (unitaryOp U) → ℂ := Subtype.val
  have hf : IsBoundedBorel f := ⟨measurable_subtype_coe, 1, fun z =>
    (spectrum.norm_eq_one_of_unitary (unitaryOp_mem_unitary U) z.property).le⟩
  have hg : Graph (S.mult f) v v := by
    have h := graphBounded S hf v
    change Graph (S.mult f) v ((unitaryResolution U).bounded Subtype.val v) at h
    rwa [unitaryResolution_coordinate, show unitaryOp U v = v from hv] at h
  have hz : f + (fun _ => (-1 : ℂ)) =ᵐ[S.law v] 0 := by
    apply (graphZero S (hf.1.add measurable_const)).mp
    simpa only [neg_one_smul, add_neg_cancel] using
      graphAdd hf.1 measurable_const hg (graphConst S v (-1))
  unfold logValue positiveUnitaryLog
  rw [marginalBounded _ _ clippedLog_borel]
  have hb : IsBoundedBorel
      ((fun e : ℝ => ((min (2 * Real.pi) (max 0 e) : ℝ) : ℂ)) ∘
        (positiveAngle ∘ f)) := by
    obtain ⟨C, hC⟩ := clippedLog_borel.2
    exact ⟨clippedLog_borel.1.comp (positiveAngle_measurable.comp hf.1), C, fun z => hC _⟩
  change S.bounded _ v = 0
  apply graphUnique (graphBounded S hb v)
  apply (graphZero S hb.1).mpr
  filter_upwards [hz] with z he
  have h : (z : ℂ) = 1 := by
    change (z : ℂ) + -1 = 0 at he
    exact eq_of_sub_eq_zero he
  simp [Function.comp_def, f, h, positiveAngle, Real.pi_pos.le]

private def angleApprox (n : ℕ) (z : ℂ) : ℝ :=
  let a := Real.arccos z.re
  a + min 1 (max 0 ((n : ℝ) * z.im)) * (2 * Real.pi - 2 * a)

private theorem angleApprox_bound (n : ℕ) (z : ℂ) :
    angleApprox n z ∈ Icc 0 (2 * Real.pi) := by
  let a := Real.arccos z.re
  let w := min 1 (max 0 ((n : ℝ) * z.im))
  have hw : 0 ≤ w := le_min zero_le_one (le_max_left _ _)
  have hw' : w ≤ 1 := min_le_left _ _
  have ha := Real.arccos_nonneg z.re
  have hd : 0 ≤ 2 * Real.pi - 2 * a := by
    dsimp [a]
    linarith [Real.arccos_le_pi z.re]
  change 0 ≤ a + w * (2 * Real.pi - 2 * a) ∧
    a + w * (2 * Real.pi - 2 * a) ≤ 2 * Real.pi
  exact ⟨add_nonneg ha (mul_nonneg hw hd), by
    linarith [mul_le_mul_of_nonneg_right hw' hd]⟩

private theorem angleApprox_eventually {z : ℂ} (hz : ‖z‖ = 1) :
    (fun n => angleApprox n z) =ᶠ[atTop] fun _ => positiveAngle z := by
  by_cases him : 0 < z.im
  · have ha : z.arg = Real.arccos z.re := by rw [Complex.arg_of_im_pos him, hz, div_one]
    have harg : 0 < z.arg := by
      by_contra! hn
      have hzero := le_antisymm hn (Complex.arg_nonneg_iff.mpr him.le)
      have hsin := Complex.sin_arg z
      rw [hzero, Real.sin_zero, hz, div_one] at hsin
      exact him.ne' hsin.symm
    obtain ⟨N, hN⟩ := exists_nat_ge (1 / z.im)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hmul : 1 ≤ (n : ℝ) * z.im := (div_le_iff₀ him).mp (hN.trans (by exact_mod_cast hn))
    rw [positiveAngle, ite_eq_right harg.not_ge]
    simp only [angleApprox, max_eq_right (zero_le_one.trans hmul), min_eq_left hmul, one_mul, ha]
    ring
  have hzero (n : ℕ) : max 0 ((n : ℝ) * z.im) = 0 :=
    max_eq_left (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (le_of_not_gt him))
  by_cases hneg : z.im < 0
  · have ha : z.arg = -Real.arccos z.re := by rw [Complex.arg_of_im_neg hneg, hz, div_one]
    refine Eventually.of_forall fun n => ?_
    simp only [angleApprox, hzero, min_eq_right zero_le_one, zero_mul, add_zero, positiveAngle, ha,
      ite_eq_left (neg_nonpos.mpr (Real.arccos_nonneg _)), neg_neg]
  have him0 : z.im = 0 := le_antisymm (le_of_not_gt him) (le_of_not_gt hneg)
  have hzreal : z = (z.re : ℂ) := Complex.ext rfl (by simpa using him0)
  have hre : |z.re| = 1 := by rwa [hzreal, Complex.norm_real] at hz
  refine Eventually.of_forall fun n => ?_
  simp only [angleApprox, hzero, min_eq_right zero_le_one, zero_mul, add_zero]
  rcases eq_or_eq_neg_of_abs_eq hre with hpos | hneg
  · have h : z = 1 := by rw [hzreal, hpos, Complex.ofReal_one]
    simp [h, positiveAngle]
  · have h : z = -1 := by rw [hzreal, hneg, Complex.ofReal_neg, Complex.ofReal_one]
    rw [hneg, Real.arccos_neg_one, show positiveAngle z = Real.pi by
      rw [h, positiveAngle, Complex.arg_neg_one, ite_eq_right Real.pi_pos.not_ge]
      ring]

/-- The Borel logarithm belongs to the same generated observable algebra
as the unitary. The full positive branch respects the original spectators. -/
theorem positiveUnitaryLog_mem_generated (U : Unitary H H) {A : Algebra H}
    (hU : unitaryOp U ∈ A) : logValue (positiveUnitaryLog U) ∈ generated A := by
  let N := isStarNormal_of_mem_unitary (unitaryOp_mem_unitary U)
  let S := unitaryResolution U
  let g : spectrum ℂ (unitaryOp U) → ℂ := fun z => (positiveAngle z : ℂ)
  have hg : IsBoundedBorel g := ⟨(positiveAngle_measurable.comp measurable_subtype_coe).complex_ofReal,
    2 * Real.pi, fun z => by
      rw [Complex.norm_real, Real.norm_of_nonneg (positiveAngle_branch z).1]
      exact (positiveAngle_branch z).2.le⟩
  let a (n : ℕ) : C(spectrum ℂ (unitaryOp U), ℂ) :=
    ⟨fun z => (angleApprox n z : ℂ), by
      apply Complex.continuous_ofReal.comp
      unfold angleApprox
      have hre := Complex.continuous_re.comp
        (continuous_subtype_val : Continuous (Subtype.val : spectrum ℂ (unitaryOp U) → ℂ))
      have him := Complex.continuous_im.comp
        (continuous_subtype_val : Continuous (Subtype.val : spectrum ℂ (unitaryOp U) → ℂ))
      fun_prop⟩
  have ha (n : ℕ) : IsBoundedBorel (a n) :=
    ⟨(a n).continuous.measurable, 2 * Real.pi, fun z => by
      change ‖(angleApprox n z : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (angleApprox_bound n z).1]
      exact (angleApprox_bound n z).2⟩
  have hlim (v : H.E) : Tendsto (fun n => S.bounded (a n) v) atTop (𝓝 (S.bounded g v)) := by
    apply boundedTendsto S ha hg v (C := 2 * Real.pi)
    · refine Eventually.of_forall fun n => ae_of_all _ fun z => ?_
      change ‖(angleApprox n z : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (angleApprox_bound n z).1]
      exact (angleApprox_bound n z).2
    · refine ae_of_all _ fun z => tendsto_const_nhds.congr' ?_
      filter_upwards [angleApprox_eventually (spectrum.norm_eq_one_of_unitary
        (unitaryOp_mem_unitary U) z.property)] with n hn
      exact congrArg (fun r : ℝ => (r : ℂ)) hn.symm
  have he : logValue (positiveUnitaryLog U) = S.bounded g := by
    unfold logValue positiveUnitaryLog
    rw [marginalBounded _ _ clippedLog_borel]
    congr 1
    funext z
    change ((min (2 * Real.pi) (max 0 (positiveAngle z)) : ℝ) : ℂ) = _
    rw [max_eq_right (positiveAngle_branch z).1, min_eq_right (positiveAngle_branch z).2.le]
  rw [he]
  intro T hT
  have h₁ := (hT _ (Or.inl hU)).symm
  have h₂ := (hT _ (Or.inr ⟨unitaryOp U, hU, rfl⟩)).symm
  have hc (n : ℕ) : Commute (S.bounded (a n)) T := by
    rw [show S.bounded (a n) = cfcHom N (a n) from continuousSpectrum_bounded _ _]
    exact Commute.cfcHom N h₁ h₂ (a n)
  apply ContinuousLinearMap.ext
  intro v
  change S.bounded g (T v) = T (S.bounded g v)
  apply tendsto_nhds_unique (hlim (T v))
  exact ((T.continuous.tendsto _).comp (hlim v)).congr fun n =>
    (DFunLike.congr_fun (hc n).eq v).symm

/-- Equip the actual positive pulse with a fixed logarithm and smooth density. -/
def positivePulse (U : Unitary H H) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) : Pulse H where
  first := a
  last := b
  inside := hab
  shape := φ
  envelope := hφ
  Z := fun _ => positiveUnitaryLog U
  branch := by
    intro q
    have hs : Ico (0 : ℝ) (2 * Real.pi) ⊆ Icc 0 (2 * Real.pi) := Ico_subset_Icc_self
    have he := (positiveUnitaryLog U).inter (Ico 0 (2 * Real.pi)) (Icc 0 (2 * Real.pi))
      measurableSet_Ico measurableSet_Icc
    rw [inter_eq_left.mpr hs, positiveUnitaryLog_branch, one_mul] at he
    exact he.symm

theorem positivePulse_applied (U : Unitary H H) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (q : ℝ) :
    (positivePulse U hab φ hφ).applied q = unitaryOp U :=
  positiveUnitaryLog_applied U

theorem positivePulse_op_smooth (U : Unitary H H) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (n : ℕ) :
    ContDiff ℝ n (positivePulse U hab φ hφ).op :=
  (hφ.1 n).smul contDiff_const

theorem positivePulse_op_norm_le (U : Unitary H H) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (q : ℝ) :
    ‖(positivePulse U hab φ hφ).op q‖ ≤ φ q * (2 * Real.pi) := by
  change ‖φ q • logValue (positiveUnitaryLog U)‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (hφ.2.1 q)]
  exact mul_le_mul_of_nonneg_left (boundedNorm _ clippedLog_borel (by positivity)
    (fun e => by
      rw [Complex.norm_real, Real.norm_of_nonneg (le_min (by positivity) (le_max_left _ _))]
      exact min_le_left _ _)) (hφ.2.1 q)

/-- Transport a single positive branch along the installed placement path.
The full-space action carries the fixed part of the unitary as well. -/
def placedPositivePulse (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) : Pulse H where
  first := a
  last := b
  inside := hab
  shape := φ
  envelope := hφ
  Z := fun q => (Witness.carriedPVM (W q) (positiveUnitaryLog U)).spectral
  branch := by
    intro q
    change carry (W q) ((positiveUnitaryLog U).P (Icc 0 (2 * Real.pi))) = 1
    have h := (positivePulse U hab φ hφ).branch q
    change (positiveUnitaryLog U).P (Icc 0 (2 * Real.pi)) = 1 at h
    rw [h]
    apply ContinuousLinearMap.ext
    intro v
    rw [carryApply, one_apply_eq_self, (W q).apply_symm_apply, one_apply_eq_self]

private theorem placedPositivePulse_bounded (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b)
    (q : ℝ) {g : ℝ → ℂ} (hg : IsBoundedBorel g) :
    ((placedPositivePulse U W hab φ hφ).Z q).bounded g =
      unitaryOp (W q) * (positiveUnitaryLog U).bounded g * (unitaryOp (W q)).adjoint := by
  apply ContinuousLinearMap.ext
  intro v
  rw [show (unitaryOp (W q)).adjoint = unitaryOp (W q).symm from (W q).adjoint_eq_symm]
  obtain ⟨u, rfl⟩ := (W q).surjective v
  change ((placedPositivePulse U W hab φ hφ).Z q).bounded g (W q u) =
    W q ((positiveUnitaryLog U).bounded g ((W q).symm (W q u)))
  rw [(W q).symm_apply_apply]
  exact (transportBounded (Witness.carried (W q) (positiveUnitaryLog U)) hg u).symm

theorem placedPositivePulse_applied (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (q : ℝ) :
    (placedPositivePulse U W hab φ hφ).applied q =
      unitaryOp (W q) * unitaryOp U * (unitaryOp (W q)).adjoint := by
  unfold Pulse.applied
  rw [placedPositivePulse_bounded U W hab φ hφ q (forwardBB 1 1),
    positiveUnitaryLog_applied]

theorem placedPositivePulse_op (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (q : ℝ) :
    (placedPositivePulse U W hab φ hφ).op q =
      φ q • (unitaryOp (W q) * logValue (positiveUnitaryLog U) * (unitaryOp (W q)).adjoint) :=
  congrArg (φ q • ·) (placedPositivePulse_bounded U W hab φ hφ q clippedLog_borel)

theorem placedPositivePulse_op_continuous (U : Unitary H H) (W : ℝ → Unitary H H)
    {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b)
    (hW : Continuous (fun q => unitaryOp (W q))) :
    Continuous (placedPositivePulse U W hab φ hφ).op := by
  rw [show (placedPositivePulse U W hab φ hφ).op = _ from
    funext (placedPositivePulse_op U W hab φ hφ)]
  have hφc := (hφ.1 0).continuous
  have hWa : Continuous (fun q => (unitaryOp (W q)).adjoint) :=
    (continuous_star : Continuous (star : Op H → Op H)).comp hW
  exact hφc.smul ((hW.mul continuous_const).mul hWa)

/-- A pulse remains in the algebra generated by its exact gate. -/
theorem positivePulse_op_mem_generated (U : Unitary H H) {A : Algebra H}
    (hU : unitaryOp U ∈ A) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (q : ℝ) :
    (positivePulse U hab φ hφ).op q ∈ generated A := by
  intro T hT
  change Commute (φ q • logValue (positiveUnitaryLog U)) T
  have h := positiveUnitaryLog_mem_generated U hU T hT
  show (φ q • logValue (positiveUnitaryLog U)) * T =
    T * (φ q • logValue (positiveUnitaryLog U))
  rw [smul_mul_assoc, mul_smul_comm, h.eq]

/-- If a unitary fixes the orthogonal complement of finitely many supplied
orthonormal axes, the positive logarithm is supported on those axes. -/
theorem positiveUnitaryLog_finite_support (U : Unitary H H)
    {ι : Type*} [Fintype ι] (e : ι → H.E) (he : Orthonormal ℂ e)
    (hfix : ∀ v, (∀ j, ⟪e j, v⟫_ℂ = 0) → U v = v) :
    logValue (positiveUnitaryLog U) =
      ∑ j, ScalarModel.outer (logValue (positiveUnitaryLog U) (e j)) (e j) := by
  let L := logValue (positiveUnitaryLog U)
  apply ContinuousLinearMap.ext
  intro v
  let p := ∑ j, ⟪e j, v⟫_ℂ • e j
  have hz : L (v - p) = 0 := by
    apply positiveUnitaryLog_fixed U
    apply hfix
    intro j
    rw [inner_sub_right, he.inner_right_fintype, sub_self]
  rw [map_sub, sub_eq_zero] at hz
  change L v = (∑ j, ScalarModel.outer (L (e j)) (e j)) v
  rw [hz]
  simp [p, ScalarModel.outer, sum_apply]

private theorem outer_continuous {α : Type*} [TopologicalSpace α]
    {v w : α → H.E} (hv : Continuous v) (hw : Continuous w) :
    Continuous (fun q => ScalarModel.outer (v q) (w q)) := by
  simp only [ScalarModel.outer, InnerProductSpace.rankOne_def']
  exact (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℂ) (E := H.E)).continuous).comp hv).clm_comp
    ((innerSL ℂ).continuous.comp hw)

/-- Full operator-norm continuity of the placed gate follows from strong
continuity on the finite support, including the images under its logarithm. -/
theorem placedPositivePulse_op_continuous_of_finite_support (U : Unitary H H)
    (W : ℝ → Unitary H H) {a b : ℝ} (hab : a < b) (φ : ℝ → ℝ) (hφ : smoothDensity φ a b)
    {ι : Type*} [Fintype ι] (e : ι → H.E) (he : Orthonormal ℂ e)
    (hfix : ∀ v, (∀ j, ⟪e j, v⟫_ℂ = 0) → U v = v)
    (hW : ∀ v, Continuous (fun q => W q v)) :
    Continuous (placedPositivePulse U W hab φ hφ).op := by
  let L := logValue (positiveUnitaryLog U)
  have hL := positiveUnitaryLog_finite_support U e he hfix
  have heq (q : ℝ) :
      unitaryOp (W q) * L * (unitaryOp (W q)).adjoint =
        ∑ j, ScalarModel.outer (W q (L (e j))) (W q (e j)) := by
    change unitaryOp (W q) * logValue (positiveUnitaryLog U) * (unitaryOp (W q)).adjoint = _
    conv_lhs => rw [hL]
    rw [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    apply ContinuousLinearMap.ext
    intro v
    change W q (ScalarModel.outer (L (e j)) (e j) ((unitaryOp (W q)).adjoint v)) =
      ScalarModel.outer (W q (L (e j))) (W q (e j)) v
    rw [show (unitaryOp (W q)).adjoint = unitaryOp (W q).symm from (W q).adjoint_eq_symm]
    obtain ⟨v, rfl⟩ := (W q).surjective v
    change W q (⟪e j, (W q).symm (W q v)⟫_ℂ • L (e j)) =
      ⟪W q (e j), W q v⟫_ℂ • W q (L (e j))
    rw [(W q).symm_apply_apply, map_smul, (W q).inner_map_map]
  have hp : (placedPositivePulse U W hab φ hφ).op =
      fun q => φ q • ∑ j, ScalarModel.outer (W q (L (e j))) (W q (e j)) := by
    funext q
    exact (placedPositivePulse_op U W hab φ hφ q).trans (congrArg (φ q • ·) (heq q))
  rw [hp]
  exact (hφ.1 0).continuous.smul (continuous_finsetSum _ fun j _ =>
    outer_continuous (hW (L (e j))) (hW (e j)))

end QG.Scalar.Records
