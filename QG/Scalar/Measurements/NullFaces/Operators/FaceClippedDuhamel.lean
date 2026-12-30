import QG.Scalar.Measurements.NullFaces.Operators.FaceUnusedSwap
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Bounded exponential and the vector Duhamel comparison along a specified orbit. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped ComplexConjugate InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition

variable {H K : Hilbert}

local instance : NormedAlgebra ℚ (Op H) := NormedAlgebra.restrictScalars ℚ ℂ (Op H)

def faceClippedEvolution (B : Op H) (t : ℝ) : Op H :=
  exp (t • (Complex.I • B))

private theorem faceClippedEvolution_norm (B : Op H) (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    ‖faceClippedEvolution B t v‖ = ‖v‖ := by
  have hSkew : t • (Complex.I • B) ∈ skewAdjoint (Op H) := by
    rw [skewAdjoint.mem_iff, star_smul, star_smul, hB.star_eq]
    simp [Complex.conj_I]
  exact ((faceClippedEvolution B t).norm_map_iff_adjoint_comp_self.mpr
    (Unitary.mem_iff.mp (exp_mem_unitary_of_mem_skewAdjoint hSkew)).1) v

def faceClippedUnitary (B : Op H) (hB : IsSelfAdjoint B) (t : ℝ) : Unitary H H :=
  LinearIsometryEquiv.ofSurjective
    { toLinearMap := (faceClippedEvolution B t).toLinearMap
      norm_map' := faceClippedEvolution_norm B hB t }
    (fun v => ⟨faceClippedEvolution B (-t) v, by
      change (faceClippedEvolution B t * faceClippedEvolution B (-t)) v = v
      rw [faceClippedEvolution, faceClippedEvolution,
        ← exp_add_of_commute (((Commute.refl (Complex.I • B)).smul_left t).smul_right (-t)),
        ← add_smul, add_neg_cancel, zero_smul, exp_zero, one_apply_eq_self]⟩)

theorem faceClippedUnitary_apply (B : Op H) (hB : IsSelfAdjoint B) (t : ℝ) (v : H.E) :
    faceClippedUnitary B hB t v = faceClippedEvolution B t v := rfl

private theorem faceClippedEvolution_zero (B : Op H) (v : H.E) :
    faceClippedEvolution B 0 v = v := by simp [faceClippedEvolution]

private theorem faceExponential_intertwines (B : Op H) (C : Op K) (T : Between H K)
    (h : ∀ v, C (T v) = T (B v)) (v : H.E) : exp C (T v) = T (exp B v) := by
  have hPow (n : ℕ) (x : H.E) : (C ^ n) (T x) = T ((B ^ n) x) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, h]
  have hC := (exp_series_hasSum_exp' (𝕂 := ℂ) C).mapL (ContinuousLinearMap.apply ℂ K.E (T v))
  have hB := ((exp_series_hasSum_exp' (𝕂 := ℂ) B).mapL
    (ContinuousLinearMap.apply ℂ H.E v)).mapL T
  simp only [ContinuousLinearMap.apply_apply, hPow, map_smul] at hC hB
  exact hC.unique hB

/-- A bounded intertwiner of the clipped generators also intertwines
their exponential unitaries for every time. -/
theorem faceClippedUnitary_intertwines (B : Op H) (C : Op K)
    (hB : IsSelfAdjoint B) (hC : IsSelfAdjoint C) (T : Between H K)
    (h : ∀ v, C (T v) = T (B v)) (t : ℝ) (v : H.E) :
    faceClippedUnitary C hC t (T v) = T (faceClippedUnitary B hB t v) := by
  simp only [faceClippedUnitary_apply, faceClippedEvolution]
  apply faceExponential_intertwines
  intro x
  simp only [smul_apply, h, RCLike.real_smul_eq_coe_smul (K := ℂ), map_smul]

theorem faceClippedUnitary_deriv (B : Op H) (hB : IsSelfAdjoint B) (v : H.E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => faceClippedUnitary B hB s v)
      (Complex.I • B (faceClippedUnitary B hB t v)) t := by
  have hd := hasDerivAt_exp_smul_const' (𝕂 := ℝ) (Complex.I • B) t
  have he := ((ContinuousLinearMap.apply ℂ H.E v).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt t hd
  exact he

private theorem faceClippedEvolution_reverseDeriv (B : Op H) (t s : ℝ) :
    HasDerivAt (fun q => (faceClippedEvolution B (t - q)).restrictScalars ℝ)
      (((-(faceClippedEvolution B (t - s) * (Complex.I • B))) : Op H).restrictScalars ℝ) s := by
  have hSub : HasDerivAt (fun q : ℝ => t - q) (-1) s := by
    simpa only [id_eq, neg_one_mul] using (hasDerivAt_id' s).const_sub t
  have h := (hasDerivAt_exp_smul_const (𝕂 := ℝ) (Complex.I • B) (t - s)).scomp s hSub
  have h' := (ContinuousLinearMap.restrictScalarsL ℂ H.E H.E ℝ ℝ).hasFDerivAt.comp_hasDerivAt s h
  simpa [faceClippedEvolution, Function.comp_def] using h'

/-- An exact Duhamel formula on one differentiable ordinary orbit.
The comparison generator is bounded, and its exponential is unitary. -/
theorem faceClippedDuhamel (B : Op H) (hB : IsSelfAdjoint B) (U : ℝ → Unitary H H)
    (v : H.E) (g : ℝ → H.E) (t : ℝ) (h₀ : U 0 v = v)
    (hDeriv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q => U q v) (Complex.I • g s) s)
    (hContinuous : Continuous g) :
    U t v - faceClippedUnitary B hB t v =
      ∫ s in 0..t, faceClippedUnitary B hB (t - s) (Complex.I • (g s - B (U s v))) := by
  let f (s : ℝ) := faceClippedEvolution B (t - s) (U s v)
  let k (s : ℝ) := faceClippedEvolution B (t - s) (Complex.I • (g s - B (U s v)))
  have hDerivF (s : ℝ) (hs : s ∈ uIcc 0 t) : HasDerivAt f (k s) s := by
    have h := (faceClippedEvolution_reverseDeriv B t s).clm_apply (hDeriv s hs)
    change HasDerivAt f
      (-(faceClippedEvolution B (t - s) (Complex.I • B (U s v))) +
        faceClippedEvolution B (t - s) (Complex.I • g s)) s at h
    convert h using 1
    dsimp only [k]
    rw [smul_sub, map_sub, sub_eq_add_neg, add_comm]
  have hc : ContinuousOn (fun s => U s v) (uIcc 0 t) :=
    fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt
  have hk : ContinuousOn k (uIcc 0 t) := by
    have hexp : Continuous (fun s : ℝ => faceClippedEvolution B (t - s)) :=
      NormedSpace.exp_continuous.comp ((continuous_const.sub continuous_id).smul continuous_const)
    exact hexp.continuousOn.clm_apply
      (continuousOn_const.smul (hContinuous.continuousOn.sub (B.continuous.comp_continuousOn hc)))
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hDerivF hk.intervalIntegrable
  have hEnd : f t = U t v := by
    dsimp only [f]
    rw [sub_self, faceClippedEvolution_zero]
  have hStart : f 0 = faceClippedUnitary B hB t v := by
    dsimp only [f]
    rw [sub_zero, h₀, faceClippedUnitary_apply]
  rw [hEnd, hStart] at he
  simpa only [faceClippedUnitary_apply, k] using he.symm

theorem faceClippedDuhamel_norm (B : Op H) (hB : IsSelfAdjoint B) (U : ℝ → Unitary H H)
    (v : H.E) (g : ℝ → H.E) {t : ℝ} (ht : 0 ≤ t) (h₀ : U 0 v = v)
    (hDeriv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q => U q v) (Complex.I • g s) s)
    (hContinuous : Continuous g) :
    ‖faceClippedUnitary B hB t v - U t v‖ ≤ ∫ s in 0..t, ‖g s - B (U s v)‖ := by
  rw [norm_sub_rev, faceClippedDuhamel B hB U v g t h₀ hDeriv hContinuous]
  have h :=
    intervalIntegral.norm_integral_le_integral_norm (a := 0) (b := t) (μ := volume)
      (f := fun s => faceClippedUnitary B hB (t - s) (Complex.I • (g s - B (U s v)))) ht
  simpa only [LinearIsometryEquiv.norm_map, norm_smul, Complex.norm_I, one_mul] using h

theorem faceClipping_integral_tendsto (B : ℕ → Op H) (R : Op H) (x : ℝ → H.E)
    (hx : Continuous x) {t M : ℝ} (ht : 0 ≤ t)
    (hLimit : ∀ s ∈ Icc 0 t, Tendsto (fun n => B n (x s)) atTop (𝓝 (R (x s))))
    (hBound : ∀ n s, s ∈ Icc 0 t → ‖R (x s) - B n (x s)‖ ≤ M) :
    Tendsto (fun n => ∫ s in 0..t, ‖R (x s) - B n (x s)‖) atTop (𝓝 0) := by
  have h := intervalIntegral.tendsto_integral_filter_of_dominated_convergence
    (μ := volume) (a := 0) (b := t) (f := fun _ => (0 : ℝ))
    (F := fun n s => ‖R (x s) - B n (x s)‖) (fun _ => M)
    (Eventually.of_forall fun n =>
      (((R.continuous.comp hx).sub ((B n).continuous.comp hx)).norm).aestronglyMeasurable)
    (Eventually.of_forall fun n => ae_of_all _ fun s hs => by
      rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
      apply hBound n s
      rw [uIoc_of_le ht] at hs
      exact ⟨hs.1.le, hs.2⟩)
    (intervalIntegrable_const)
    (ae_of_all _ fun s hs => by
      rw [uIoc_of_le ht] at hs
      simpa only [sub_self, norm_zero] using
        ((tendsto_const_nhds (x := R (x s))).sub (hLimit s ⟨hs.1.le, hs.2⟩)).norm)
  simpa only [intervalIntegral.integral_zero] using h

theorem faceClippedDuhamel_additive_bound
    (B : Op H) (hB : IsSelfAdjoint B) (G R : Op H) (U : ℝ → Unitary H H)
    (v : H.E) {t β κ : ℝ} (ht : 0 ≤ t) (h₀ : U 0 v = v)
    (hOrbit : Continuous (fun q => U q v))
    (hDeriv : ∀ s ∈ uIcc 0 t, HasDerivAt (fun q => U q v) (Complex.I • G (U s v)) s)
    (hCompare : ∀ s ∈ Icc 0 t, ‖G (U s v) - R (U s v)‖ ≤ β)
    (hClip : (∫ s in 0..t, ‖R (U s v) - B (U s v)‖) ≤ κ) :
    ‖faceClippedUnitary B hB t v - U t v‖ ≤ t * β + κ := by
  have hCG := G.continuous.comp hOrbit
  have hCR := R.continuous.comp hOrbit
  have hCB := B.continuous.comp hOrbit
  have hRI : IntervalIntegrable (fun s => ‖R (U s v) - B (U s v)‖) volume 0 t :=
    (hCR.sub hCB).norm.intervalIntegrable _ _
  calc
    _ ≤ ∫ s in 0..t, ‖G (U s v) - B (U s v)‖ :=
      faceClippedDuhamel_norm B hB U v _ ht h₀ hDeriv hCG
    _ ≤ ∫ s in 0..t, (β + ‖R (U s v) - B (U s v)‖) := by
      apply intervalIntegral.integral_mono_on ht
        ((hCG.sub hCB).norm.intervalIntegrable _ _)
        ((continuous_const.add (hCR.sub hCB).norm).intervalIntegrable _ _)
      intro s hs
      change ‖G (U s v) - B (U s v)‖ ≤ β + ‖R (U s v) - B (U s v)‖
      exact (norm_sub_le_norm_sub_add_norm_sub (G (U s v)) (R (U s v)) (B (U s v))).trans
        (add_le_add (hCompare s hs) le_rfl)
    _ = t * β + (∫ s in 0..t, ‖R (U s v) - B (U s v)‖) := by
      rw [intervalIntegral.integral_add (f := fun _ => β) intervalIntegrable_const hRI,
        intervalIntegral.integral_const, sub_zero, smul_eq_mul]
    _ ≤ _ := add_le_add le_rfl hClip

end QG.Scalar.Laboratory
