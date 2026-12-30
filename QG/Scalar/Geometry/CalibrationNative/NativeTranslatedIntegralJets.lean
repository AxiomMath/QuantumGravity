import QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation

/-! Differentiation and uniform bounds for Lebesgue integrals on the
fixed translation support of a native fraction germ. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.NativeStageDifferentiation
open ScalarModel
open private partialFirst_contDiff from QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation

universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- At every finite order, the compact spatial integral commutes with
the Fréchet derivative in the entrance parameters alone. -/
theorem iteratedFDeriv_compactIntegral {K : Set Space3} (hK : IsCompact K) (k : ℕ)
    {F : E × Space3 → V} (hF : ContDiff ℝ k F) (p : E) :
    iteratedFDeriv ℝ k (compactIntegral K F) p =
      ∫ y in K, iteratedFDeriv ℝ k (fun b : E => F (b, y)) p := by
  induction k generalizing V with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let I := (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hInt : IntegrableOn (fun y => F (p, y)) K :=
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hK
    exact (I.integral_comp_comm hInt).symm
  | succ k ih =>
    have hS : ContDiff ℝ ((k : ℕ∞) + 1) F := by exact_mod_cast hF
    have h₁ : ContDiff ℝ 1 F := hS.of_le (by
      exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hFDeriv : fderiv ℝ (compactIntegral K F) = compactIntegral K (partialFirst F) :=
      funext fun b => (compactIntegral_hasFDerivAt h₁ hK b).fderiv
    have hSlice (y : Space3) :
        fderiv ℝ (fun b : E => F (b, y)) = fun b => partialFirst F (b, y) := by
      funext b
      exact ((h₁.differentiable one_ne_zero (b, y)).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_left b y)).fderiv
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hFDeriv,
      ih (partialFirst_contDiff hS)]
    let I := (continuousMultilinearCurryRightEquiv' ℝ k E V).symm.toLinearIsometry
    have hMap := I.integral_comp_comm (μ := volume.restrict K)
      (fun y => iteratedFDeriv ℝ k (fun b : E => partialFirst F (b, y)) p)
    refine hMap.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    simp only [I, LinearIsometryEquiv.coe_toLinearIsometry,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hSlice]

/-- A price uniform over the physical translation support pays exactly its
Lebesgue volume, with no additional derivative loss. -/
theorem norm_iteratedFDeriv_compactIntegral_le {K : Set Space3} (hK : IsCompact K) (k : ℕ)
    {F : E × Space3 → V} (hF : ContDiff ℝ k F) (p : E) {D : ℝ}
    (hD : ∀ y ∈ K, ‖iteratedFDeriv ℝ k (fun b : E => F (b, y)) p‖ ≤ D) :
    ‖iteratedFDeriv ℝ k (compactIntegral K F) p‖ ≤ D * volume.real K := by
  rw [iteratedFDeriv_compactIntegral hK k hF]
  let μ := (volume : Measure Space3).restrict K
  have : IsFiniteMeasure μ := ⟨by simpa [μ] using hK.measure_lt_top (μ := volume)⟩
  have h := norm_integral_le_of_norm_le_const (μ := μ)
    (f := fun y => iteratedFDeriv ℝ k (fun b : E => F (b, y)) p) (C := D) (by
      filter_upwards [ae_restrict_mem hK.measurableSet] with y hy
      exact hD y hy)
  simpa [μ, measureReal_def] using h

end QG.Scalar.Geometry.NativeStageDifferentiation

namespace QG.Scalar.Geometry.NativeStageDifferentiation
open ScalarModel
open private partialFirst_contDiff from QG.Scalar.Geometry.CalibrationNative.NativeStageDifferentiation

universe u
variable {E V : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Derivatives also pass through the original whole-space translation
integral when the spatial prices are integrable on a common open germ. -/
theorem iteratedFDeriv_translationIntegral (k : ℕ) {F : E × Space3 → V}
    {U : Set E} (hU : IsOpen U) (hF : ContDiff ℝ k F)
    {W : ℕ → Space3 → ℝ} (hW : ∀ i ≤ k, Integrable (W i))
    (hPrice : ∀ i ≤ k, ∀ p ∈ U, ∀ y,
      ‖iteratedFDeriv ℝ i (fun b : E => F (b, y)) p‖ ≤ W i y) :
    ∀ p ∈ U, iteratedFDeriv ℝ k (fun b => ∫ y, F (b, y)) p =
      ∫ y, iteratedFDeriv ℝ k (fun b : E => F (b, y)) p := by
  induction k generalizing V W with
  | zero =>
    intro p hp
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let I := (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hInt : Integrable (fun y => F (p, y)) :=
      (hW 0 le_rfl).mono' (hF.continuous.comp
        (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun y => by simpa using hPrice 0 le_rfl p hp y)
    exact (I.integral_comp_comm hInt).symm
  | succ k ih =>
    have hS : ContDiff ℝ ((k : ℕ∞) + 1) F := by exact_mod_cast hF
    have h₁ : ContDiff ℝ 1 F := hS.of_le (by
      exact_mod_cast (show 1 ≤ k + 1 by omega))
    have hSlice (y : Space3) :
        fderiv ℝ (fun b : E => F (b, y)) = fun b => partialFirst F (b, y) := by
      funext b
      exact ((h₁.differentiable one_ne_zero (b, y)).hasFDerivAt.comp b
        (hasFDerivAt_prodMk_left b y)).fderiv
    have hPartial : ContDiff ℝ k (partialFirst F) := partialFirst_contDiff hS
    have hPartPrice (i : ℕ) (hi : i ≤ k) (p : E) (hp : p ∈ U) (y : Space3) :
        ‖iteratedFDeriv ℝ i (fun b : E => partialFirst F (b, y)) p‖ ≤ W (i + 1) y := by
      rw [← hSlice, norm_iteratedFDeriv_fderiv]
      exact hPrice (i + 1) (Nat.succ_le_succ hi) p hp y
    have hEq (p : E) (hp : p ∈ U) :
        fderiv ℝ (fun b => ∫ y, F (b, y)) p = ∫ y, partialFirst F (p, y) := by
      have hMeas (b : E) : AEStronglyMeasurable (fun y : Space3 => F (b, y)) volume :=
        (h₁.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      have hInt : Integrable (fun y => F (p, y)) :=
        (hW 0 (Nat.zero_le _)).mono' (hMeas p)
          (Filter.Eventually.of_forall fun y => by simpa using hPrice 0 (Nat.zero_le _) p hp y)
      apply HasFDerivAt.fderiv
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := U) (bound := W 1)
        (hU.mem_nhds hp) (Filter.Eventually.of_forall hMeas) hInt
        ((hPartial.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      · exact Filter.Eventually.of_forall fun y b hb =>
          by simpa using hPartPrice 0 (Nat.zero_le _) b hb y
      · exact hW 1 (Nat.succ_le_succ (Nat.zero_le _))
      · exact Filter.Eventually.of_forall fun y b _ =>
          (h₁.differentiable one_ne_zero (b, y)).hasFDerivAt.comp b (hasFDerivAt_prodMk_left b y)
    intro p hp
    have hNear : (fderiv ℝ (fun b => ∫ y, F (b, y))) =ᶠ[𝓝 p]
        fun b => ∫ y, partialFirst F (b, y) :=
      Filter.Eventually.mono (hU.mem_nhds hp) hEq
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      (hNear.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
      ih hPartial (fun i hi => hW (i + 1) (Nat.succ_le_succ hi)) hPartPrice p hp]
    let I := (continuousMultilinearCurryRightEquiv' ℝ k E V).symm.toLinearIsometry
    have hMap := I.integral_comp_comm (μ := volume)
      (fun y => iteratedFDeriv ℝ k (fun b : E => partialFirst F (b, y)) p)
    refine hMap.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun y => ?_))
    simp only [I, LinearIsometryEquiv.coe_toLinearIsometry,
      iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, hSlice]

/-- The same Lebesgue price bounds derivatives of the literal reading
difference whenever it agrees with the translated integral on the germ. -/
theorem norm_iteratedFDeriv_of_translationIntegral_germ (k : ℕ)
    {Q Fitted : E → V} {F : E × Space3 → V} {U : Set E} (hU : IsOpen U)
    {p : E} (hp : p ∈ U) (hF : ContDiff ℝ k F)
    {W : ℕ → Space3 → ℝ} (hW : ∀ i ≤ k, Integrable (W i))
    (hPrice : ∀ i ≤ k, ∀ b ∈ U, ∀ y,
      ‖iteratedFDeriv ℝ i (fun a : E => F (a, y)) b‖ ≤ W i y)
    (hEq : Q - Fitted =ᶠ[𝓝 p] fun b => ∫ y, F (b, y)) :
    ‖iteratedFDeriv ℝ k (Q - Fitted) p‖ ≤ ∫ y, W k y := by
  rw [(hEq.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
    iteratedFDeriv_translationIntegral k hU hF hW hPrice p hp]
  exact norm_integral_le_of_norm_le (hW k le_rfl)
    (Filter.Eventually.of_forall (hPrice k le_rfl p hp))

end QG.Scalar.Geometry.NativeStageDifferentiation
