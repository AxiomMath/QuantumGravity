import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedFrozenCrossing
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Real multilinear differentiation of the measured crossing in its original product (L^2). -/

noncomputable section
open MeasureTheory Set NormedSpace
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

set_option synthInstance.maxSize 2048
set_option synthInstance.maxHeartbeats 120000

open private crossingKernelLp_move_middle from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedFrozenCrossing

private abbrev H₀ := fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
private abbrev RestSum : Type := FixedTotalOccupationSum (1,0) unitOccupationTotal_future
private abbrev Op₀ : Type := Op H₀
private abbrev Col : Type := Lp RestSum 2 angularPhase
private abbrev Crossing : Type := Lp ℂ 2 (angularPhase.prod angularPhase)

private local instance timedCrossingColumnOperatorSeminormed : SeminormedAddCommGroup (Col →L[ℝ] Col) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

private local instance timedCrossingColumnKernelSeminormed : SeminormedAddCommGroup (Col →L[ℝ] Crossing) :=
  ContinuousLinearMap.toSeminormedAddCommGroup

private local instance timedCrossingColumnOperatorNormedSpace : NormedSpace ℝ (Col →L[ℝ] Col) :=
  ContinuousLinearMap.toNormedSpace

private local instance timedCrossingColumnKernelNormedSpace : NormedSpace ℝ (Col →L[ℝ] Crossing) :=
  ContinuousLinearMap.toNormedSpace

private def timedCrossingApplyLinear : Op₀ →ₗ[ℝ] (Col →L[ℝ] Col) where
  toFun U := (U.compLpL 2 angularPhase).restrictScalars ℝ
  map_add' U V := by
    refine ContinuousLinearMap.ext fun g => ?_
    exact DFunLike.congr_fun (ContinuousLinearMap.add_compLpL U V) g
  map_smul' r U := by
    refine ContinuousLinearMap.ext fun g => ?_
    exact DFunLike.congr_fun (ContinuousLinearMap.smul_compLpL r U) g

private def timedCrossingApply : Op₀ →L[ℝ] (Col →L[ℝ] Col) :=
  LinearMap.mkContinuous (E := Op₀) (F := Col →L[ℝ] Col)
    timedCrossingApplyLinear 1 fun U => by
    change ‖(U.compLpL 2 angularPhase).restrictScalars ℝ‖ ≤ 1 * ‖U‖
    rw [ContinuousLinearMap.norm_restrictScalars,one_mul]
    exact ContinuousLinearMap.norm_compLpL_le U

private theorem norm_timedCrossingApply_le : ‖timedCrossingApply‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro U
  change ‖(U.compLpL 2 angularPhase).restrictScalars ℝ‖ ≤ 1 * ‖U‖
  rw [ContinuousLinearMap.norm_restrictScalars,one_mul]
  exact ContinuousLinearMap.norm_compLpL_le U

variable {ω : AngularIndex × AngularIndex → ℂ}
  (hω : AEStronglyMeasurable ω (angularPhase.prod angularPhase)) {W : ℝ} (hW : 0 ≤ W)
  (hωB : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖ω z‖ ≤ W)

private def timedCrossingPairLinear : Col →ₗ[ℝ] Col →ₗ[ℝ] Crossing := by
  let I := ContinuousLinearMap.id ℂ RestSum
  let Φ (f g : Col) := crossingKernelLp I f g hω hW hωB
  have hv (f g : Col) :
      ⇑(Φ f g) =ᵐ[angularPhase.prod angularPhase] fun z => ω z * ⟪f z.1,g z.2⟫_ℂ := by
    simpa only [Φ,I,ContinuousLinearMap.id_apply] using (coe_crossingKernelLp I f g hω hW hωB)
  refine LinearMap.mk₂ ℝ Φ ?_ ?_ ?_ ?_
  · intro f f' g
    apply Lp.ext
    filter_upwards [hv (f+f') g,hv f g,hv f' g,Lp.coeFn_add (Φ f g) (Φ f' g),
      (Measure.quasiMeasurePreserving_fst (μ := angularPhase) (ν := angularPhase)).ae
        (Lp.coeFn_add f f')] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    change (f+f') z.1 = f z.1 + f' z.1 at h₅
    rw [h₅,inner_add_left,mul_add]
  · intro r f g
    apply Lp.ext
    filter_upwards [hv (r • f) g,hv f g,Lp.coeFn_smul r (Φ f g),
      (Measure.quasiMeasurePreserving_fst (μ := angularPhase) (ν := angularPhase)).ae
        (Lp.coeFn_smul r f)] with z h₁ h₂ h₃ h₄
    rw [h₁,h₃,Pi.smul_apply,h₂]
    change (r • f) z.1 = r • f z.1 at h₄
    rw [h₄]
    calc
      _ = ω z * (r • ⟪f z.1,g z.2⟫_ℂ) := congrArg (ω z * ·)
        (inner_smul_left_eq_smul (𝕜 := ℂ) (f z.1) (g z.2) r)
      _ = _ := Algebra.mul_smul_comm r (ω z) _
  · intro f g g'
    apply Lp.ext
    filter_upwards [hv f (g+g'),hv f g,hv f g',Lp.coeFn_add (Φ f g) (Φ f g'),
      (Measure.quasiMeasurePreserving_snd (μ := angularPhase) (ν := angularPhase)).ae
        (Lp.coeFn_add g g')] with z h₁ h₂ h₃ h₄ h₅
    rw [h₁,h₄,Pi.add_apply,h₂,h₃]
    change (g+g') z.2 = g z.2 + g' z.2 at h₅
    rw [h₅,inner_add_right,mul_add]
  · intro r f g
    apply Lp.ext
    filter_upwards [hv f (r • g),hv f g,Lp.coeFn_smul r (Φ f g),
      (Measure.quasiMeasurePreserving_snd (μ := angularPhase) (ν := angularPhase)).ae
        (Lp.coeFn_smul r g)] with z h₁ h₂ h₃ h₄
    rw [h₁,h₃,Pi.smul_apply,h₂]
    change (r • g) z.2 = r • g z.2 at h₄
    rw [h₄]
    calc
      _ = ω z * (r • ⟪f z.1,g z.2⟫_ℂ) := congrArg (ω z * ·)
        (inner_smul_right_eq_smul (𝕜 := ℂ) (f z.1) (g z.2) r)
      _ = _ := Algebra.mul_smul_comm r (ω z) _

private theorem norm_timedCrossingPairLinear_le (f g : Col) :
    ‖timedCrossingPairLinear hω hW hωB f g‖ ≤ W * ‖f‖ * ‖g‖ := by
  let I := ContinuousLinearMap.id ℂ RestSum
  change ‖crossingKernelLp I f g hω hW hωB‖ ≤ _
  have hI : ‖I‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hle := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hI hW) (norm_nonneg f)) (norm_nonneg g)
  exact (norm_crossingKernelLp_le I f g hω hW hωB).trans (by simpa only [mul_one] using hle)

private def timedCrossingPair : Col →L[ℝ] Col →L[ℝ] Crossing :=
  -(timedCrossingPairLinear hω hW hωB).mkContinuous₂ W (norm_timedCrossingPairLinear_le hω hW hωB)

private theorem norm_timedCrossingPair_le : ‖timedCrossingPair hω hW hωB‖ ≤ W := by
  refine ContinuousLinearMap.opNorm_le_bound _ hW fun f =>
    ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hW (norm_nonneg f)) fun g => ?_
  unfold timedCrossingPair
  simpa only [neg_apply, LinearMap.mkContinuous₂_apply, norm_neg] using
    norm_timedCrossingPairLinear_le hω hW hωB f g

private theorem timedCrossingPair_apply (U : Op₀) (f g : Col) :
    timedCrossingPair hω hW hωB f (timedCrossingApply U g) =
      -crossingKernelLp U f g hω hW hωB := by
  unfold timedCrossingPair
  simp only [neg_apply, LinearMap.mkContinuous₂_apply]
  change -crossingKernelLp (ContinuousLinearMap.id ℂ RestSum) f (U.compLp g) hω hW hωB = _
  rw [crossingKernelLp_move_middle U f g hω hW hωB]

/-- Smoothness of the signed integrand for norm-smooth input operators and columns. -/
theorem contDiffOn_neg_crossingKernelLp
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {n : ℕ} {U : E → Op₀} {f g : E → Col}
    (hU : ContDiffOn ℝ n U S) (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S) :
    ContDiffOn ℝ n (fun y => -crossingKernelLp (U y) (f y) (g y) hω hW hωB) S := by
  simp_rw [← timedCrossingPair_apply hω hW hωB]
  exact (timedCrossingPair hω hW hωB).contDiff.comp_contDiffOn hf |>.clm_apply
    (timedCrossingApply.contDiff.comp_contDiffOn hU |>.clm_apply hg)

private theorem norm_iteratedDeriv_bilinear_on
    {E F G : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]
    {S : Set ℝ} (hS : IsOpen S) {k : ℕ} (L : E →L[ℝ] F →L[ℝ] G)
    {f : ℝ → E} {g : ℝ → F} (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S)
    {x : ℝ} (hx : x ∈ S) {A B : ℝ} (hA : 0 ≤ A)
    (hF : ∀ j ≤ k, ‖iteratedDeriv j f x‖ ≤ A)
    (hG : ∀ j ≤ k, ‖iteratedDeriv j g x‖ ≤ B) :
    ‖iteratedDeriv k (fun y => L (f y) (g y)) x‖ ≤ (2 : ℝ)^k * (‖L‖ * A) * B := by
  have h := norm_iteratedFDerivWithin_clm_apply (L.contDiff.comp_contDiffOn hf) hg
    hS.uniqueDiffOn hx (by rfl : (k : WithTop ℕ∞) ≤ k)
  simp only [iteratedFDerivWithin_of_isOpen _ hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at h
  refine h.trans ?_
  have hL (j : ℕ) (hj : j ≤ k) : ‖iteratedDeriv j (L ∘ f) x‖ ≤ ‖L‖ * A := by
    have hh := L.norm_iteratedFDerivWithin_comp_left (hf x hx) hS.uniqueDiffOn hx
      (by exact_mod_cast hj)
    simp only [iteratedFDerivWithin_of_isOpen _ hS hx, norm_iteratedFDeriv_eq_norm_iteratedDeriv] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (hF j hj) (norm_nonneg _))
  calc
    _ ≤ ∑ j ∈ Finset.range (k+1), (k.choose j : ℝ) * (‖L‖ * A) * B := by
      apply Finset.sum_le_sum
      intro j hj
      gcongr
      · exact hL j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
      · exact hG (k-j) (Nat.sub_le _ _)
    _ = _ := by
      rw [← Finset.sum_mul,← Finset.sum_mul,← Nat.cast_sum,Nat.sum_range_choose,Nat.cast_pow]
      norm_num

/-- Each order costs one middle bound and one bound for each endpoint. -/
theorem norm_iteratedDeriv_neg_crossingKernelLp
    {S : Set ℝ} (hS : IsOpen S) {k : ℕ} {x : ℝ} (hx : x ∈ S)
    {U : ℝ → Op₀} {f g : ℝ → Col}
    (hU : ContDiffOn ℝ k U S) (hf : ContDiffOn ℝ k f S) (hg : ContDiffOn ℝ k g S)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hUb : ∀ j ≤ k, ‖iteratedDeriv j U x‖ ≤ A)
    (hfb : ∀ j ≤ k, ‖iteratedDeriv j f x‖ ≤ B)
    (hgb : ∀ j ≤ k, ‖iteratedDeriv j g x‖ ≤ C) :
    ‖iteratedDeriv k (fun y => -crossingKernelLp (U y) (f y) (g y) hω hW hωB) x‖ ≤
      (2 : ℝ)^(k+k) * W * A * B * C := by
  let P (y : ℝ) := timedCrossingApply (U y) (g y)
  have hP : ContDiffOn ℝ k P S := by
    change ContDiffOn ℝ k (fun y => (timedCrossingApply ∘ U) y (g y)) S
    exact (timedCrossingApply.contDiff.comp_contDiffOn hU).clm_apply hg
  have hPrice (j : ℕ) (hj : j ≤ k) : ‖iteratedDeriv j P x‖ ≤ (2 : ℝ)^k * A * C := by
    refine (norm_iteratedDeriv_bilinear_on hS timedCrossingApply
      (hU.of_le (by exact_mod_cast hj)) (hg.of_le (by exact_mod_cast hj)) hx hA
      (fun l hl => hUb l (hl.trans hj)) (fun l hl => hgb l (hl.trans hj))).trans ?_
    calc
      _ ≤ (2 : ℝ)^k * (1 * A) * C := by
        apply mul_le_mul_of_nonneg_right _ hC
        exact mul_le_mul (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hj)
          (mul_le_mul_of_nonneg_right norm_timedCrossingApply_le hA) (by positivity) (by positivity)
      _ = _ := by rw [one_mul]
  simp_rw [← timedCrossingPair_apply hω hW hωB]
  refine (norm_iteratedDeriv_bilinear_on hS (timedCrossingPair hω hW hωB) hf hP hx hB hfb hPrice).trans ?_
  calc
    _ ≤ (2 : ℝ)^k * (W * B) * ((2 : ℝ)^k * A * C) := by
      gcongr
      exact norm_timedCrossingPair_le hω hW hωB
    _ = _ := by rw [pow_add]; ring

end QG.Scalar.Scattering
