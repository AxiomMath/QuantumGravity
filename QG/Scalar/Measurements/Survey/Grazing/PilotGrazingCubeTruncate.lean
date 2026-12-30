import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingCubeSeries
import Mathlib.Analysis.Calculus.SmoothSeries

/-! Uniform fourth-order control of the omitted modes of a compact endpoint aperture. -/

noncomputable section

open Set QG.ScalarModel
open scoped ContDiff InnerProductSpace SchwartzMap

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Laboratory.NativePilotAdmission
open private pilotGrazingCubeSupport_norm from
  QG.Scalar.Measurements.Survey.Launches.PilotGrazingReciprocalCube

set_option autoImplicit false
set_option maxHeartbeats 2500000

private def unitPhase (t : ℝ) : ℂ := Complex.exp (Complex.I * (t : ℂ))

private theorem unitPhase_smooth : ContDiff ℝ ∞ unitPhase :=
  (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp

private theorem unitPhase_deriv (m : ℕ) :
    iteratedDeriv m unitPhase = fun t => Complex.I ^ m * unitPhase t := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ, ih]
    funext t
    have hArg : HasDerivAt (fun x : ℝ => Complex.I * (x : ℂ)) Complex.I t := by
      simpa using
        (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_id' t)).const_mul Complex.I
    have hPhase : HasDerivAt unitPhase (unitPhase t * Complex.I) t := hArg.cexp
    rw [(hPhase.const_mul (Complex.I ^ m)).deriv, pow_succ]
    ring

private theorem cubeCarrier_smooth (k : Space3) :
    ContDiff ℝ ∞ (grazingCarrierPhase k) :=
  unitPhase_smooth.comp (innerSL ℝ k).contDiff

private theorem cubeCarrier_jet (k x : Space3) (m : ℕ) :
    ‖iteratedFDeriv ℝ m (grazingCarrierPhase k) x‖ ≤ ‖k‖ ^ m := by
  let L := innerSL ℝ k
  change ‖iteratedFDeriv ℝ m (unitPhase ∘ L) x‖ ≤ _
  rw [L.iteratedFDeriv_comp_right unitPhase_smooth x (by simp)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, unitPhase_deriv, norm_mul, norm_pow,
    Complex.norm_I, one_pow, one_mul]
  simp only [unitPhase, Complex.norm_exp_I_mul_ofReal, one_mul, Finset.prod_const,
    Finset.card_fin, L, innerSL_apply_norm]

private theorem cubeCarrier_translate (D : ℝ) (z y : Space3) (n : Fin 3 → ℤ) :
    grazingCarrierPhase (-(grazingReciprocalSite (2 * Real.pi / D) n)) z *
      grazingCarrierPhase (grazingReciprocalSite (2 * Real.pi / D) n) y =
        grazingCarrierPhase (grazingReciprocalSite (2 * Real.pi) n) (D⁻¹ • (y - z)) := by
  have hSite : grazingReciprocalSite (2 * Real.pi / D) n =
      D⁻¹ • grazingReciprocalSite (2 * Real.pi) n := by
    ext i
    change (2 * Real.pi / D) * (n i : ℝ) = D⁻¹ * (2 * Real.pi * (n i : ℝ))
    rw [div_eq_mul_inv]
    ring
  rw [hSite, grazingCarrierPhase, grazingCarrierPhase, ← Complex.exp_add, grazingCarrierPhase,
    inner_neg_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right,
    inner_sub_right]
  push_cast
  congr 1
  ring

private def cubeCutoff : 𝓢(Space3, ℂ) := SchwartzMap.postcompCLM Complex.ofRealCLM pilotGrazingCubeTest

private theorem cubeCutoff_apply (x : Space3) : cubeCutoff x = (pilotGrazingCubeTest x : ℂ) := rfl

private theorem cubeTruncate_term_bound :
    ∃ A ≥ (1 : ℝ), ∀ (c : ℂ) (k x : Space3) (m : ℕ), m ≤ 4 →
      ‖iteratedFDeriv ℝ m (fun y => cubeCutoff y * (c * grazingCarrierPhase k y)) x‖ ≤
        A * ((1 + ‖k‖)^4 * ‖c‖) := by
  let p (j : ℕ) := SchwartzMap.seminorm ℝ 0 j cubeCutoff
  let M := 1 + ∑ j ∈ Finset.range 5, p j
  have hp (j : ℕ) : 0 ≤ p j := apply_nonneg (SchwartzMap.seminorm ℝ 0 j) cubeCutoff
  have hM : 1 ≤ M := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hp j)
  refine ⟨16 * M, by linarith, fun c k x m hm => ?_⟩
  have hCut (j : ℕ) (hj : j ≤ 4) : ‖iteratedFDeriv ℝ j cubeCutoff x‖ ≤ M := by
    refine (SchwartzMap.norm_iteratedFDeriv_le_seminorm ℝ cubeCutoff j x).trans ?_
    exact (Finset.single_le_sum (f := p) (fun i _ => hp i) (Finset.mem_range.mpr (by omega))).trans
      (le_add_of_nonneg_left (by norm_num))
  have hCarrier (j : ℕ) (hj : j ≤ 4) :
      ‖iteratedFDeriv ℝ j (fun y => c * grazingCarrierPhase k y) x‖ ≤ (1 + ‖k‖)^4 * ‖c‖ := by
    change ‖iteratedFDeriv ℝ j (fun y => c • grazingCarrierPhase k y) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' ((cubeCarrier_smooth k).of_le (by simp)).contDiffAt, norm_smul,
      mul_comm ((1 + ‖k‖)^4)]
    refine mul_le_mul_of_nonneg_left ((cubeCarrier_jet k x j).trans ?_) (norm_nonneg _)
    exact (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left zero_le_one) _).trans
      (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) hj)
  refine (norm_iteratedFDeriv_mul_le (cubeCutoff.smooth ⊤)
    (contDiff_const.mul (cubeCarrier_smooth k)) x (by simp)).trans ?_
  calc
    _ ≤ ∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * (M * ((1 + ‖k‖)^4 * ‖c‖)) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj' : j ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      rw [← mul_assoc]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hCut j (hj'.trans hm)) (by positivity))
        (hCarrier (m - j) ((Nat.sub_le ..).trans hm)) (norm_nonneg _) (by positivity)
    _ = (2 : ℝ)^m * (M * ((1 + ‖k‖)^4 * ‖c‖)) := by
      rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    _ ≤ 16 * (M * ((1 + ‖k‖)^4 * ‖c‖)) :=
      mul_le_mul_of_nonneg_right
        ((pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hm).trans_eq (by norm_num))
        (mul_nonneg (zero_le_one.trans hM) (by positivity))
    _ = _ := by ring

/-- Truncate the reciprocal series while preserving the physical plane phases
and controlling every Cartesian derivative through order four. -/
theorem pilotGrazingCubeTruncate :
    ∃ A ≥ (1:ℝ), ∀ {f : Space3 → ℂ}, ContDiff ℝ ∞ f →
    (∀ x ∈ tsupport f, ∀ i : Fin 3, |x i| ≤ 1/3) →
    ∀ (S : Finset (Fin 3 → ℤ)) {D : ℝ}, 0 < D → D ≤ 1 → ∀ z : Space3,
    let ξ := fun n => grazingReciprocalSite (2*Real.pi/D) n
    let a := fun n => pilotGrazingCubeCoefficient f n * grazingCarrierPhase (-(ξ n)) z
    let h := fun y : Space3 => f (D⁻¹ • (y-z))
    let g := fun y : Space3 => ((pilotGrazingCubeTest (D⁻¹ • (y-z)) : ℝ) : ℂ) *
      ∑ n ∈ S, a n * grazingCarrierPhase (ξ n) y
    let w := fun n => (1+‖grazingReciprocalSite (2*Real.pi) n‖)^4 * ‖pilotGrazingCubeCoefficient f n‖
    Summable w → ContDiff ℝ ∞ h ∧ ContDiff ℝ ∞ g ∧ (∀ y, 2*D < ‖y-z‖ → h y = g y) ∧
      ∀ m, m ≤ 4 → ∀ y, ‖iteratedFDeriv ℝ m (h-g) y‖ ≤
        A * (D⁻¹)^4 * ∑' n : {n // n ∉ S}, w n.val := by
  obtain ⟨A, hA, hTermBound⟩ := cubeTruncate_term_bound
  refine ⟨A, hA, ?_⟩
  intro f hf hs S D hD hD₁ z ξ a h g w hw
  let t (y : Space3) := D⁻¹ • (y-z)
  let k (n : Fin 3 → ℤ) := grazingReciprocalSite (2*Real.pi) n
  let c := pilotGrazingCubeCoefficient f
  let term (n : Fin 3 → ℤ) (x : Space3) := cubeCutoff x * (c n * grazingCarrierPhase (k n) x)
  let truncated (x : Space3) := ∑ n ∈ S, term n x
  let tail (x : Space3) := ∑' n : {n // n ∉ S}, term n.val x
  have hT : ContDiff ℝ ∞ t := (contDiff_id.sub contDiff_const).const_smul _
  have hHs : ContDiff ℝ ∞ h := hf.comp hT
  have hTerm (n : Fin 3 → ℤ) : ContDiff ℝ ∞ (term n) :=
    (cubeCutoff.smooth ⊤).mul (contDiff_const.mul (cubeCarrier_smooth (k n)))
  have hPartial : ContDiff ℝ ∞ truncated := by
    unfold truncated
    fun_prop (disch := exact hTerm _)
  have hG : g = truncated ∘ t := by
    funext y
    change cubeCutoff (t y) * (∑ n ∈ S, (c n * grazingCarrierPhase (-(ξ n)) z) *
      grazingCarrierPhase (ξ n) y) = ∑ n ∈ S, term n (t y)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [term, ξ, k, t]
    rw [mul_assoc (c n), cubeCarrier_translate]
  have hTail : f - truncated = tail := by
    funext x
    have hSum : HasSum (fun n => term n x) (f x) := (pilotGrazingCubeSeries hf hs).2 x
    have hSplit := hSum.summable.sum_add_tsum_subtype_compl S
    change f x - truncated x = tail x
    rw [hSum.tsum_eq] at hSplit
    exact eq_sub_iff_add_eq'.mpr hSplit |>.symm
  refine ⟨hHs, hG ▸ hPartial.comp hT, ?_, ?_⟩
  · intro y hy
    have hOutside : 2 < ‖t y‖ := by
      rw [show ‖t y‖ = ‖y-z‖ / D by
        rw [show t y = D⁻¹ • (y-z) from rfl, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hD.le),
          div_eq_mul_inv, mul_comm]]
      exact (lt_div_iff₀ hD).mpr hy
    have hNotCube : t y ∉ pilotGrazingCubeSupport :=
      fun hm => not_le_of_gt hOutside (pilotGrazingCubeSupport_norm hm)
    have hNotSupport : t y ∉ tsupport f := by
      intro hm
      exact hNotCube (fun i => (hs (t y) hm i).trans (by norm_num))
    change f (t y) = g y
    rw [image_eq_zero_of_notMem_tsupport hNotSupport, hG]
    simp [truncated, term, cubeCutoff_apply, pilotGrazingCubeTest_zero _ hNotCube]
  · intro m hm y
    have hErr : h - g = fun v => tail (D⁻¹ • (v-z)) := by
      rw [hG, ← hTail]
      rfl
    have hTailSmooth : ContDiff ℝ m tail := by
      rw [← hTail]
      exact (hf.sub hPartial).of_le (by simp)
    have hTailDerivative :
        ‖iteratedFDeriv ℝ m tail (t y)‖ ≤ A * ∑' n : {n // n ∉ S}, w n.val := by
      have hWeight : Summable (fun n : {n // n ∉ S} => A * w n.val) :=
        (hw.subtype _).mul_left A
      have hDeriv (j : ℕ) (n : {n // n ∉ S}) (x : Space3) (hj : (j : ℕ∞) ≤ 4) :
          ‖iteratedFDeriv ℝ j (term n.val) x‖ ≤ A * w n.val :=
        hTermBound _ _ _ _ (by exact_mod_cast hj)
      change ‖iteratedFDeriv ℝ m (fun x => ∑' n : {n // n ∉ S}, term n.val x) (t y)‖ ≤ _
      rw [iteratedFDeriv_tsum_apply (N := 4)
          (fun n : {n // n ∉ S} => (hTerm n.val).of_le (by simp))
          (fun _ _ => hWeight) hDeriv (by exact_mod_cast hm), ← tsum_mul_left]
      exact tsum_of_norm_bounded hWeight.hasSum (fun n => hDeriv m n (t y) (by exact_mod_cast hm))
    have hScale :
        iteratedFDeriv ℝ m (fun v : Space3 => tail (D⁻¹ • (v-z))) y =
          D⁻¹ ^ m • iteratedFDeriv ℝ m tail (t y) := by
      let u := fun v : Space3 => tail (D⁻¹ • v)
      change iteratedFDeriv ℝ m (fun v => u (v-z)) y = _
      rw [iteratedFDeriv_comp_sub]
      exact congrFun (iteratedFDeriv_comp_const_smul D⁻¹ hTailSmooth) (y-z)
    rw [hErr, hScale, norm_smul, Real.norm_of_nonneg (pow_nonneg (inv_nonneg.mpr hD.le) _)]
    have hInv : 1 ≤ D⁻¹ := by
      rw [← one_div, le_div_iff₀ hD, one_mul]
      exact hD₁
    calc
      _ ≤ (D⁻¹)^m * (A * ∑' n : {n // n ∉ S}, w n.val) :=
        mul_le_mul_of_nonneg_left hTailDerivative (by positivity)
      _ ≤ (D⁻¹)^4 * (A * ∑' n : {n // n ∉ S}, w n.val) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hInv hm)
          (hTailDerivative.trans' (norm_nonneg _))
      _ = _ := by ring

end QG.Scalar.Measurements.Stations
