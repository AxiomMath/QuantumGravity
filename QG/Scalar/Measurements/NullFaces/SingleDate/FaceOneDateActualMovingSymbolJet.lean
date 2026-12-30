import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateRadial
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateHomogeneous

/-! Uniform Cartesian jets for the actual moving scalar and tensor Cauchy symbols. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped ContDiff Topology BigOperators

namespace QG.Scalar.Laboratory

open QG.Scalar.Binding.PressureFillingSemiclassical (radialGate radialGate_support)
open QG.Scalar.Binding.PressureFillingDifferentialTT (weightedGate)
open QG.Scalar.Binding.PressureFillingWeylTraceRemainder (fillingTT_gate)
open private collarDerivativeGate collarDerivativeGate_smooth_compact
  from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingCollarPotentialTail
open private collarHomogeneous collarHomogeneous_smooth from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateHomogeneous
open private scaled_mul_derivative from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMovingGateRadial

private theorem radial_smooth (L u : ℝ) :
    ContDiff ℝ ∞ (fun p : Space3 => radialGate (L/2) (2*u) (L^2/2) ‖p‖) := by
  have hq : ContDiff ℝ ∞ (fun p : Space3 => ‖p‖ ^ 2) := contDiff_norm_sq ℝ
  exact (Real.smoothTransition.contDiff.comp ((hq.sub contDiff_const).div_const _)).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub hq).div_const _))

private theorem radial_complex_jet_le (L u : ℝ) (n : ℕ) (k : Space3) :
    ‖iteratedFDeriv ℝ n (fun p : Space3 => (radialGate (L/2) (2*u) (L^2/2) ‖p‖ : ℂ)) k‖ ≤
      ‖iteratedFDeriv ℝ n (fun p : Space3 => radialGate (L/2) (2*u) (L^2/2) ‖p‖) k‖ := by
  change ‖iteratedFDeriv ℝ n (Complex.ofRealCLM ∘ _) k‖ ≤ _
  exact (Complex.ofRealCLM.norm_iteratedFDeriv_comp_left (radial_smooth L u).contDiffAt
    (by simp : (n : ℕ∞ω) ≤ ∞)).trans_eq (by rw [Complex.ofRealCLM_norm, one_mul])

private theorem radialPower_supported {a b r e : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1)
    (har : a ≤ r) (hrb : r ≤ b) (he : (-9/2 : ℝ) ≤ e) (n : ℕ) :
    r ^ (e - n) ≤ (max 1 b) ^ (max e 0) * a ^ (-9/2 : ℝ) * ((a ^ 2)⁻¹)^n := by
  have ha₂ : a ^ 2 ≤ a := by nlinarith [mul_nonneg ha.le (sub_nonneg.mpr ha₁)]
  have haInv : a⁻¹ ≤ (a ^ 2)⁻¹ := (inv_le_inv₀ ha (pow_pos ha 2)).2 ha₂
  have hb₀ : 1 ≤ (max 1 b) ^ (max e 0) :=
    Real.one_le_rpow (le_max_left _ _) (le_max_right _ _)
  have haPow : 1 ≤ a ^ (-9/2 : ℝ) := by
    rw [← Real.rpow_zero a]
    exact Real.rpow_le_rpow_of_exponent_ge ha ha₁ (by norm_num)
  by_cases hr : r ≤ 1
  · have hExp : r ^ (e - n) ≤ r ^ (-9/2 - n : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge (ha.trans_le har) hr (by linarith)
    have hLower : r ^ (-9/2 - n : ℝ) ≤ a ^ (-9/2 - n : ℝ) :=
      Real.rpow_le_rpow_of_nonpos ha har (by
        linarith [show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hFactor : a ^ (-9/2 - n : ℝ) = a ^ (-9/2 : ℝ) * (a⁻¹)^n := by
      rw [sub_eq_add_neg, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_natCast, inv_pow]
    rw [hFactor] at hLower
    refine (hExp.trans hLower).trans ?_
    gcongr
    exact le_mul_of_one_le_left (by positivity) hb₀
  · have hr₁ : 1 ≤ r := le_of_not_ge hr
    have hExp : r ^ (e - n) ≤ r ^ (max e 0) :=
      Real.rpow_le_rpow_of_exponent_le hr₁ (by
        linarith [le_max_left e 0, show (0 : ℝ) ≤ (n : ℝ) by positivity])
    have hUpper : r ^ (max e 0) ≤ (max 1 b) ^ (max e 0) :=
      Real.rpow_le_rpow (ha.trans_le har).le (hrb.trans (le_max_right _ _)) (le_max_right _ _)
    refine (hExp.trans hUpper).trans ?_
    have hpowInv : 1 ≤ ((a ^ 2)⁻¹)^n := by
      apply one_le_pow₀
      exact (one_le_inv₀ (pow_pos ha 2)).2 (pow_le_one₀ ha.le ha₁)
    rw [mul_assoc]
    exact le_mul_of_one_le_right (zero_le_one.trans hb₀)
      (one_le_mul_of_one_le_of_one_le haPow hpowInv)

private theorem movingGate_factor (L u w : ℝ) (is : List Axis) (i j : Component) :
    collarDerivativeGate (L/2) (2*u) (L^2/2) w is i j =
      fun k => (radialGate (L/2) (2*u) (L^2/2) ‖k‖ : ℂ) * collarHomogeneous w is i j k := by
  funext k
  simp only [collarDerivativeGate, weightedGate, fillingTT_gate,
    Matrix.smul_apply, smul_eq_mul, collarHomogeneous]
  ring

private theorem movingGate_off_annulus_zero {L u : ℝ} (hL : 0 < L) (hu : 0 ≤ u)
    (w : ℝ) (is : List Axis) (i j : Component) (n : ℕ) {k : Space3}
    (hk : ¬ (L/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2*u)) :
    iteratedFDeriv ℝ n (collarDerivativeGate (L/2) (2*u) (L^2/2) w is i j) k = 0 := by
  let S := {p : Space3 | L/2 ≤ ‖p‖ ∧ ‖p‖ ≤ 2*u}
  have hS : IsClosed S :=
    (isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const)
  have hN : Sᶜ ∈ 𝓝 k := hS.isOpen_compl.mem_nhds hk
  have he : collarDerivativeGate (L/2) (2*u) (L^2/2) w is i j =ᶠ[𝓝 k] (fun _ => 0) := by
    filter_upwards [hN] with p hp
    have hz : radialGate (L/2) (2*u) (L^2/2) ‖p‖ = 0 := by
      by_contra! hp₀
      have h := radialGate_support (by positivity : 0 ≤ 2*u) (by positivity : 0 < L^2/2)
        (norm_nonneg _) hp₀
      exact hp ⟨h.1.le, h.2.le⟩
    rw [movingGate_factor]
    simp [hz]
  rw [(he.iteratedFDeriv ℝ n).eq_of_nhds]
  cases n with
  | zero => ext v; simp
  | succ n => simp

/-- The exact installed symbol has uniformly priced Cartesian jets. The
constant is chosen before the lower edge. The scale \((L/2)^{-2}\) prices
both transition ramps. -/
theorem oneDate_actualMovingSymbol_jet (u w : ℝ) (hu : 0 ≤ u) (hw : (-9/2 : ℝ) ≤ w)
    (is : List Axis) (i j : Component) (m : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 0 < L → L ≤ 1 → ∀ n ≤ m, ∀ k : Space3,
      ‖iteratedFDeriv ℝ n (collarDerivativeGate (L/2) (2*u) (L^2/2) w is i j) k‖ ≤
        C * (L/2) ^ (-9/2 : ℝ) * (((L/2)^2)⁻¹)^n := by
  choose B hB hHom using fun n : ℕ => oneDate_collarHomogeneous_jet w is i j n
  let B₀ := ∑ n ∈ Finset.range (m+1), B n
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun n _ => hB n
  obtain ⟨A, hA, hRad⟩ := oneDate_movingRadialGate_jet u m
  let e := w + (is.length : ℝ)
  let W := (max 1 (2*u)) ^ (max e 0)
  have hW : 0 ≤ W := Real.rpow_nonneg ((zero_le_one : (0:ℝ) ≤ 1).trans (le_max_left _ _)) _
  refine ⟨2^m * A * (B₀*W), by positivity, ?_⟩
  intro L hL hL₁ n hn k
  let a := L/2
  let s := (a^2)⁻¹
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a ≤ 1 := by dsimp [a]; linarith
  have hs : 0 ≤ s := by dsimp [s]; positivity
  by_cases hk : L/2 ≤ ‖k‖ ∧ ‖k‖ ≤ 2*u
  · let O : Set Space3 := {0}ᶜ
    have hO : IsOpen O := isOpen_compl_singleton
    have hk₀ : k ≠ 0 := norm_ne_zero_iff.mp (ha.trans_le hk.1).ne'
    have hkO : k ∈ O := hk₀
    have hC : ContDiff ℝ ∞ (fun p : Space3 =>
        (radialGate (L/2) (2*u) (L^2/2) ‖p‖ : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (radial_smooth L u)
    have hD : ContDiffOn ℝ ∞ (collarHomogeneous w is i j) O :=
      fun p hp => (collarHomogeneous_smooth w is i j (show p ≠ 0 from hp)).contDiffWithinAt
    have hInv : ((L^2/2)⁻¹) ≤ s := by
      change (L^2/2)⁻¹ ≤ (a^2)⁻¹
      apply (inv_le_inv₀ (by positivity : 0 < L^2/2) (pow_pos ha 2)).2
      dsimp [a]
      nlinarith [sq_nonneg L]
    have h1 (q : ℕ) (hq : q ≤ n) :
        ‖iteratedFDeriv ℝ q (fun p : Space3 =>
          (radialGate (L/2) (2*u) (L^2/2) ‖p‖ : ℂ)) k‖ ≤ A * s^q :=
      (radial_complex_jet_le L u q k).trans ((hRad hL hL₁ q (hq.trans hn) k hk.2).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hInv q) hA))
    have h2 (q : ℕ) (hq : q ≤ n) :
        ‖iteratedFDeriv ℝ q (collarHomogeneous w is i j) k‖ ≤
          (B₀ * W * a ^ (-9/2 : ℝ)) * s^q := by
      have hBq : B q ≤ B₀ := Finset.single_le_sum (f := B) (fun p _ => hB p)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (hq.trans hn)))
      have hPow := radialPower_supported ha ha₁ hk.1 hk.2
        (show (-9/2 : ℝ) ≤ e by dsimp [e]; linarith [show (0 : ℝ) ≤ (is.length : ℝ) by positivity]) q
      refine (hHom q k hk₀).trans ?_
      calc
        B q * ‖k‖ ^ (e - q) ≤ B₀ * (W * a ^ (-9/2 : ℝ) * s^q) :=
          mul_le_mul hBq hPow (by positivity) hB₀
        _ = _ := by ring
    rw [movingGate_factor]
    refine (scaled_mul_derivative k hO hkO (hC.contDiffOn.of_le (by simp))
      (hD.of_le (by simp)) hA (by positivity) hs h1 h2).trans ?_
    have hn₂ : (2 : ℝ)^n ≤ 2^m := pow_le_pow_right₀ (by norm_num) hn
    have hh := mul_le_mul_of_nonneg_right hn₂
      (show 0 ≤ A * (B₀ * W * a ^ (-9/2 : ℝ)) * s^n by positivity)
    convert hh using 1 <;> dsimp [a, s] <;> ring
  · rw [movingGate_off_annulus_zero hL hu w is i j n hk, norm_zero]
    positivity

end QG.Scalar.Laboratory
