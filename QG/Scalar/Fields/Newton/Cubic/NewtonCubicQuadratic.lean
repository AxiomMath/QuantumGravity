import QG.Scalar.Fields.Newton.Cubic.NewtonCubicCore
import QG.Scalar.Fields.Newton.Cubic.NewtonCubicLocal

/-! Joint graph prices for the quadratic coefficient on the active Newton shells. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation QG.Spectral

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

variable {N : ℕ} {c : Constants} (C : WickVertexCubeFamily N) (w : SplittingWindows N c)

/-- The single term of the summable quadratic price at one active index. -/
def newtonCubicCost (i : ℕ) (L : ℝ) (f : Amp) : ℝ :=
  pulseShellCost w i (dilate L (L • f)) * (pulseShellWidth w + idealColourCutRadius w i/L)

theorem newtonCubicCost_nonneg (i : ℕ) {L : ℝ} (hL : 0 < L) (f : Amp) :
    0 ≤ newtonCubicCost w i L f :=
  mul_nonneg (pulseShellCost_nonnegative _ _ _)
    (add_nonneg (zero_le_one.trans (pulseShellWidth_one w))
      (div_nonneg (zero_le_one.trans (idealColourCut_radius_one w i)) hL.le))

theorem newton_cubic_radius {L : ℝ} (hL : 0 < L) {z : Bool} {i : ℕ}
    (hi : newtonProfileRegion w z L i) : L ≤ idealColourCutRadius w i :=
  (le_mul_of_one_le_right hL.le (one_le_pow₀
    ((by norm_num : (1:ℝ) ≤ 3).trans (w.stage i).1))).trans hi.2.1

/-- Exact pullback of the extracted quadratic, controlled at every order
and in the imaginary part of the paired power. All constants precede the
index, centre and dilation, with no dependence on the input cutoff. -/
theorem newton_cubic_quadratic_core (p : ℕ) (hp : 1 ≤ p) :
    ∃ (K : ℕ → ℝ) (A : ℝ), (∀ m, 0 ≤ K m) ∧ 0 ≤ A ∧
      ∀ {L : ℝ} (hL : 1 ≤ L) {i : ℕ} {z : Bool}, newtonProfileRegion w z L i →
        ∀ {f : Amp} (hf : Amplitude f), (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
          let S := completedSectors
          let J := S.jointEnergy c.hbar 1
          let cost := newtonCubicCost w i L f
          ∃ Q : Module.End ℂ (movingEnergyCore J),
            (∀ v, (Q v).val = (S.scaling L).symm (newtonCubicQuadratic C w i hL hf
              (newtonCubicScaled c hL (newtonJointToFree S c v)))) ∧
            (∀ m, movingCoreBound Q m (m+3) (K m * cost)) ∧
            ∀ (v : movingEnergyCore J) {t : ℝ} {y u : completedHilbert.E},
              J.P (Iic t) v.val = v.val → Graph (J.power p) v.val y →
              Graph (J.power ((p:ℝ)+p)) v.val u →
              |(⟪u,(Q v).val⟫_ℂ).im| ≤ A*cost*‖y‖^2 := by
  obtain ⟨K₀,hK₀,bands⟩ := newton_cubic_bands C w
  obtain ⟨A,hA,imag⟩ := newton_cubic_joint_price C w p hp
  obtain ⟨K,hK,lift⟩ := newton_cubic_comoving c 1 (pulseShellWidth w+2)
    (by linarith [pulseShellWidth_one w])
  refine ⟨fun m => K m*(3*K₀), A, fun m => by positivity [hK m], hA, ?_⟩
  intro L hL i z hi f hf hfW S J cost
  have hL₀ := zero_lt_one.trans_le hL
  have hr := newton_cubic_radius w hL₀ hi
  obtain ⟨hX,hW,_⟩ := newton_cubic_scale S c hL hf hfW
  let T := newtonCubicQuadratic C w i hL hf
  have hBand : PulseQuadraticBand S c T (idealColourCutRadius w i) (pulseShellWidth w)
      (K₀ * pulseShellCost w i (dilate L (L • f))) := by
    unfold T
    rw [newton_cubic_quadratic_eq C w i hL hf hW]
    exact (bands i).2.2.2 hX hW
  have hPrice : 0 ≤ 3*K₀*cost := mul_nonneg (by positivity) (newtonCubicCost_nonneg w i hL₀ f)
  have h := lift hL T hPrice hBand.symmetric (fun t ht v hv => by
    simpa only [pow_one, cost, newtonCubicCost, mul_assoc] using
      newton_cubic_quadratic_joint_cap C w i hL hf hr hBand ht v hv)
  obtain ⟨Q,hQ,hBound⟩ := h
  refine ⟨Q,hQ,fun m => ?_,?_⟩
  · rw [mul_assoc (K m)]
    exact hBound m
  · intro v t y u hv hy hu
    rw [hQ v]
    exact imag hL i hr hf hfW (newtonJointToFree S c v) hv hy hu

/-- The principal quadratic term has a uniform imaginary-form cost after the
whole profile-weighted sum. The same incident graph works for every shell. -/
theorem newton_cubic_quadratic_sum (p : ℕ) (hp : 1 ≤ p) :
    ∃ A ≥ (0:ℝ), ∀ {L : ℝ} (hL : 1 ≤ L) {f : Amp} (hf : Amplitude f),
      (∀ k, Amplitude (weightAmp (labelWeight k) f)) →
      ∀ z (I : Finset ℕ), (∀ i ∈ I, newtonProfileRegion w z L i) →
        ∀ a : ℕ → ℝ, (∀ i ∈ I, |a i| ≤ 1) →
        let S := completedSectors
        let J := S.jointEnergy c.hbar 1
        ∀ (v : movingEnergyCore J) {t : ℝ} {y u : completedHilbert.E},
          J.P (Iic t) v.val = v.val → Graph (J.power p) v.val y →
          Graph (J.power ((p:ℝ)+p)) v.val u →
          let x := newtonCubicScaled c hL (newtonJointToFree S c v)
          |(⟪u,∑ i ∈ I, a i • (S.scaling L).symm (newtonCubicQuadratic C w i hL hf x)⟫_ℂ).im| ≤
            A * normAmp (weightAmp (labelWeight 0) f) * ‖y‖^2 := by
  obtain ⟨B,hB,imag⟩ := newton_cubic_joint_price C w p hp
  obtain ⟨K,hK,localCost⟩ := newton_cubic_local_cost w
  refine ⟨B*K, mul_nonneg hB hK, ?_⟩
  intro L hL f hf hfW z I hi a ha S J v t y u hv hy hu x
  let q (i : ℕ) := (S.scaling L).symm (newtonCubicQuadratic C w i hL hf x)
  have hL₀ := zero_lt_one.trans_le hL
  rw [inner_sum,Complex.im_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i ∈ I, B * newtonCubicCost w i L f * ‖y‖^2 := by
      refine Finset.sum_le_sum fun i h => ?_
      change |(⟪u,a i • q i⟫_ℂ).im| ≤ _
      rw [← Complex.coe_smul, inner_smul_right, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) (ha i h)).trans ?_
      exact imag hL i (newton_cubic_radius w hL₀ (hi i h)) hf hfW
        (newtonJointToFree S c v) hv hy hu
    _ = B * pulseQuadraticCost w L (dilate L (L • f)) I * ‖y‖^2 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum]
      rfl
    _ ≤ _ := by
      rw [mul_assoc B K]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (localCost hL hf (hfW 0) z I hi) hB) (sq_nonneg _)

end QG.Scalar.Fields
