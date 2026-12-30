import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
import QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter

/-! Centered square moments of the installed Newton pulse on compact label sets. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Integration
open private compact_weighted_bound newtonOpening_compact_center
  from QG.Scalar.Fields.Newton.Cubic.NewtonOpeningPower
open private response_center_square_label_bound response_weight_le_of_weight
  from QG.Scalar.Fields.Probes.Moments.ResponseSquareLargeCenter
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption

set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- The centered square moments of the exact opening include both the affine
center and the quadratic Wick action on every incident joint graph. -/
theorem newtonOpening_compact_square_moment {c : Constants} {x : Realized c}
    (w : Field x) (A : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = A.boundary S B) (D : Set Label) (hD : IsCompact D) (N : ℕ) :
    ∀ δ > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) z, z ∈ D →
      ∀ v y, Graph ((S.jointEnergy c.hbar 1).power (2*N : ℕ)) v y →
        let F := responseLargeKickCenterLabel A hL (amplitude c.hbar z)
        ∃ d, Graph (responseSquareMoment S (responseCoherentSquareCenter F) N)
          (x.J.symm (w.W (L • dilate L (amplitude c.hbar z)) (x.J (S.scaling L v)))) d ∧
          ‖d‖ ≤ L^(δ-(N:ℝ)) * ‖y‖ := by
  let m := 2*N
  obtain ⟨P, hP, hPbound⟩ := compact_weighted_bound c D hD (2*(m+2))
  obtain ⟨Q, hQ, hQuadratic⟩ := RegisteredQuiet.quadratic_power A S B hP m
  obtain ⟨H, hH, hCenter⟩ := newtonOpening_compact_center A D hD (m+2)
  obtain ⟨_, _, hCenter₃⟩ := newtonOpening_compact_center A D hD 3
  obtain ⟨K, hK, hMoment⟩ := response_dilated_centered_square_moment (c := c) S N
  let G := (c.hbar^2)⁻¹ + K*H
  have hG : 0 < G := by dsimp [G]; positivity [c.quantum]
  let C := Q*G^N
  have hC : 0 < C := by dsimp [C]; positivity
  let n := 3*m*(2*(m+2))
  intro δ hδ
  have hLog : ∀ᶠ L : ℝ in atTop, RegisteredQuiet.scaleCost L^n ≤ C⁻¹ * L^δ := by
    simpa only [mul_one] using scaleCost_pow_eventually_le one_pos hδ (inv_pos.mpr hC) n
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with L hL₁ hLog
  intro hL z hz v y hy F
  let f := amplitude c.hbar z
  let r := (responseLargeKickQuadratic A hL f).action S B (-1/c.hbar) v
  have hf := amplitude_valid c.quantum z
  have hw (j : ℕ) := weighted_amplitude_valid j c.quantum z
  have hE := (S.energyScale c.quantum).nonnegative
  obtain ⟨hFA, ζ, hζ, hFactor⟩ := response_large_first_kick_displaced_center w A S B hx hL hf
  obtain ⟨hFW, hFN⟩ := hCenter hL z hz
  have hF₃ := (hCenter₃ hL z hz).1
  obtain ⟨hLinear, hLinearN⟩ := response_center_square_label_bound hFA m hFW
  have hSquare : Amplitude (weightAmp (fun k => ‖k‖^(2 : ℕ)) F) := by
    refine (response_weight_le_of_weight hFA (measurable_norm.pow_const 2) hFW (fun k => ?_)).1
    have hK₀ : 0 ≤ ‖k‖ := norm_nonneg _
    have hM : 2 ≤ m+2 := Nat.le_add_left _ _
    have hP : ‖k‖^2 ≤ (1+‖k‖)^2 :=
      pow_le_pow_left₀ hK₀ (le_add_of_nonneg_left zero_le_one) 2
    rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by dsimp [labelWeight]; positivity)]
    change ‖k‖^2 ≤ (1+‖k‖)^(m+2) * (1+‖k‖^(-3/4 : ℝ))
    exact (hP.trans (pow_le_pow_right₀ (le_add_of_nonneg_right hK₀) hM)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (by positivity)))
  let U := Q * RegisteredQuiet.scaleCost L^n * ‖y‖
  have hScale : 0 ≤ RegisteredQuiet.scaleCost L :=
    zero_le_one.trans (RegisteredQuiet.scaleCost_one hL)
  have hU : 0 ≤ U := by dsimp [U]; positivity
  obtain ⟨s, hs, hsN⟩ := hQuadratic hL hf hw (hPbound z hz) hy
  change Graph ((S.jointEnergy c.hbar 1).power m) r s at hs
  obtain ⟨b, hb, hbN⟩ := (JointOrders.marginals c.quantum (Nat.cast_nonneg m) hs).2
  have hRes : ∀ p ∈ Set.Icc (0 : ℝ) (2 * (N : ℝ)),
      (S.fock c.hbar).energy.graphBound p r (U * (1 : ℝ)^p) := by
    intro p hp
    have hpm : p ≤ (m : ℝ) := by simpa only [m, Nat.cast_mul, Nat.cast_ofNat] using hp.2
    obtain ⟨a, ha, haN⟩ := powerMono hE hpm hb
    exact ⟨a, ha, by
      rw [Real.one_rpow, mul_one]
      exact haN.trans (hbN.trans hsN)⟩
  obtain ⟨d, hd, hdN⟩ := hMoment hL le_rfl hFA hSquare hF₃ hLinear hU hRes
  change Graph _ (S.scaling L (S.displacement (L • F) r)) d at hd
  refine ⟨ζ • d, ?_, ?_⟩
  · rw [show L • dilate L f = dilate L (L • f) from (dilate_smul_amp L L f).symm, hFactor v]
    exact graphMem.mpr ((responseSquareMoment S _ N).graph.smul_mem ζ (graphMem.mp hd))
  · rw [norm_smul, hζ, one_mul]
    simp only [Real.one_rpow, one_pow, mul_one] at hdN
    have hW : normAmp (weightAmp (labelWeight m) (responseSquareLinearLabel F)) ≤ H :=
      hLinearN.trans hFN
    have hInv : (L^2)⁻¹ ≤ L⁻¹ := inv_anti₀ hL (le_self_pow₀ hL₁ (by decide))
    have hBase :
        (L^2)⁻¹ * (c.hbar^2)⁻¹ +
          L⁻¹ * K * normAmp (weightAmp (labelWeight m) (responseSquareLinearLabel F)) ≤ L⁻¹ * G := by
      dsimp [G]
      rw [mul_add, ← mul_assoc]
      exact add_le_add (mul_le_mul_of_nonneg_right hInv (by positivity))
        (mul_le_mul_of_nonneg_left hW (by positivity))
    have hWidth : 0 ≤ normAmp (weightAmp (labelWeight m) (responseSquareLinearLabel F)) :=
      Real.sqrt_nonneg _
    calc
      _ ≤ U * (L⁻¹ * G)^N := hdN.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hBase _) hU)
      _ = C * RegisteredQuiet.scaleCost L^n * (L^(-(N:ℝ)) * ‖y‖) := by
        rw [mul_pow, Real.rpow_neg hL.le, Real.rpow_natCast, inv_pow]
        dsimp only [U, C]
        ring
      _ ≤ C * (C⁻¹ * L^δ) * (L^(-(N:ℝ)) * ‖y‖) := by gcongr
      _ = L^(δ-(N:ℝ)) * ‖y‖ := by
        rw [← mul_assoc C C⁻¹, mul_inv_cancel₀ hC.ne', one_mul, ← mul_assoc,
          ← Real.rpow_add hL, sub_eq_add_neg]

end QG.Scalar.Fields
