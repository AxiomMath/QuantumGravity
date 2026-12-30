import QG.Scalar.Dynamics.Radiation.JointGraphs.SharpBroadMotionRapid
import QG.Scalar.Dynamics.Radiation.Profiles.LargeBroadTransport

/-! Propagation of both column prices through a broad motion. -/

noncomputable section

open Filter

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Einstein QG.Spectral
open Scattering.RadialRegistration (base)
open private inverse_scale_column from QG.Scalar.Dynamics.Einstein.MarkedWords.ForwardExpansion

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option synthInstance.maxSize 4096

/-- An exit column price transfers to the incident column using the
leading transport on the growing ball and the corrected joint expansion. -/
theorem BroadColumnPrice.after {c : Constants} {L : ℕ → ℝ} {a g : ℕ → Amp}
    {U V W : ℕ → Unitary completedHilbert completedHilbert}
    (hL : Tendsto L atTop atTop) (h : BroadMotion (base c) completedSectors L a g U)
    (hPrice : BroadColumnPrice c L g (fun n u => ‖V n u - W n u‖)) :
    BroadColumnPrice c L a (fun n u => ‖V n (U n u) - W n (U n u)‖) := by
  let A (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (a n)
  let B (n : ℕ) : Unitary completedHilbert completedHilbert :=
    pulseLabFrame (base c) completedSectors (L n) (g n)
  let T (n : ℕ) := ((A n).trans (U n)).trans (B n).symm
  have hFrame (n : ℕ) (x y : completedHilbert.E) :
      ‖U n (A n x) - B n y‖ = ‖T n x - y‖ := by
    calc
      _ = ‖(B n).symm (U n (A n x)) - (B n).symm (B n y)‖ := by
        rw [← map_sub, LinearIsometryEquiv.norm_map]
      _ = _ := by rw [LinearIsometryEquiv.symm_apply_apply]; rfl
  have hTriangle (n : ℕ) (x y : completedHilbert.E) :
      ‖V n x - W n x‖ ≤ ‖V n y - W n y‖ + 2*‖x-y‖ := by
    calc
      _ ≤ ‖V n x - V n y‖ + ‖V n y - W n x‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ ‖V n x - V n y‖ + (‖V n y - W n y‖ + ‖W n y - W n x‖) :=
        add_le_add_right (norm_sub_le_norm_sub_add_norm_sub _ _ _) _
      _ = _ := by
        simp only [← map_sub, LinearIsometryEquiv.norm_map]
        rw [norm_sub_rev y x]
        ring
  constructor
  · intro φ hφ R D v hIn ξ hξ
    obtain ⟨F, hF⟩ := h.1
    have hSmall : 0 < ξ/3 := by positivity
    let D' (n : ℕ) := (L (φ n))^(ξ/3)*D n
    let w (n : ℕ) := F (φ n) (v n)
    have hTop := hL.comp hφ
    have hOut : BroadInputs (base c) (L ∘ φ) R D' w :=
      hIn.transport hTop (hF.graph.comp hφ) hSmall
    obtain ⟨k, _, hApprox⟩ := hF.price (ξ/3) hSmall
    have hGrowth := ((tendsto_rpow_atTop hSmall).comp hTop).eventually_ge_atTop (5 : ℝ)
    filter_upwards [hPrice.1 φ hφ R D' w hOut (ξ/3) hSmall, hφ.eventually hApprox,
      hIn.1, hIn.2 k, hTop.eventually_ge_atTop 1, hGrowth]
      with n hPriceₙ hApproxₙ hInₙ hGraphₙ hl hGrowthₙ
    let l := L (φ n)
    let e := l^(-93/100+ξ/3 : ℝ)
    let s := l^(ξ/3)
    have hl₀ : 0 < l := zero_lt_one.trans_le hl
    have hs : 5 ≤ s := hGrowthₙ
    have he : 0 ≤ e := Real.rpow_nonneg hl₀.le _
    have hD : 0 ≤ D n := (norm_nonneg _).trans hInₙ.2.2
    have hD2 : ‖v n‖ ≤ 2*D n := hInₙ.2.2.trans
      (le_mul_of_one_le_left hD (by norm_num))
    have hNear : ‖U (φ n) (A (φ n) (v n)) - B (φ n) (w n)‖ ≤ e*R n^(3/2 : ℝ)*(2*D n) :=
      (hFrame (φ n) (v n) (w n)).trans_le (hApproxₙ hInₙ.1 hInₙ.2.1 hD2 hGraphₙ)
    have hCoefficient : e*s + 4*e ≤ l^(-93/100+ξ : ℝ) := by
      calc
        _ = (s+4)*e := by ring
        _ ≤ (5*s)*e := mul_le_mul_of_nonneg_right (by linarith only [hs]) he
        _ ≤ (s*s)*e := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hs (by linarith only [hs])) he
        _ = _ := by
          dsimp only [s,e]
          rw [← Real.rpow_add hl₀, ← Real.rpow_add hl₀]
          congr 1
          ring
    change ‖V (φ n) (U (φ n) (A (φ n) (v n))) -
      W (φ n) (U (φ n) (A (φ n) (v n)))‖ ≤ _
    calc
      _ ≤ ‖V (φ n) (B (φ n) (w n)) - W (φ n) (B (φ n) (w n))‖ +
          2*‖U (φ n) (A (φ n) (v n)) - B (φ n) (w n)‖ := hTriangle _ _ _
      _ ≤ e*R n^(3/2 : ℝ)*(s*D n) + 2*(e*R n^(3/2 : ℝ)*(2*D n)) :=
        add_le_add hPriceₙ (mul_le_mul_of_nonneg_left hNear (by norm_num))
      _ = (e*s + 4*e)*R n^(3/2 : ℝ)*D n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCoefficient
        (Real.rpow_nonneg (zero_le_one.trans hInₙ.1) _)) hD
  · intro v hv p hp
    obtain ⟨F, _, hForward, _, hExpansion⟩ := h.2
    have hp₂ : 0 < p+2 := by positivity
    obtain ⟨u, hu, hExpansionₙ⟩ := hExpansion v hv (p+2) hp₂
    let w (n : ℕ) := F n (v n) - (L n : ℂ)⁻¹ • u n
    have hw : JointColumn (completedSectors.jointEnergy c.hbar 1) L w :=
      (hForward v hv).sub (inverse_scale_column hL hu)
    filter_upwards [hL.eventually_ge_atTop 2, hExpansionₙ, hPrice.2 w hw (p+2) hp₂]
      with n hl hExpansionₙ hPriceₙ
    have hl₀ : 0 < L n := (by norm_num : (0 : ℝ) < 2).trans_le hl
    have hNear : ‖U n (A n (v n)) - B n (w n)‖ ≤ (L n)^(-(p+2)) :=
      (hFrame n (v n) (w n)).trans_le hExpansionₙ
    have hPower : 3 ≤ (L n)^(2 : ℝ) := by
      rw [Real.rpow_two]
      exact (by norm_num : (3 : ℝ) ≤ 2^2).trans (pow_le_pow_left₀ (by norm_num) hl 2)
    change ‖V n (U n (A n (v n))) - W n (U n (A n (v n)))‖ ≤ _
    calc
      _ ≤ ‖V n (B n (w n)) - W n (B n (w n))‖ +
          2*‖U n (A n (v n)) - B n (w n)‖ := hTriangle _ _ _
      _ ≤ (L n)^(-(p+2)) + 2*(L n)^(-(p+2)) :=
        add_le_add hPriceₙ (mul_le_mul_of_nonneg_left hNear (by norm_num))
      _ = 3*(L n)^(-(p+2)) := by ring
      _ ≤ (L n)^(2 : ℝ)*(L n)^(-(p+2)) :=
        mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg hl₀.le _)
      _ = _ := by rw [← Real.rpow_add hl₀]; congr 1; ring

end QG.Scalar.Dynamics.Radiation
