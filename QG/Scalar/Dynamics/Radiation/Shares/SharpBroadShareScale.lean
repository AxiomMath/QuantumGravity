import QG.Scalar.Dynamics.Radiation.Shares.BroadShareExpansion
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadShareRate

/-! A nonzero leading label sets a lower scale for the shared expansion. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Einstein
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (xNorm_sub_le_add xNorm_zero_eq_normAmp)
open QG.Scalar.Laboratory (newton_energy_label)
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw
open private response_annular_label_weight from QG.Scalar.Fields.Probes.Moments.ResponseSquareVacuumTwist
open private normAmp_le_of_component_le from QG.Scalar.Fields.Operators.Frequency

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem share_annular_energy_pos (c : Constants) {u : Amp}
    (hAnn : Annular u) (hu : u ≠ 0) (hEnergy : X 0 (toEnergy c u)) :
    0 < xNorm 0 (toEnergy c u) := by
  have hAmp : Amplitude (toEnergy c u) := by simpa only [X, xWeight_zero] using hEnergy
  rw [xNorm_zero_eq_normAmp, ← ampLp_norm hAmp, norm_pos_iff]
  intro hZero
  have hEnergyZero : toEnergy c u =ᵐ[volume] 0 := by
    refine (frameRep_ampLp hAmp).symm.trans ?_
    rw [hZero]
    exact realFrame_rep_zero
  have hAe : u =ᵐ[volume] 0 := by
    filter_upwards [hEnergyZero, toAmp_toEnergy c u] with k hk hRound
    rw [← hRound]
    simp only [toAmp, weightedAmp, hk, Pi.zero_apply, smul_zero]
  apply hu
  funext k i
  have hi : (fun p => u p i) =ᵐ[volume] (fun _ => (0:ℂ)) :=
    hAe.mono fun p hp => congrFun hp i
  exact congrFun (Measure.eq_of_ae_eq hi ((hAnn.2.1 i 0).continuous) continuous_const) k

private theorem share_xNorm_zero_le_one {y : Amp} (h₀ : X 0 y) (h₁ : X 1 y) :
    xNorm 0 y ≤ xNorm 1 y := by
  rw [xNorm_zero_eq_normAmp, xNorm]
  apply normAmp_le_of_component_le (by simpa only [X, xWeight_zero] using h₀) h₁
  intro k i
  have hk : 1 ≤ bracket k := Real.one_le_sqrt.mpr (le_add_of_nonneg_right (sq_nonneg _))
  simp only [xWeight, weightedAmp, pow_one, Pi.smul_apply, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (zero_le_one.trans hk)]
  exact le_mul_of_one_le_left (norm_nonneg _) hk

theorem BroadShareExpansion.lower {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp} (h : BroadShareExpansion c W δ a L b x u v)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) (hu : u ≠ 0) :
    ∃ K > (0:ℝ), ∀ᶠ n in atTop,
      K * |b n| ≤ xNorm 0 (toEnergy c (x n)) ∧ K * |b n| ≤ xNorm 1 (toEnergy c (x n)) := by
  let G := broadShareCost W δ a L b
  let d (n : ℕ) := x n - b n • u
  have hFirst : MiddleInput (fun n => G n * (b n)^2) d := h.first
  obtain ⟨D, hD, hSize⟩ := hFirst.size 1
  let E := Real.sqrt c.hbar * D
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) hD
  have hLinear : X 0 (toEnergy c u) :=
    (newton_energy_label c 0 h.linear.1 (response_annular_label_weight h.linear 1)).1
  let K := xNorm 0 (toEnergy c u) / 2
  have hK : 0 < K := half_pos (share_annular_energy_pos c h.linear hu hLinear)
  have hRate : Tendsto (fun n => E*(G n)^2*|b n|) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using
      (broad_share_rate (W := W) hδ ha hs).const_mul E
  refine ⟨K, hK, ?_⟩
  filter_upwards [hSize, hRate.eventually_le_const hK] with n hn hSmall
  have hResidual := newton_energy_label c 0 (hFirst.valid n) (hFirst.weighted n 1)
  have hG : G n ≤ (G n)^2 := by
    have hg : 1 ≤ G n := broad_share_cost W δ a L b n
    nlinarith only [mul_nonneg (zero_le_one.trans hg) (sub_nonneg.mpr hg)]
  have hError : xNorm 0 (toEnergy c (d n)) ≤ K * |b n| := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (d n)) := hResidual.2
    _ ≤ Real.sqrt c.hbar * (D*(G n*(b n)^2)) :=
      mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = (E*G n*|b n|)*|b n| := by dsimp only [E]; rw [← sq_abs (b n)]; ring
    _ ≤ (E*(G n)^2*|b n|)*|b n| :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG hE) (abs_nonneg _)) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right hSmall (abs_nonneg _)
  have hX (m : ℕ) : X m (toEnergy c (x n)) :=
    (newton_energy_label c m (h.entry.input.valid n) (h.entry.input.weighted n (m+1))).1
  have hDiff : toEnergy c (x n) - toEnergy c (d n) = b n • toEnergy c u := by
    have hd : toEnergy c (d n) = toEnergy c (x n) - b n • toEnergy c u := by
      funext k
      simp only [d, toEnergy, weightedAmp, Pi.sub_apply, Pi.smul_apply, smul_sub]
      rw [smul_comm (Real.sqrt (c.hbar * ‖k‖)) (b n)]
    rw [hd, sub_sub_cancel]
  have hTriangle := xNorm_sub_le_add (hX 0) hResidual.1
  rw [hDiff, xNorm_smul _ hLinear] at hTriangle
  have hCoeff : xNorm 0 (toEnergy c u) = 2*K := by dsimp only [K]; ring
  have hLower : K*|b n| ≤ xNorm 0 (toEnergy c (x n)) := by
    rw [hCoeff] at hTriangle
    linarith only [hTriangle, hError]
  exact ⟨hLower, hLower.trans (share_xNorm_zero_le_one (hX 0) (hX 1))⟩

end QG.Scalar.Dynamics.Radiation
