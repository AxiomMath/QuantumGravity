import QG.Scalar.Dynamics.Einstein.Response.ResponseShareLinear
import QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale

/-! Lower clock bounds for a weighted, rather than necessarily annular,
leading label. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Dynamics.Einstein QG.Scalar.Dynamics.Radiation
open Canonical.RadialDelay (Windows)
open QG.Scalar.Geometry (xNorm_smul)
open QG.Scalar.Geometry.Dirichlet (xNorm_sub_le_add)
open QG.Scalar.Laboratory (newton_energy_label)
open private share_xNorm_zero_le_one from QG.Scalar.Dynamics.Radiation.Shares.SharpBroadShareScale

set_option autoImplicit false

/-- The actual entry has a lower bound proportional to the signal when
the energy norm of its leading label is positive. -/
theorem ResponseShareJet.lower {c : Constants} {W : Windows} {δ a : ℝ} {L b : ℕ → ℝ}
    {x : ℕ → Amp} {u : Amp} {v : ℕ → Amp} (h : ResponseShareJet c W δ a L b x u v)
    (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b) (hu : 0 < xNorm 0 (toEnergy c u)) :
    ∃ K > (0 : ℝ), ∀ᶠ n in atTop,
      K * |b n| ≤ xNorm 0 (toEnergy c (x n)) ∧ K * |b n| ≤ xNorm 1 (toEnergy c (x n)) := by
  let G := broadShareCost W δ a L b
  let d (n : ℕ) := x n - b n • u
  have hFirst : MiddleInput (fun n => G n * (b n)^2) d := h.first
  obtain ⟨D, hD, hSize⟩ := hFirst.size 1
  let E := Real.sqrt c.hbar * D
  have hE : 0 ≤ E := mul_nonneg (Real.sqrt_nonneg _) hD
  have hLinear : X 0 (toEnergy c u) := (newton_energy_label c 0 h.linear.1 (h.linear.2 1)).1
  let K := xNorm 0 (toEnergy c u) / 2
  have hK : 0 < K := half_pos hu
  have hRate : Tendsto (fun n => E * (G n)^2 * |b n|) atTop (𝓝 0) := by
    simpa only [mul_zero, mul_assoc] using (broad_share_rate (W := W) hδ ha hs).const_mul E
  refine ⟨K, hK, ?_⟩
  filter_upwards [hSize, hRate.eventually_le_const hK] with n hn hSmall
  have hResidual := newton_energy_label c 0 (hFirst.valid n) (hFirst.weighted n 1)
  have hG : G n ≤ (G n)^2 := by
    have hg : 1 ≤ G n := broad_share_cost W δ a L b n
    nlinarith only [mul_nonneg (zero_le_one.trans hg) (sub_nonneg.mpr hg)]
  have hError : xNorm 0 (toEnergy c (d n)) ≤ K * |b n| := calc
    _ ≤ Real.sqrt c.hbar * normAmp (weightAmp (labelWeight 1) (d n)) := hResidual.2
    _ ≤ Real.sqrt c.hbar * (D * (G n * (b n)^2)) :=
      mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _)
    _ = (E * G n * |b n|) * |b n| := by dsimp only [E]; rw [← sq_abs (b n)]; ring
    _ ≤ (E * (G n)^2 * |b n|) * |b n| :=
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
  have hCoeff : xNorm 0 (toEnergy c u) = 2 * K := by dsimp only [K]; ring
  have hLower : K * |b n| ≤ xNorm 0 (toEnergy c (x n)) := by
    rw [hCoeff] at hTriangle
    linarith only [hTriangle, hError]
  exact ⟨hLower, hLower.trans (share_xNorm_zero_le_one (hX 0) (hX 1))⟩

end QG.Scalar.Fields
