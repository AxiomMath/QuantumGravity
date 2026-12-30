import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadArcPrices
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! Quadratically normalized bounds from the ordinary derivatives on a signed arc. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson
open QG.Scalar.Geometry (xNorm_eq_of_ae xNorm_smul)
open private amplitude_congr normAmp_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false

private theorem weightedAmp_real_smul (a : ℝ) (f : Amp) (w : Space3 → ℝ) :
    weightedAmp (a • f) w = a • weightedAmp f w := by
  funext k
  exact smul_comm (w k) a (f k)

/-- Quadratic control of the Hamiltonian source gives uniform amplitude and
weighted energy bounds after normalizing the increment. -/
theorem broad_arc_normalized {c : Constants} {T : ℝ} {F v G : ℕ → ℝ → Amp}
    {b : ℕ → ℝ} {u : ℕ → Amp}
    (hb : ∀ᶠ n in atTop, b n ≠ 0)
    (hF : ∀ᶠ n in atTop, ∀ s, Amplitude (F n s))
    (hu : ∀ᶠ n in atTop, u n =ᵐ[volume] F n T - F n 0)
    (hd : ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T, Amplitude (v n s) ∧
      HasDerivAt (fun r => ampLp (F n r)) (ampLp (v n s)) s ∧
      toEnergy c (v n s) =ᵐ[volume] vectorField (G n s))
    (hB : ∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, ∀ s ∈ uIcc (0 : ℝ) T,
      X m (G n s) ∧ xNorm m (G n s) ≤ C * (b n)^2) :
    let y := fun n => ((b n)^2)⁻¹ • u n
    (∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ C) ∧
      (∀ m, ∃ C ≥ (0 : ℝ), ∀ᶠ n in atTop, xNorm m (toEnergy c (y n)) ≤ C) := by
  intro y
  have hBounds (m : ℕ) : ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop,
      (Amplitude (toAmp c (y n)) ∧ normAmp (toAmp c (y n)) ≤ c.hbar⁻¹ * K) ∧
        xNorm m (toEnergy c (y n)) ≤ 3 * K := by
    obtain ⟨C, hC, hCn⟩ := hB (m + 1)
    let K := C * |T|
    refine ⟨K, mul_nonneg hC (abs_nonneg _), ?_⟩
    filter_upwards [hb, hF, hu, hd, hCn] with n hbn hFn hun hdn hBn
    obtain ⟨⟨hX, hXBound⟩, hAmp, hAmpBound⟩ := broad_arc_prices hFn
      (fun s hs => (hdn s hs).1) (fun s hs => (hdn s hs).2.1)
      (fun s hs => (hdn s hs).2.2) m hBn
    let z := F n T - F n 0
    let a := ((b n)^2)⁻¹
    have ha : 0 ≤ a := inv_nonneg.mpr (sq_nonneg _)
    have hCancel (p : ℝ) : a * (p * (C * (b n)^2) * |T|) = p * K := by
      calc
        _ = (a * (b n)^2) * (p * K) := by dsimp only [K]; ring
        _ = _ := by rw [show a * (b n)^2 = 1 from inv_mul_cancel₀ (pow_ne_zero _ hbn), one_mul]
    have hEq : y n =ᵐ[volume] a • z :=
      hun.mono fun k hk => by simp only [y, a, z, Pi.smul_apply, hk]
    have hAmpAE : toAmp c (y n) =ᵐ[volume] toAmp c (a • z) :=
      hEq.mono fun k hk => by simp only [toAmp, weightedAmp, hk]
    have hEnergyAE : toEnergy c (y n) =ᵐ[volume] toEnergy c (a • z) :=
      hEq.mono fun k hk => by simp only [toEnergy, weightedAmp, hk]
    rw [amplitude_congr hAmpAE, normAmp_congr hAmpAE, xNorm_eq_of_ae m hEnergyAE,
      show toAmp c (a • z) = a • toAmp c z from weightedAmp_real_smul _ _ _,
      show toEnergy c (a • z) = a • toEnergy c z from weightedAmp_real_smul _ _ _,
      xNorm_smul a hX, abs_of_nonneg ha]
    refine ⟨⟨amplitude_smul (a : ℂ) hAmp, ?_⟩,
      (mul_le_mul_of_nonneg_left hXBound ha).trans_eq (hCancel 3)⟩
    change normAmp ((a : ℂ) • toAmp c z) ≤ c.hbar⁻¹ * K
    rw [← ampLp_norm (amplitude_smul (a : ℂ) hAmp), ampLp_smul _ hAmp, norm_smul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ha, ampLp_norm hAmp]
    exact (mul_le_mul_of_nonneg_left hAmpBound ha).trans_eq (hCancel _)
  obtain ⟨K, hK, hKBound⟩ := hBounds 0
  refine ⟨⟨c.hbar⁻¹ * K, mul_nonneg (inv_nonneg.mpr c.quantum.le) hK,
    hKBound.mono fun _ hn => hn.1⟩, ?_⟩
  intro m
  obtain ⟨K, hK, hKBound⟩ := hBounds m
  exact ⟨3 * K, mul_nonneg (by norm_num) hK, hKBound.mono fun _ hn => hn.2⟩

end QG.Scalar.Dynamics.Radiation
