import QG.Scalar.Dynamics.Einstein.Fluctuations.KickOpening
import QG.Scalar.Dynamics.Einstein.Fluctuations.KickEnergy
import QG.Scalar.Dynamics.Einstein.Opening.SoftCentre

/-! `sp:II:dy:share`. At every shrinking strength, the remaining centre error comes from
the regular rotations. The preliminary affine shear has a uniform quadratic bound. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields QG.Geometry
open QG.Scalar.Geometry (xNorm_add_le x_add)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private norm_add_le_amp from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {A : Shear c} {L b : ℕ → ℝ} {u : ℕ → Label} {p : ℕ → Amp}
    {hl : ∀ n, 0 < L n}

/-- The fitted particle centre after the two regular rotations. The
increment is measured from the exact sheared launch. -/
def OpeningRotation (A : Shear c) {L : ℕ → ℝ} (hl : ∀ n, 0 < L n)
    (b : ℕ → ℝ) (u : ℕ → Label) (p : ℕ → Amp) : Prop :=
  let g := fun n => responseLargeKickCenterLabel A (hl n) (amplitude c.hbar (b n • u n))
  (∀ n, SmoothEnergy (p n)) ∧ (∀ n, Amplitude (toAmp c (p n))) ∧
    (∀ j : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm j (p n - toEnergy c (g n)) ≤ δ * b n) ∧
    ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, normAmp (toAmp c (p n) - g n) ≤ K * b n

theorem OpeningRotation.close (h : OpeningRotation A hl b u p) {m : ℕ} (z : Fin m → Label)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    ∀ j : ℕ, ∀ δ > (0 : ℝ), ∀ᶠ n in atTop,
      xNorm j (p n - energyData c (b n • u n)) ≤ δ * b n := by
  intro j δ hδ
  obtain ⟨D,hD,hDrift⟩ := kick_energy_drift A j
  obtain ⟨M,_,hM⟩ := opening_unit_weights c z (j+3)
  have hSmall := (hb.const_mul (D * M^2)).eventually_lt_const
    (show D * M^2 * 0 < δ/2 by simpa only [mul_zero] using half_pos hδ)
  filter_upwards [h.2.2.1 j (δ/2) (half_pos hδ),hSmall] with n hn he
  let f := amplitude c.hbar (b n • u n)
  let g := responseLargeKickCenterLabel A (hl n) f
  let y := energyData c (b n • u n)
  obtain ⟨hX,hPrice⟩ := hDrift (hl n) (amplitude_valid c.quantum (b n • u n))
    (weighted_amplitude_valid _ c.quantum _)
  change X j (toEnergy c g - y) at hX
  have hVal : X j (toEnergy c g) := by
    have hY : X j y := Canonical.CarrierLabels.smoothLabels c (b n • u n) j
    simpa only [sub_add_cancel] using x_add hX hY
  have h₁ : xNorm j (toEnergy c g - y) ≤ δ/2 * b n := by
    have hW := hM (u n) (hu n).1 (hu n).2.1 (b n) (hu n).2.2
    calc
      _ ≤ D * (M * b n)^2 := hPrice.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hW 2) hD)
      _ = (D * M^2 * b n) * b n := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right he.le (hu n).2.2.le
  calc
    _ = xNorm j (p n - toEnergy c g + (toEnergy c g - y)) := by rw [sub_add_sub_cancel]
    _ ≤ _ := xNorm_add_le (x_sub (h.1 n j) hVal) hX
    _ ≤ δ/2 * b n + δ/2 * b n := add_le_add hn h₁
    _ = _ := by ring

/-- The full label amplitude keeps a factor of the strength, and
every ordinary moment is bounded. -/
theorem OpeningRotation.fitted (h : OpeningRotation A hl b u p) {m : ℕ} (z : Fin m → Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    FittedCentre c L p ∧ ∃ K ≥ (0 : ℝ), ∀ᶠ n in atTop, normAmp (toAmp c (p n)) ≤ K*b n := by
  obtain ⟨D,hD,hd⟩ := h.2.2.2
  obtain ⟨C,hC,hc⟩ := opening_kick_amplitude A z
  have hAmp : ∀ᶠ n in atTop, normAmp (toAmp c (p n)) ≤ (D+C)*b n := by
    filter_upwards [hb.eventually_lt_const zero_lt_one,hd] with n hn hCost
    let f := amplitude c.hbar (b n • u n)
    let g := responseLargeKickCenterLabel A (hl n) f
    have hg : Amplitude g := amplitude_add (amplitude_valid c.quantum _) (amplitude_smul _ (config_valid _))
    have hTri := norm_add_le_amp (amplitude_sub (h.2.1 n) hg) hg
    rw [sub_add_cancel] at hTri
    rw [add_mul]
    exact hTri.trans (add_le_add hCost ((hc _ (hu n).1 (hu n).2.1 _ (hu n).2.2 (hl n)).2 hn.le))
  refine ⟨⟨h.1,h.2.1,?_⟩,D+C,add_nonneg hD hC,hAmp⟩
  obtain ⟨M,_,hM⟩ := (relative_soft_centre c z hb hu h.1 (h.close z hb hu)).1
  intro j ε hε
  filter_upwards [hAmp,hb.eventually_lt_const zero_lt_one,
    ((tendsto_rpow_atTop hε).comp hL).eventually_ge_atTop (D+C+M j)] with n ha h₁ hn
  have h₀ : 0 ≤ normAmp (toAmp c (p n)) + xNorm j (p n) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [zero_add, abs_of_nonneg h₀]
  exact (add_le_add (ha.trans (mul_le_of_le_one_right (add_nonneg hD hC) h₁.le))
    (hM n j)).trans hn

end QG.Scalar.Dynamics.Einstein
