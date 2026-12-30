import QG.Scalar.Dynamics.Einstein.Opening.OpeningArc
import QG.Scalar.Dynamics.Einstein.Opening.OpeningShearIntervals

/-! The interval price keeps a fixed multiple after each of the two
colours. The same lab energy coordinates enter the global profiles. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open Canonical.RadialDelay (legEnergy)
open QG.Geometry (freeEnergy)

set_option autoImplicit false

def OpeningIntervals (c : Constants) (L : ℕ → ℝ) (x : ℕ → Amp) : Prop :=
  ∃ K ≥ (0:ℝ), ∀ᶠ n in atTop, ∀ lo hi : ℝ, 0 ≤ lo → lo ≤ hi →
    hi ≤ L n^(1/100:ℝ) → hi-lo ≤ L n^(-1/3:ℝ) →
    normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator (toEnergy c (x n))) ≤ K*L n^(-1/200:ℝ)

theorem OpeningIntervals.shear (c : Constants) {m : ℕ} (z : Fin m → Label)
    {L b : ℕ → ℝ} {u : ℕ → Label} (hp : ∀ n, 0 < L n) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0))
    (hu : ∀ n, u n ∈ Submodule.span ℝ (range z) ∧ freeEnergy (u n) = 1 ∧ 0 < b n) :
    OpeningIntervals c L (fun n =>
      responseLargeKickCenterLabel (lateShear c) (hp n) (amplitude c.hbar (b n • u n))) := by
  refine ⟨1,zero_le_one,?_⟩
  filter_upwards [opening_shear_intervals c z hp hL hb hu,hL.eventually_ge_atTop 1]
    with n price hn lo hi h₀ h₁ h₂ h₃
  rw [one_mul]
  exact (price lo hi h₀ h₁ h₂ h₃).trans (Real.rpow_le_rpow_of_exponent_le hn (by norm_num))

end QG.Scalar.Dynamics.Einstein
