import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadGate
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadCommonPower

/-! The commutator of the tapered energy gate with the visible common row. -/

noncomputable section

open Filter Set QG.Spectral
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Recognition
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open Canonical.RadialDelay (Windows)
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory (newtonColourVisible)
open private shellSubtractionWeight_borel shellSubtractionWeight_le
  from QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionTail

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

/-- The same laboratory energy window suffices for every visible
common row cutoff. The four capped powers give a bound independent of
the central energy, which is absorbed by the stated eventual price. -/
theorem broad_common_gate (Y : NewtonRows Z visible Ec δ a) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ (stage : ℕ → ℕ) (sign : Bool) (n : ℕ) (D : ℝ),
      let G := broadGate c d (13/4) (15/4)
      let T := newtonColourVisible c visible stage (Y.K sign) D n
      ∀ x y : completedHilbert.E, finiteCount (base c) n x → finiteCount (base c) n y →
        E.P (Icc (d/4) (4*d)) x = x → E.P (Icc (d/4) (4*d)) y = y →
        ‖⟪x, G (T y) - T (G y)⟫_ℂ‖ ≤ d * ‖x‖ * ‖y‖ := by
  intro E
  obtain ⟨K, hK, hPower⟩ := broad_common_power Y
  filter_upwards [hPower, eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (24000*K)]
    with d hPower hd hLarge
  intro stage sign n D G T x y hx hy hxB hyB
  have hdPos : 0 < d := zero_lt_one.trans_le hd
  let b₁ := d-(13/4)*(d/1000)
  let b₂ := d-(15/4)*(d/1000)
  let b₃ := d+(15/4)*(d/1000)
  let b₄ := d+(13/4)*(d/1000)
  let A (b : ℝ) := E.bounded (shellSubtractionWeight b 1)
  let U (b : ℝ) := A b (T y) - T (A b y)
  let M := K * ‖x‖ * (3*d*‖y‖)
  have hPair (b : ℝ) (hb : b ≤ 2*d) : ‖⟪x, U b⟫_ℂ‖ ≤ M := by
    have hNorm : ‖A b‖ ≤ 1 + max b 0 :=
      boundedNorm E (shellSubtractionWeight_borel b 1) (by positivity) (fun e => by
        simpa only [pow_one] using shellSubtractionWeight_le b 1 e)
    have hMax : max b 0 ≤ 2*d := max_le hb (by positivity)
    have hApply : ‖A b y‖ ≤ 3*d*‖y‖ :=
      (A b).le_of_opNorm_le (hNorm.trans (by linarith only [hMax, hd])) y
    exact (hPower stage sign n b D x y hx hy hxB hyB).trans
      (mul_le_mul_of_nonneg_left hApply (mul_nonneg hK (norm_nonneg _)))
  have h₁ := hPair b₁ (by dsimp only [b₁]; linarith only [hd])
  have h₂ := hPair b₂ (by dsimp only [b₂]; linarith only [hd])
  have h₃ := hPair b₃ (by dsimp only [b₃]; linarith only [hd])
  have h₄ := hPair b₄ (by dsimp only [b₄]; linarith only [hd])
  let w : ℝ := (15/4-13/4)*(d/1000)
  let z : ℂ := (w : ℂ)⁻¹
  have hw : w = d/2000 := by dsimp only [w]; ring
  have hz : ‖z‖ = 2000/d := by
    dsimp only [z]
    rw [norm_inv, Complex.norm_real, hw, Real.norm_of_nonneg (by positivity), inv_div]
  have hExpand : G (T y) - T (G y) = z • ((U b₁ - U b₂) - (U b₃ - U b₄)) := by
    change (z • ((A b₁ - A b₂) - (A b₃ - A b₄))) (T y) -
      T ((z • ((A b₁ - A b₂) - (A b₃ - A b₄))) y) = _
    simp only [sub_apply, smul_apply, map_smul, map_sub, ← smul_sub, U]
    congr 1
    abel
  rw [hExpand, inner_smul_right, norm_mul, hz]
  simp only [inner_sub_right]
  calc
    _ ≤ (2000/d) * ((M + M) + (M + M)) :=
      mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
        (add_le_add ((norm_sub_le _ _).trans (add_le_add h₁ h₂))
          ((norm_sub_le _ _).trans (add_le_add h₃ h₄)))) (by positivity)
    _ = (24000*K) * ‖x‖ * ‖y‖ := by
      dsimp only [M]
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hLarge (norm_nonneg _)) (norm_nonneg _)

end QG.Scalar.Dynamics.Radiation
