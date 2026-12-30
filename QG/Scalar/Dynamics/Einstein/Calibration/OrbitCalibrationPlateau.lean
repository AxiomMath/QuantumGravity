import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationTaperLimit
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClip

/-! Local cutoff plateau along convergent nonzero screen inputs. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open Fields
open Scattering (step_one)
open Scattering.ParticleCalibration (beta)

set_option autoImplicit false
set_option maxHeartbeats 2000000

local notation "E" => (screenSpace : Type)
local notation "P" => orbitTaperForm

private theorem beta_plateau {j a : ℕ} {m M s : ℝ} (hm : 0 < m) (hs : s ∈ Ioo m M)
    (hJ : max (2 / m) (2 * M) ≤ (j : ℝ)^a) : beta j a s = 1 := by
  have hs₀ := hm.trans hs.1
  have hlo : 2 ≤ (j : ℝ)^a * s := by
    calc
      2 = (2 / m) * m := (div_mul_cancel₀ _ hm.ne').symm
      _ ≤ (j : ℝ)^a * m := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans hJ) hm.le
      _ ≤ (j : ℝ)^a * s := mul_le_mul_of_nonneg_left hs.1.le (by positivity)
  have hhi : 2 ≤ (j : ℝ)^a / s := (le_div_iff₀ hs₀).mpr
    ((mul_le_mul_of_nonneg_left hs.2.le (by norm_num : (0 : ℝ) ≤ 2)).trans
      ((le_max_right _ _).trans hJ))
  rw [beta, step_one _ hlo, step_one _ hhi, mul_one]

/-- Both cutoff factors equal one throughout a neighborhood of each
sufficiently late input. -/
theorem orbit_clip_cutoffs_eventually_one {j : ℕ → ℕ} {X : ℕ → E} {x : E}
    (hj : Tendsto j atTop atTop) (hX : Tendsto X atTop (𝓝 x)) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, ∀ᶠ y in 𝓝 (X n),
      beta (j n) 128 (P (j n) 0 y y) = 1 ∧ beta (j n) 32 (P (j n) 1 y y) = 1 := by
  let q := P 0 1 x x
  let m := q / 2
  let M := q + 1
  have hq : 0 < q := orbit_taper_global_pos hx
  have hm : 0 < m := by dsimp [m]; positivity
  have hqRange : q ∈ Ioo m M := by
    change q / 2 < q ∧ q < q + 1
    constructor <;> linarith
  have hReal : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hj
  have hPowers (a : ℕ) (ha : a ≠ 0) : Tendsto (fun n => (j n : ℝ)^a) atTop atTop :=
    (tendsto_pow_atTop ha).comp hReal
  filter_upwards [(orbit_taper_diag_tendsto hj hX 0).eventually (Ioo_mem_nhds hqRange.1 hqRange.2),
    (orbit_taper_diag_tendsto hj hX 1).eventually (Ioo_mem_nhds hqRange.1 hqRange.2),
    (hPowers 128 (by decide)).eventually_ge_atTop (max (2 / m) (2 * M)),
    (hPowers 32 (by decide)).eventually_ge_atTop (max (2 / m) (2 * M))]
    with n hBand hGlobal hBandTop hGlobalTop
  have hB : ∀ᶠ y in 𝓝 (X n), P (j n) 0 y y ∈ Ioo m M :=
    (orbit_taper_diag_continuous (j n) 0).continuousAt.eventually (Ioo_mem_nhds hBand.1 hBand.2)
  have hG : ∀ᶠ y in 𝓝 (X n), P (j n) 1 y y ∈ Ioo m M :=
    (orbit_taper_diag_continuous (j n) 1).continuousAt.eventually (Ioo_mem_nhds hGlobal.1 hGlobal.2)
  filter_upwards [hB, hG] with y hyB hyG
  exact ⟨beta_plateau hm hyB hBandTop, beta_plateau hm hyG hGlobalTop⟩

/-- On the plateau the clip is the inverse square of the band reading. -/
theorem orbit_clip_eventually_plateau {j : ℕ → ℕ} {X : ℕ → E} {x : E}
    (hj : Tendsto j atTop atTop) (hX : Tendsto X atTop (𝓝 x)) (hx : x ≠ 0) :
    ∀ᶠ n in atTop, orbitClip (j n) =ᶠ[𝓝 (X n)] fun y => ((P (j n) 0 y y)⁻¹)^2 := by
  filter_upwards [orbit_clip_cutoffs_eventually_one hj hX hx] with n hn
  filter_upwards [hn] with y hy
  simp only [orbitClip, orbitBandFactor, orbitGlobalFactor, hy.1, hy.2, mul_one, one_pow]

end QG.Scalar.Dynamics.Einstein
