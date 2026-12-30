import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationSpeed

/-! All orders run at the same radius. The zeroth index of
the simultaneous tests carries the inverse moment. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff
open QG.Scalar.Geometry (xNorm_nonneg)
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

local notation "E" => (screenSpace : Type)
variable {c : Constants} {j : ℕ} {ℓ : ℝ}

namespace OrbitBank

def growth (c : Constants) (k : ℕ) : ℝ := (field_order c k).choose

theorem growth_nonneg (c : Constants) (k : ℕ) : 0 ≤ growth c k :=
  (field_order c k).choose_spec.1

def inverseGrowth (c : Constants) : ℝ := (field_infrared c).choose

theorem inverseGrowth_nonneg (c : Constants) : 0 ≤ inverseGrowth c :=
  (field_infrared c).choose_spec.1

structure Small (c : Constants) (r : ℝ) : Prop where
  pos : 0 < r
  unit : r ≤ 1
  contraction : 2 * ((field_lipschitz c).choose * r) < 1
  cap : growth c 2 * r ≤ 1/4
  loss : growth c 0 * r * Real.exp (growth c 0 * r) ≤ 1/2

theorem eventually_small (c : Constants) : ∀ᶠ r in 𝓝[>] (0:ℝ), Small c r := by
  have hi : Tendsto (fun r : ℝ => r) (𝓝[>] (0:ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hg (k : ℕ) : Tendsto (fun r => growth c k * r) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using hi.const_mul (growth c k)
  have hC : Tendsto (fun r => 2 * ((field_lipschitz c).choose * r))
      (𝓝[>] (0:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (hi.const_mul (field_lipschitz c).choose).const_mul 2
  have hL := (hg 0).mul ((Real.continuous_exp.tendsto 0).comp (hg 0))
  rw [zero_mul] at hL
  filter_upwards [self_mem_nhdsWithin, hi.eventually_le_const zero_lt_one,
    hC.eventually_lt_const zero_lt_one, (hg 2).eventually_le_const (by norm_num : (0:ℝ) < 1/4),
    hL.eventually_le_const (by norm_num : (0:ℝ) < 1/2)] with r hr hu hK h₂ h₀
  exact ⟨hr,hu,hK,h₂,h₀⟩

def testWeight : ℕ → Space3 → ℝ
  | 0 => orbitInfraWeight
  | k+1 => orbitOrder k

def allowance (r : ℝ) (x : Amp) : ℕ → ℝ
  | 0 => r + normAmp (weightAmp orbitInfraWeight x)
  | k+1 => xNorm k x

def rate (c : Constants) (r : ℝ) : ℕ → ℝ
  | 0 => 2 * inverseGrowth c * r
  | k+1 => growth c k * r

theorem allowance_nonneg {r : ℝ} (hr : 0 ≤ r) (x : Amp) (k : ℕ) : 0 ≤ allowance r x k := by
  cases k with
  | zero => exact add_nonneg hr (Real.sqrt_nonneg _)
  | succ k => exact xNorm_nonneg k x

theorem rate_nonneg (c : Constants) {r : ℝ} (hr : 0 ≤ r) (k : ℕ) : 0 ≤ rate c r k := by
  cases k with
  | zero => exact mul_nonneg (mul_nonneg (by norm_num) (inverseGrowth_nonneg c)) hr
  | succ k => exact mul_nonneg (growth_nonneg c k) hr

end OrbitBank

end QG.Scalar.Dynamics.Einstein
