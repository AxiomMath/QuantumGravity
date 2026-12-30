import QG.Scalar.Fields.Newton.Angular.HighHeightPrice
import QG.Scalar.Fields.Newton.Angular.HighShareMass
import QG.Scalar.Fields.Newton.Angular.HighShareSaturation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalEdge

/-! The first variation of the principal ordered copy on the physical edge. -/

noncomputable section

open Filter
open scoped Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private trialOrderedHeight trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

private abbrev E := ↥freeSpace

/-- The ordered height diverges along any sequence of diverging widths. -/
theorem high_share_height {b : ℕ → ℝ} (hb : Tendsto b atTop atTop) :
    Tendsto (fun n => trialOrderedHeight (b n)) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_max_right _ _)
    (Real.tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)) hb))

/-- The lower-edge width and stage price give the first variation of
the mass-normalized, saturated principal copy on the incident shell. -/
theorem high_share_edge (c : Constants) {q a S K : ℝ} (hq : 1 ≤ q)
    (ha : 0 < a) (hS : 0 < S) (hK : 0 < K)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (hjt : Tendsto j atTop atTop)
    (ℓ s b : ℕ → ℝ) (hs : ∀ n, 1 ≤ s n) (hCap : ∀ n, s n ≤ K * (j n : ℝ)^2)
    (hsℓ : ∀ n, s n ≤ ℓ n) (hWide : ∀ᶠ n in atTop, (j n : ℝ)^3 ≤ ℓ n)
    (hb : ∀ n, 0 < b n) (hbj : ∀ n, b n ≤ (j n : ℝ)^18) (hbt : Tendsto b atTop atTop)
    {u : ℕ → E} {x : E} (hu : Tendsto u atTop (𝓝 x))
    {ρ : ℕ → ℝ} (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    {σ : ℝ} (hσ₀ : 0 < σ) (hσ : Tendsto (fun n => s n * (ρ n)^2) atTop (𝓝 σ))
    (p : ℕ → ℝ[X]) (hp₀ : ∀ n, (p n).eval 0 = 0)
    (hp : ∀ n, ∀ i ≤ j n, ∀ y ∈ Set.Icc (-S) S,
      |iteratedDeriv i (p n).eval y - iteratedDeriv i id y| ≤ Real.exp (-8 * (j n : ℝ)^4) * S) :
    let W n z := newtonPhysicalEdge c a (hj n) (hb n) (hbj n)
      (zero_lt_one.trans_le ((hs n).trans (hsℓ n)))
      (newtonPhaseDilation (zero_lt_one.trans_le (hs n)) (ρ n • z)) q
    NewtonFirstLimit u (fun n z => (ρ n)⁻¹ *
      (c.mass⁻¹ ^ 2 * ((1 - 3 * Real.exp (-(j n : ℝ))) * (p n).eval (W n z).1)))
      (c.mass⁻¹ ^ 2 * (σ^3 * (strongFree x ^ 2 * highCubic c x)))
      (c.mass⁻¹ ^ 2 • (σ^3 • highMassGradient c x)) := by
  intro W
  have hjReal : Tendsto (fun n => (j n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hjt
  have hWidth : Tendsto (fun n => ℓ n / s n) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (hjReal.atTop_div_const hK)
    filter_upwards [hWide] with n hn
    apply (div_le_div_iff₀ hK (zero_lt_one.trans_le (hs n))).mpr
    calc
      (j n : ℝ) * s n ≤ (j n : ℝ) * (K * (j n : ℝ)^2) :=
        mul_le_mul_of_nonneg_left (hCap n) (Nat.cast_nonneg _)
      _ = (j n : ℝ)^3 * K := by ring
      _ ≤ ℓ n * K := mul_le_mul_of_nonneg_right hn hK.le
  let β (n : ℕ) := trialOrderedStageBeta a (j n)
  have hβ₀ (n : ℕ) : 0 ≤ β n := by
    dsimp only [β, trialOrderedStageBeta]
    positivity
  have hβ : Tendsto (fun n => β n / ρ n) atTop (𝓝 0) := by
    obtain ⟨C, _, hPrice⟩ := high_height_price ha (half_pos hσ₀) hK 1
    have hSmall : Tendsto (fun n => C * (trialOrderedHeight (b n))⁻¹) atTop (𝓝 0) := by
      simpa only [Function.comp_def, mul_zero] using
        (tendsto_inv_atTop_zero.comp (high_share_height hbt)).const_mul C
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hSmall
    filter_upwards [hjt.eventually hPrice, hρ, hbt.eventually_ge_atTop 1,
      hσ.eventually_const_lt (half_lt_self hσ₀)] with n hn hnρ hbn hClock
    have hd : 0 < |ρ n| := abs_pos.mpr hnρ
    have hClock' : σ / 2 ≤ s n * |ρ n| ^ 2 := by
      rw [sq_abs]
      exact hClock.le
    have hGuard := (hn (b n) hbn (hbj n) (hs n) hd hClock' (hCap n)).2.2.1
    have hBound : trialOrderedHeight (b n) * β n ≤ C * |ρ n| := by
      simpa only [pow_one, ← show β n = trialOrderedGuard a (j n) from rfl,
        abs_of_nonneg (hβ₀ n)] using hGuard
    have hh : 0 < trialOrderedHeight (b n) :=
      (by norm_num : (0 : ℝ) < 4).trans_le (le_max_left _ _)
    rw [abs_div, abs_of_nonneg (hβ₀ n), ← div_eq_mul_inv]
    exact (div_le_div_iff₀ hd hh).mpr (by simpa only [mul_comm (β n)] using hBound)
  have hN : Tendsto (fun n => (j n)^4 - 2) atTop atTop :=
    (tendsto_sub_atTop_nat 2).comp ((tendsto_pow_atTop (by decide : 4 ≠ 0)).comp hjt)
  have hMass := high_share_dilated_mass c hq j hj ℓ s hs hCap hsℓ hjt hWidth hu
    hρ ht hN hβ (Eventually.of_forall hβ₀) hσ
  have hW : NewtonFirstLimit u (fun n z => (ρ n)⁻¹ * (W n z).1)
      (σ^3 * (strongFree x ^ 2 * highCubic c x)) (σ^3 • highMassGradient c x) := by
    apply high_share_congr hMass
    exact .of_forall fun _ => .of_forall fun _ => by
      simp only [W, newtonPhysicalEdge, dite_eq_left hq, β]
  have hSat := high_share_saturation hW hρ ht hjt hS p hp₀ hp
  apply high_share_congr (hSat.const_mul (c.mass⁻¹ ^ 2))
  exact .of_forall fun n => .of_forall fun _ => mul_left_comm (c.mass⁻¹ ^ 2) (ρ n)⁻¹ _

end QG.Scalar.Fields
