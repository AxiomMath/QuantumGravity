import QG.Scalar.BlackHoles.Records.Outgoing.SmoothMass
import QG.Scalar.BlackHoles.Records.Histories.Mesh
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! One set of material controls before choosing the route or the draw. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Canonical.MaterialDomain

/-- The external errors can converge arbitrarily slowly. A logarithmic lower
bound allows both the derivative budget and the lower powered cutoff. -/
def controlScale (error : ℝ → ℝ) (R : ℝ) :=
  1 / max 1 (Real.log R) + 2 * |error R|

theorem controlScale_pos (error : ℝ → ℝ) (R : ℝ) : 0 < controlScale error R := by
  unfold controlScale
  positivity

theorem controlScale_dominates (error : ℝ → ℝ) (R : ℝ) :
    |error R| < controlScale error R / 2 := by
  unfold controlScale
  have h : 0 < 1 / max 1 (Real.log R) := by positivity
  linarith

theorem controlScale_tendsto {error : ℝ → ℝ} (he : Tendsto error atTop (𝓝 0)) :
    Tendsto (controlScale error) atTop (𝓝 0) := by
  have hl : Tendsto (fun R => max 1 (Real.log R)) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_max_right _ _) Real.tendsto_log_atTop
  unfold controlScale
  simpa only [Pi.inv_apply, abs_zero, mul_zero, add_zero, one_div] using
    hl.inv_tendsto_atTop.add (he.abs.const_mul 2)

theorem controlScale_log (error : ℝ → ℝ) (u : ℝ) :
    ∀ᶠ R in atTop, u ≤ controlScale error R * (Real.log R)^2 := by
  filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 1 u))]
    with R hR
  have h₁ := (le_max_left _ _).trans hR
  have hp := zero_lt_one.trans_le h₁
  refine ((le_max_right _ _).trans hR).trans ?_
  rw [controlScale,max_eq_right h₁,add_mul,show 1 / Real.log R * Real.log R ^ 2 =
    Real.log R by field_simp]
  exact le_add_of_nonneg_right (by positivity)

variable (centre : ℝ) (hc : centre ∈ Set.Ioo 1.9694 1.9709) (collar : ℝ → ℝ)
  (hc' : ∀ R, collar R < 2) (slow opening : ℝ → ℝ)

/-- `slow` is a common envelope for the prescribed slow scales, and `opening`
bounds the timing errors of both idle settings. The shell sits beyond the collar. -/
def settings (R : ℝ) : Controls :=
  let x := max 1.98 (collar R)
  let a := (x+2)/2
  let b := (a+2)/2
  have hl : 1.98 ≤ x := le_max_left _ _
  have hu : x < 2 := max_lt (by norm_num) (hc' R)
  have h := controlScale_pos slow R
  controls centre (min 0.001 (controlScale slow R)) a b (controlScale slow R)
    (controlScale opening R) hc ⟨lt_min (by norm_num) h,(min_le_left _ _).trans_lt
      (by norm_num)⟩ (by unfold a; linarith) (by unfold b a; linarith)
    (by unfold b a; linarith) h (controlScale_pos opening R)

theorem settings_collar (R : ℝ) :
    collar R ≤ (settings centre hc collar hc' slow opening R).inner := by
  change collar R ≤ (max 1.98 (collar R)+2)/2
  linarith [hc' R, le_max_right (1.98 : ℝ) (collar R)]

theorem settings_rates (hs : Tendsto slow atTop (𝓝 0)) (ho : Tendsto opening atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in atTop, let C := settings centre hc collar hc' slow opening R
      C.width ≤ ε ∧ C.poweredScale < ε ∧ 1/ε ≤ C.poweredScale*(Real.log R)^2 ∧
      C.idleWidth < ε ∧ |opening R| < C.idleWidth/2 ∧ |slow R| < C.poweredScale/2 := by
  filter_upwards [(controlScale_tendsto hs).eventually (gt_mem_nhds hε),
    (controlScale_tendsto ho).eventually (gt_mem_nhds hε),controlScale_log slow (1/ε)]
    with R h₁ h₂ h₃
  exact ⟨(min_le_right _ _).trans (le_of_lt h₁),h₁,h₃,h₂,controlScale_dominates _ _,
    controlScale_dominates _ _⟩

theorem loan_bandwidth_limit {ζ : ℝ} (hz : 2*ζ < 1) :
    Tendsto (fun R => loan ζ R * bandwidth R) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 (sub_pos.mpr hz)).tendsto_div_nhds_zero
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
  rw [Real.rpow_sub hR, Real.rpow_one, Real.rpow_two, loan, bandwidth, div_div_eq_mul_div]
  ring

theorem loan_bandwidth (d : Driven.Mesh) :
    ∀ᶠ R in atTop, 0 < bandwidth R ∧ 1.002 * loan d.ζ R * bandwidth R ≤ 1 := by
  have hζ : 2*d.ζ < 1 := by linarith [d.positive.2.2.1.2]
  have h := (loan_bandwidth_limit hζ).const_mul 1.002
  rw [mul_zero] at h
  filter_upwards [eventually_gt_atTop (1:ℝ),h.eventually (gt_mem_nhds zero_lt_one)]
    with R hR hr
  have hlog := Real.log_pos hR
  have hp := zero_lt_one.trans hR
  rw [mul_assoc]
  exact ⟨by unfold bandwidth; positivity, le_of_lt hr⟩

theorem active_floor {b : Radius} (j : Late.Shell b) {m R : ℝ}
    (hp : 0 < bandwidth R) (hf : 1.002 * j.floor * bandwidth R ≤ 1)
    (hm : 1 < m * bandwidth R) : Late.smoothMass j m = m :=
  smoothMass_active j (le_of_mul_le_mul_right (hf.trans hm.le) hp)

end QG.Scalar.Records
