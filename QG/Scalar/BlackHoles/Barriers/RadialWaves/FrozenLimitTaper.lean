import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenLimit
import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenWaveKernel

/-! Frequency continuity and removal of the spatial taper for real
Volterra exit coefficients. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Barriers

private theorem taper_fade_mem (d : Taper) {r : ℝ} (hr : 0 < r) :
    d.ζ (1-2/r) ∈ Icc (0 : ℝ) 1 := by
  have hD := d.limits.1
  let lo := min r (d.D/2)
  let hi := max r (3*d.D/4)
  have hlo : 0 < lo := lt_min hr (by linarith)
  have hmono {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
      1-2/x ≤ 1-2/y :=
    sub_le_sub_left (div_le_div_of_nonneg_left (by norm_num) hx hxy) _
  constructor
  · calc
      0 = d.ζ (1-2/hi) := (d.fade.2.2.2 hi (le_max_right _ _)).symm
      _ ≤ d.ζ (1-2/r) := d.fade.2.1 (hmono hr (le_max_left _ _))
  · calc
      d.ζ (1-2/r) ≤ d.ζ (1-2/lo) := d.fade.2.1 (hmono hlo (min_le_left _ _))
      _ = 1 := d.fade.2.2.1 lo ⟨hlo, min_le_right _ _⟩

theorem taperedV_abs_le (d : Taper) (i : Multiplet) (x : ℝ) :
    |taperedV d.ζ i x| ≤ |untaperedV i x| := by
  have hr : 0 < radius x := (by norm_num : (0 : ℝ) < 2).trans (radius_gt x)
  have h := taper_fade_mem d hr
  rw [taperedV, abs_mul, abs_of_nonneg h.1]
  exact mul_le_of_le_one_left (abs_nonneg _) h.2

/-- The smoothly tapered radial potential is continuous in the tortoise coordinate. -/
theorem taperedV_continuous (d : Taper) (i : Multiplet) (hs : validMode i.1 i.2) :
    Continuous (taperedV d.ζ i) := by
  have hFactor : Continuous (fun x => 1 - 2 / radius x) :=
    continuous_const.sub (continuous_const.div contDiff_radius.continuous
      fun x => ne_of_gt ((by norm_num : (0 : ℝ) < 2).trans (radius_gt x)))
  exact ((d.fade.1 0).continuous.comp hFactor).mul (continuous_radialV i.1 i.2 hs)

/-- The tapered potentials are Lebesgue-integrable on the whole tortoise line. -/
theorem taperedV_integrable (d : Taper) (i : Multiplet) (hs : validMode i.1 i.2) :
    Integrable (taperedV d.ζ i) := by
  have hUntapered : Integrable (untaperedV i) := integrable_radialV i.1 i.2 hs
  refine hUntapered.abs.mono' (taperedV_continuous d i hs).aestronglyMeasurable ?_
  exact .of_forall fun x => by simpa only [Real.norm_eq_abs] using taperedV_abs_le d i x

/-- Frequency is a continuous parameter on the open positive half-line. -/
theorem frozenExit_continuousOn {V : ℝ → ℝ} (hv : Continuous V) (hi : Integrable V) :
    ContinuousOn (frozenExit V) (Ioi 0) := by
  intro k hk
  apply ContinuousAt.continuousWithinAt
  change Tendsto (frozenExit V) (𝓝 k) (𝓝 (frozenExit V k))
  have hk' : 0 < k := hk
  let c := k/2
  have hc : 0 < c := by dsimp [c]; positivity
  let M : ℝ → ℝ := fun x => |V x| / c
  have hm : Continuous M := hv.abs.div_const c
  have hmInt : Integrable M := hi.abs.div_const c
  have hBound {s : ℝ} (hs : c ≤ s) (x : ℝ) : |V x| ≤ M x * s := by
    calc
      |V x| = M x * c := (div_mul_cancel₀ _ hc.ne').symm
      _ ≤ M x * s := mul_le_mul_of_nonneg_left hs (div_nonneg (abs_nonneg _) hc.le)
  have hCk : c < k := by dsimp [c]; linarith
  refine frozenExit_tendsto (V := fun _ => V) (k := id) (M := M) ?_
    (frozenKernel_on hk' hv hm hmInt (hBound hCk.le)) (fun _ => tendsto_const_nhds)
    tendsto_id hk'
  filter_upwards [Ioi_mem_nhds hCk] with s hs
  exact frozenKernel_on (hc.trans hs) hv hm hmInt (hBound (le_of_lt hs))

/-- As the spatial taper tends to infinity, the tapered exit coefficients
converge at each fixed positive frequency to the untapered coefficients. -/
theorem frozenExit_untaper {d : ℕ → Taper} (hd : Tendsto (fun n => (d n).D) atTop atTop)
    (i : Multiplet) (hs : validMode i.1 i.2) {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => frozenExit (taperedV (d n).ζ i) k) atTop
      (𝓝 (frozenExit (untaperedV i) k)) := by
  let M : ℝ → ℝ := fun x => |untaperedV i x| / k
  have hc : Continuous (untaperedV i) := continuous_radialV i.1 i.2 hs
  have hm : Continuous M := hc.abs.div_const k
  have hi : Integrable M := (integrable_radialV i.1 i.2 hs).abs.div_const k
  have hEq (x : ℝ) : M x * k = |untaperedV i x| := div_mul_cancel₀ _ hk.ne'
  refine frozenExit_tendsto (M := M)
    (.of_forall fun n => frozenKernel_on hk (taperedV_continuous (d n) i hs) hm hi
      (fun x => (taperedV_abs_le (d n) i x).trans_eq (hEq x).symm))
    (frozenKernel_on hk hc hm hi fun x => (hEq x).symm.le) ?_ tendsto_const_nhds hk
  intro x
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hd.eventually_ge_atTop (2 * radius x)] with n hn
  have hOn : radius x ∈ Ioc (0 : ℝ) ((d n).D/2) :=
    ⟨(by norm_num : (0 : ℝ) < 2).trans (radius_gt x), by linarith⟩
  simp only [taperedV, (d n).fade.2.2.1 _ hOn, one_mul]

end QG.Scalar.Barriers
