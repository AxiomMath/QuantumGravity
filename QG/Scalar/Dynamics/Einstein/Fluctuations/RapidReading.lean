import QG.Scalar.Dynamics.Einstein.Fluctuations.RapidJoint
import QG.Spectral.Continuous

/-! Transfer of an oscillator RMS under rapid norm approximation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Recognition QG.Spectral
open private boundedAdd from QG.Spectral.Continuous

set_option autoImplicit false

/-- Compare the two columns below the cutoff and estimate the actual column above it
using its second shifted power. -/
private theorem rms_compare_second {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {u v : H.E} {a U B K D : ℝ} (hU : 1 ≤ U) (ha : |a| ≤ U) (hNear : ‖u - v‖ ≤ B)
    (hHigh : E.graphBound 2 u K) (hRms : rms E v a D) :
    rms E u a (2 * U * B + D + 2 * U ^ (-1 : ℝ) * K) := by
  let S := Icc (0 : ℝ) (U - 1)
  let g : ℝ → ℂ := fun r => (r - a : ℝ)
  have hS : MeasurableSet S := measurableSet_Icc
  have hg : Measurable g := by unfold g; fun_prop
  have hU₀ := zero_lt_one.trans_le hU
  have hContract {I : Set ℝ} (hI : MeasurableSet I) (w : H.E) : ‖E.P I w‖ ≤ ‖w‖ := by
    rw [← boundedInd E hI, ← one_mul ‖w‖]
    exact (E.bounded (ind I)).le_of_opNorm_le (boundedNorm E (indBB hI) zero_le_one
      (fun r => by by_cases hr : r ∈ I <;> simp [ind, hr])) w
  have hLoSupp : ∀ᵐ r ∂E.law (E.P S (u - v)), r ∈ S := by
    rw [projLaw E hS]
    exact ae_restrict_mem hS
  obtain ⟨wLo, hwLo, hwLoN⟩ := graphOfDomination hg bbOne.1 (graphOne E (E.P S (u - v)))
    (C := 2 * U) (by positivity) (hLoSupp.mono fun r hr => by
      rw [show ‖g r‖ = |r - a| by exact Complex.norm_real _, Pi.one_apply, norm_one, mul_one]
      have hr₀ : 0 ≤ r := hr.1
      have hrU : r ≤ U - 1 := hr.2
      refine (abs_sub _ _).trans ?_
      rw [abs_of_nonneg hr₀]
      linarith only [hrU, ha])
  have hwLoB : ‖wLo‖ ≤ 2 * U * B := hwLoN.trans
    (mul_le_mul_of_nonneg_left ((hContract hS _).trans hNear) (by positivity))
  obtain ⟨z, hz, hzN⟩ := hHigh
  have hTailSupp : ∀ᵐ r ∂E.law (E.P Sᶜ u), r ∈ Sᶜ := by
    rw [projLaw E hS.compl]
    exact ae_restrict_mem hS.compl
  obtain ⟨wHi, hwHi, hwHiN⟩ := graphOfDomination hg (powerMeas 2)
    (projectionGraph hS.compl (powerMeas 2) hz) (C := 2 * U ^ (-1 : ℝ)) (by positivity) (by
      filter_upwards [hTailSupp, positiveAE hE (E.P Sᶜ u)] with r hr hr₀
      have hrU : U - 1 < r := lt_of_not_ge fun hle => hr ⟨hr₀, hle⟩
      rw [show ‖g r‖ = |r - a| by exact Complex.norm_real _, powerSymbol, Complex.norm_real,
        Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (1 + r)), Real.rpow_neg_one]
      calc
        |r - a| ≤ r + |a| := by simpa only [abs_of_nonneg hr₀] using abs_sub r a
        _ ≤ 2 * (1 + r) := by linarith only [ha, hrU]
        _ = 2 * U⁻¹ * (U * (1 + r)) := by
          rw [mul_assoc 2, ← mul_assoc U⁻¹, inv_mul_cancel₀ hU₀.ne', one_mul]
        _ ≤ 2 * U⁻¹ * (1 + r) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (by linarith only [hrU]) (by positivity))
  have hwHiK := hwHiN.trans (mul_le_mul_of_nonneg_left ((hContract hS.compl z).trans hzN) (by positivity))
  obtain ⟨b, hb, hbN⟩ := hRms
  have hbShift : Graph (E.mult g) v (b - a • v) := by
    simpa only [g, sub_eq_add_neg, neg_smul] using (shiftGraph E (-a) v b).mpr hb
  have hbProj := projectionGraph hS hg hbShift
  have hSplit : E.P S u + E.P Sᶜ u = u := by
    have hInd : ind S + ind Sᶜ = (1 : ℝ → ℂ) := by
      funext r
      by_cases hr : r ∈ S <;> simp [ind, hr]
    rw [← boundedInd E hS, ← boundedInd E hS.compl,
      ← boundedAdd E (indBB hS) (indBB hS.compl), hInd, boundedOne]
  have hLo : Graph (E.mult g) (E.P S u) (wLo + E.P S (b - a • v)) := by
    have h := graphMem.mpr ((E.mult g).graph.add_mem (graphMem.mp hwLo) (graphMem.mp hbProj))
    change Graph (E.mult g) (E.P S (u - v) + E.P S v) _ at h
    rwa [map_sub, sub_add_cancel] at h
  let w := wLo + E.P S (b - a • v) + wHi
  have hw : Graph (E.mult g) u w := by
    have h := graphMem.mpr ((E.mult g).graph.add_mem (graphMem.mp hLo) (graphMem.mp hwHi))
    change Graph (E.mult g) (E.P S u + E.P Sᶜ u) w at h
    rwa [hSplit] at h
  have hwRaw : Graph E.operator u (w + a • u) := by
    apply (shiftGraph E (-a) u (w + a • u)).mp
    change Graph (E.mult g) u ((w + a • u) + (-a) • u)
    rwa [neg_smul, ← sub_eq_add_neg, add_sub_cancel_right]
  refine ⟨w + a • u, hwRaw, ?_⟩
  rw [add_sub_cancel_right]
  unfold w
  exact (norm_add_le _ _).trans_lt (add_lt_add_of_lt_of_le
    ((norm_add_le _ _).trans_lt (add_lt_add_of_le_of_lt hwLoB ((hContract hS _).trans_lt hbN))) hwHiK)

/-- An RMS estimate at scale `L` transfers across rapidly vanishing norm differences
when the actual column has a polynomial bound at the second shifted power. -/
theorem rms_of_rapid {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    {L a : ℕ → ℝ} {u v : ℕ → H.E} (hL : Tendsto L atTop atTop) (hPoly : PolynomialColumn E L u)
    (hNear : ∀ p > (0 : ℝ), ∀ᶠ n in atTop, ‖u n - v n‖ ≤ L n ^ (-p))
    (hA : ∃ C : ℝ, ∀ᶠ n in atTop, |a n| ≤ C)
    (hRms : ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, rms E (v n) (L n * a n) (L n * ε)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, rms E (u n) (L n * a n) (L n * ε) := by
  intro ε hε
  obtain ⟨C, hA⟩ := hA
  obtain ⟨β, hPoly⟩ := hPoly 2
  let q := max 1 β
  have hq : 1 ≤ q := le_max_left _ _
  have hDecay : Tendsto (fun n => 4 * L n ^ (-1 : ℝ)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      ((tendsto_rpow_neg_atTop zero_lt_one).comp hL).const_mul (4 : ℝ)
  have hSmall : ∀ᶠ n in atTop, 4 * L n ^ (-1 : ℝ) < ε / 2 :=
    hDecay.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hL.eventually_ge_atTop (max 1 C), hA, hPoly,
    hNear (q + 2) (by linarith only [hq]), hRms (ε / 2) (half_pos hε), hSmall]
    with n hLn ha hPoly hNear hRms hSmall
  have hL₁ : 1 ≤ L n := (le_max_left _ _).trans hLn
  have hLp := zero_lt_one.trans_le hL₁
  let U := L n ^ (q + 1)
  have hU : 1 ≤ U := Real.one_le_rpow hL₁ (by linarith only [hq])
  have hCentre : |L n * a n| ≤ U := calc
    _ = L n * |a n| := by rw [abs_mul, abs_of_nonneg hLp.le]
    _ ≤ L n * L n := mul_le_mul_of_nonneg_left (ha.trans ((le_max_right _ _).trans hLn)) hLp.le
    _ = L n ^ (2 : ℝ) := by rw [Real.rpow_two, pow_two]
    _ ≤ U := Real.rpow_le_rpow_of_exponent_le hL₁ (by linarith only [hq])
  have hHigh : E.graphBound 2 (u n) (L n ^ q) := by
    obtain ⟨y, hy, hyN⟩ := hPoly
    exact ⟨y, hy, hyN.trans (Real.rpow_le_rpow_of_exponent_le hL₁ (le_max_right 1 β))⟩
  obtain ⟨w, hw, hwN⟩ := rms_compare_second E hE hU hCentre hNear hHigh hRms
  refine ⟨w, hw, hwN.trans_le ?_⟩
  have hLeft : 2 * U * L n ^ (-(q + 2)) = 2 * L n ^ (-1 : ℝ) := by
    rw [mul_assoc, show U = L n ^ (q + 1) from rfl, ← Real.rpow_add hLp,
      show q + 1 + -(q + 2) = -1 by ring]
  have hRight : 2 * U ^ (-1 : ℝ) * L n ^ q = 2 * L n ^ (-1 : ℝ) := by
    rw [mul_assoc, show U = L n ^ (q + 1) from rfl, ← Real.rpow_mul hLp.le, ← Real.rpow_add hLp,
      show (q + 1) * (-1) + q = -1 by ring]
  rw [hLeft, hRight]
  linarith only [hSmall, mul_le_mul_of_nonneg_right hL₁ (half_pos hε).le]

end QG.Scalar.Dynamics.Einstein
