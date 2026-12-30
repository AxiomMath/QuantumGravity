import QG.Scalar.Geometry.CalibrationNative.RegisteredSelectedFreePower
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

/-! The outer spectral windows propagate the corrected row series from order three to two. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Classical

namespace QG.Scalar.Geometry

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral QG.Scalar.Fields
open Canonical.BH (Windows)
open private chiBB fit_norm_le scale_pos mass_pos
  from QG.Scalar.Fields.Energy.Traces.CorrectedSeries
open private chi_high wide_high from QG.Scalar.Geometry.CalibrationNative.CorrectedOperatorSeries
open private schedule_sq_partial from QG.Scalar.Fields.Occupation.LocalizerSum
open private boundedNormSq boundedSmul from QG.Spectral.Continuous
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow

variable {H : Hilbert} {c : Constants} {x : Realized c} {s : Schedule} {J : ℝ}
  {b : Guard.Cut x s J}

private theorem spectralWindow_square_sum (E : Spectrum H)
    (f : ℕ → ℝ → ℂ) (hf : ∀ j, IsBoundedBorel (f j)) {B : ℝ}
    (hB : ∀ I : Finset ℕ, ∀ e, ∑ j ∈ I, ‖f j e‖ ^ 2 ≤ B)
    (v : H.E) (I : Finset ℕ) :
    ∑ j ∈ I, ‖E.bounded (f j) v‖ ^ 2 ≤ B * ‖v‖ ^ 2 := by
  let : IsFiniteMeasure (E.law v) := E.finite v
  have hi (j : ℕ) : Integrable (fun e => ‖f j e‖ ^ 2) (E.law v) :=
    (E.domain _ (hf j).1 v).mp (graphBounded E (hf j) v).choose
  simp_rw [boundedNormSq E (hf _)]
  rw [← integral_finsetSum I (fun j _ => hi j)]
  have h := integral_mono (integrable_finsetSum I fun j _ => hi j)
    (integrable_const B) (hB I)
  rwa [integral_const, smul_eq_mul, lawMass E v, mul_comm] at h

private theorem adjoint_window_sum_sq (F : ℕ → Op H) (g : ℕ → H.E)
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ v I, ∑ j ∈ I, ‖F j v‖ ^ 2 ≤ B * ‖v‖ ^ 2) (I : Finset ℕ) :
    ‖∑ j ∈ I, (F j).adjoint (g j)‖ ^ 2 ≤ B * ∑ j ∈ I, ‖g j‖ ^ 2 := by
  let w := ∑ j ∈ I, (F j).adjoint (g j)
  have h1 : ‖w‖ ^ 2 ≤ ∑ j ∈ I, ‖F j w‖ * ‖g j‖ := by
    calc
      _ = ‖⟪w, w⟫_ℂ‖ := by rw [inner_self_eq_norm_sq_to_K]; simp
      _ = ‖∑ j ∈ I, ⟪F j w, g j⟫_ℂ‖ := by
        congr 1
        change ⟪w, (∑ j ∈ I, (F j).adjoint (g j))⟫_ℂ = _
        simp only [inner_sum, ContinuousLinearMap.adjoint_inner_right]
      _ ≤ _ := norm_sum_le_of_le _ fun j _ => norm_inner_le_norm _ _
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt I (fun j => ‖F j w‖) (fun j => ‖g j‖)
  have h3 : Real.sqrt (∑ j ∈ I, ‖F j w‖ ^ 2) ≤ Real.sqrt B * ‖w‖ := by
    have h := Real.sqrt_le_sqrt (hF w I)
    rwa [Real.sqrt_mul hB, Real.sqrt_sq (norm_nonneg _)] at h
  have h4 := (h1.trans h2).trans (mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg _))
  have hSum := Finset.sum_nonneg (s := I) fun j _ => sq_nonneg ‖g j‖
  by_cases hw : ‖w‖ = 0
  · change ‖w‖ ^ 2 ≤ _
    rw [hw, zero_pow (by decide : 2 ≠ 0)]
    exact mul_nonneg hB hSum
  · have hw' := lt_of_le_of_ne (norm_nonneg w) (Ne.symm hw)
    have h5 : ‖w‖ ≤ Real.sqrt B * Real.sqrt (∑ j ∈ I, ‖g j‖ ^ 2) := by
      apply le_of_mul_le_mul_left _ hw'
      nlinarith only [h4]
    have h6 := pow_le_pow_left₀ (norm_nonneg _) h5 2
    rwa [mul_pow, Real.sq_sqrt hB, Real.sq_sqrt hSum] at h6

private theorem adjoint_window_series (F : ℕ → Op H) (g : ℕ → H.E)
    {B : ℝ} (hB : 0 ≤ B)
    (hF : ∀ v I, ∑ j ∈ I, ‖F j v‖ ^ 2 ≤ B * ‖v‖ ^ 2)
    (hg : Summable fun j => ‖g j‖ ^ 2) :
    Summable (fun j => (F j).adjoint (g j)) ∧
      ‖∑' j, (F j).adjoint (g j)‖ ^ 2 ≤ B * ∑' j, ‖g j‖ ^ 2 := by
  have hNorm := adjoint_window_sum_sq F g hB hF
  have hs : Summable (fun j => (F j).adjoint (g j)) := by
    apply summable_iff_vanishing_norm.mpr
    intro ε hε
    obtain ⟨u, hu⟩ := summable_iff_vanishing_norm.mp (hg.mul_left B) (ε ^ 2) (by positivity)
    refine ⟨u, fun t ht => (sq_lt_sq₀ (norm_nonneg _) hε.le).mp
      ((hNorm t).trans_lt ?_)⟩
    rw [Finset.mul_sum]
    exact (le_abs_self _).trans_lt (hu t ht)
  refine ⟨hs, ?_⟩
  apply le_of_tendsto (hs.hasSum.norm.pow 2)
  exact .of_forall fun I =>
    (hNorm I).trans (mul_le_mul_of_nonneg_left (hg.sum_le_tsum I (fun j _ => sq_nonneg _)) hB)

private theorem bounded_family_of_window_bound
    {f g : ℕ → ℝ → ℂ} (hf : ∀ j, IsBoundedBorel (f j)) {A B : ℝ}
    (hA : 0 ≤ A) (hG : ∀ j e, ‖g j e‖ ≤ A * ‖f j e‖)
    (hg : ∀ j, Measurable (g j))
    (hB : ∀ I : Finset ℕ, ∀ e, ∑ j ∈ I, ‖f j e‖ ^ 2 ≤ B) :
    (∀ j, IsBoundedBorel (g j)) ∧
      (∀ I : Finset ℕ, ∀ e, ∑ j ∈ I, ‖g j e‖ ^ 2 ≤ A ^ 2 * B) := by
  refine ⟨fun j => ?_, fun I e => ?_⟩
  · obtain ⟨_, K, hK⟩ := hf j
    exact ⟨hg j, A * K, fun e => (hG j e).trans (mul_le_mul_of_nonneg_left (hK e) hA)⟩
  · calc
      _ ≤ ∑ j ∈ I, A ^ 2 * ‖f j e‖ ^ 2 := by
        exact Finset.sum_le_sum fun j _ =>
          (pow_le_pow_left₀ (norm_nonneg _) (hG j e) 2).trans_eq (mul_pow ..)
      _ = A ^ 2 * ∑ j ∈ I, ‖f j e‖ ^ 2 := (Finset.mul_sum ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (hB I e) (sq_nonneg A)

private theorem bounded_real_adj (E : Spectrum H) (f : ℝ → ℂ)
    (hf : IsBoundedBorel f) (hReal : ∀ e, star (f e) = f e) :
    (E.bounded f).adjoint = E.bounded f := by
  rw [boundedAdj E hf, show star f = f from funext hReal]

/-- Spectrally supported rows with a square partition lose one shifted ordinary energy order. Reweighted outputs are summed via the adjoints of the same
windows. -/
theorem dyadicSandwich_shiftedPower (E : Spectrum H) (m : ℕ) (f : ℕ → ℝ → ℂ)
    (hf : ∀ j, IsBoundedBorel (f j)) (hReal : ∀ j e, star (f j e) = f j e)
    {a A B K : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hBand : ∀ j e, f j e ≠ 0 → a * r j ≤ e ∧ e ≤ A * r j)
    (hOverlap : ∀ I : Finset ℕ, ∀ e, ∑ j ∈ I, ‖f j e‖ ^ 2 ≤ B)
    (D : ℕ → Op H) (hD : ∀ j, ‖D j‖ ≤ K)
    {v w : H.E} (hw : Graph (E.power (↑(m + 1 : ℕ))) v w) :
    ∃ z : ℕ → H.E, Summable z ∧
      (∀ j, Graph (E.power m) (r j • (E.bounded (f j)) ((D j) (E.bounded (f j) v))) (z j)) ∧
      ‖∑' j, z j‖ ≤ (1 + A)^m * a⁻¹^(m + 1) * B * K * ‖w‖ := by
  let p (j : ℕ) (e : ℝ) := (((1 + e) / r j : ℝ)^m : ℂ) * f j e
  let q (j : ℕ) (e : ℝ) := ((r j / (1 + max e 0) : ℝ)^(m + 1) : ℂ) * f j e
  have hr (j : ℕ) : 1 ≤ r j := by unfold r; exact one_le_pow₀ (by norm_num)
  have hpN (j : ℕ) (e : ℝ) : ‖p j e‖ ≤ (1 + A)^m * ‖f j e‖ := by
    by_cases he : f j e = 0
    · simp [p, he]
    have hb := hBand j e he
    have he₀ := (mul_nonneg ha.le (scale_pos j).le).trans hb.1
    have hb' : (1 + e) / r j ≤ 1 + A := (div_le_iff₀ (scale_pos j)).mpr (by
      rw [add_mul, one_mul]
      exact add_le_add (hr j) hb.2)
    have hbase : 0 ≤ (1 + e) / r j := div_nonneg (by positivity) (scale_pos j).le
    simp only [p, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hbase]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hbase hb' _) (norm_nonneg _)
  have hqN (j : ℕ) (e : ℝ) : ‖q j e‖ ≤ a⁻¹^(m + 1) * ‖f j e‖ := by
    by_cases he : f j e = 0
    · simp [q, he]
    have hb := hBand j e he
    have he₀ := (mul_nonneg ha.le (scale_pos j).le).trans hb.1
    have hden : 0 < 1 + max e 0 := by positivity
    have hb' : r j / (1 + max e 0) ≤ a⁻¹ := by
      rw [div_le_iff₀ hden, ← div_eq_inv_mul, le_div_iff₀ ha, max_eq_left he₀, mul_comm]
      linarith [hb.1]
    simp only [q, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (div_nonneg (scale_pos j).le hden.le)]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (div_nonneg (scale_pos j).le hden.le) hb' _) (norm_nonneg _)
  obtain ⟨hp, hpB⟩ := bounded_family_of_window_bound hf (pow_nonneg (by positivity : 0 ≤ 1+A) m) hpN
    (fun j => (show Measurable (fun e : ℝ => (((1 + e) / r j : ℝ)^m : ℂ)) from by fun_prop).mul
      (hf j).1) hOverlap
  obtain ⟨hq, hqB⟩ := bounded_family_of_window_bound hf (by positivity : 0 ≤ a⁻¹^(m + 1)) hqN
    (fun j => (show Measurable (fun e : ℝ => ((r j / (1 + max e 0) : ℝ)^(m + 1) : ℂ)) from by fun_prop).mul
      (hf j).1) hOverlap
  have hpReal (j : ℕ) (e : ℝ) : star (p j e) = p j e := by
    simp only [p, star_mul, star_pow, Complex.star_def, Complex.conj_ofReal]
    rw [show (starRingEnd ℂ) (f j e) = f j e from hReal j e, mul_comm]
  let u (j : ℕ) := D j (E.bounded (q j) w)
  let z (j : ℕ) := E.bounded (p j) (u j)
  have hu (I : Finset ℕ) :
      ∑ j ∈ I, ‖u j‖ ^ 2 ≤ K ^ 2 * ((a⁻¹^(m + 1)) ^ 2 * B * ‖w‖ ^ 2) := by
    calc
      _ ≤ ∑ j ∈ I, K ^ 2 * ‖E.bounded (q j) w‖ ^ 2 := by
        apply Finset.sum_le_sum
        intro j _
        rw [← mul_pow]
        exact pow_le_pow_left₀ (norm_nonneg _) ((D j).le_of_opNorm_le (hD j) _) 2
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (spectralWindow_square_sum E q hq hqB w I) (sq_nonneg _)
  have hAdj (j : ℕ) : (E.bounded (p j)).adjoint (u j) = z j := by
    rw [bounded_real_adj E (p j) (hp j) (hpReal j)]
  rcases adjoint_window_series (fun j => E.bounded (p j)) u (by positivity)
    (fun v I => spectralWindow_square_sum E p hp hpB v I)
    (summable_of_sum_le (fun j => sq_nonneg ‖u j‖) hu) with ⟨hzSum, hzSq⟩
  simp_rw [hAdj] at hzSum hzSq
  refine ⟨z, hzSum, fun j => ?_, ?_⟩
  · have hQ := boundedAfterGraph (powerMeas (↑(m + 1 : ℕ))) (hq j) hw
    have hQSym : q j * powerSymbol (↑(m + 1 : ℕ)) = ((r j : ℂ)^(m + 1)) • f j := by
      funext e
      by_cases he : f j e = 0
      · simp [q, he]
      have he₀ := (mul_nonneg ha.le (scale_pos j).le).trans (hBand j e he).1
      simp only [q, max_eq_left he₀, powerSymbol, Real.rpow_natCast, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      have hDen : (1 : ℂ) + (e : ℂ) ≠ 0 := by
        exact_mod_cast (show (1 : ℝ) + e ≠ 0 by positivity)
      rw [mul_right_comm, ← mul_pow, div_mul_cancel₀ _ hDen]
    rw [hQSym] at hQ
    have hQv := graphUnique hQ (graphSmul (hf j).1 (graphBounded E (hf j) v) ((r j : ℂ)^(m + 1)))
    have hPSym : powerSymbol m * f j = ((r j : ℂ)^m) • p j := by
      funext e
      simp only [p, powerSymbol, Real.rpow_natCast, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      have hR : (r j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (scale_pos j).ne'
      rw [← mul_assoc, ← mul_pow, mul_comm (r j : ℂ), div_mul_cancel₀ _ hR]
    let y := D j (E.bounded (f j) v)
    have hP : Graph (E.power m) (E.bounded (f j) y)
        (((r j : ℂ)^m) • E.bounded (p j) y) := by
      change Graph (E.mult (powerSymbol m)) _ _
      rw [graphProduct (hf j).1 (powerMeas m) (graphBounded E (hf j) y), hPSym]
      exact graphSmul (hp j).1 (graphBounded E (hp j) y) _
    have hh := graphMem.mpr ((E.power m).graph.smul_mem (r j : ℂ) (graphMem.mp hP))
    have hz : z j = (r j : ℂ)^(m + 1) • E.bounded (p j) y := by
      change E.bounded (p j) (D j (E.bounded (q j) w)) = _
      rw [hQv, map_smul, map_smul]
    rw [hz]
    change Graph (E.power m) ((r j : ℂ) • E.bounded (f j) y) _
    simpa only [smul_smul, ← pow_succ'] using hh
  · refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp (hzSq.trans ?_)
    calc
      _ ≤ ((1 + A)^m)^2 * B * (K ^ 2 * ((a⁻¹^(m + 1)) ^ 2 * B * ‖w‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left (Real.tsum_le_of_sum_le (fun j => sq_nonneg ‖u j‖) hu) (by positivity)
      _ = _ := by ring


/-- The order-three to order-two instance on the same spectral windows. -/
theorem dyadicSandwich_shiftedSquare (E : Spectrum H) (f : ℕ → ℝ → ℂ)
    (hf : ∀ j, IsBoundedBorel (f j)) (hReal : ∀ j e, star (f j e) = f j e)
    {a A B K : ℝ} (ha : 0 < a) (hA : 0 ≤ A) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (hBand : ∀ j e, f j e ≠ 0 → a * r j ≤ e ∧ e ≤ A * r j)
    (hOverlap : ∀ I : Finset ℕ, ∀ e, ∑ j ∈ I, ‖f j e‖ ^ 2 ≤ B)
    (D : ℕ → Op H) (hD : ∀ j, ‖D j‖ ≤ K)
    {v w : H.E} (hw : Graph (E.power 3) v w) :
    ∃ z : ℕ → H.E, Summable z ∧
      (∀ j, Graph (E.power 2) (r j • (E.bounded (f j)) ((D j) (E.bounded (f j) v))) (z j)) ∧
      ‖∑' j, z j‖ ≤ (1 + A)^2 * a⁻¹^3 * B * K * ‖w‖ :=
  dyadicSandwich_shiftedPower E 2 f hf hReal ha hA hB hK hBand hOverlap D hD hw

end QG.Scalar.Geometry
