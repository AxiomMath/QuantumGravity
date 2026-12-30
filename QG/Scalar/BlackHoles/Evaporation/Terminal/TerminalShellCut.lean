import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOuterPolar
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth physical shell localization of the common terminal array. -/

noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology
open QG.ScalarModel (Angle Space3)
open QG.ScalarModel.BH (Wave)

namespace QG.Scalar.Evaporation.TerminalShellCut

open TerminalInnerLocalization (innerBall)
open TerminalOuterLocalization (outerRegion)
open TerminalRadialPacketTail (detectorInterval derivativeL1)
open TerminalRadialWindow (Taper)

private def innerBump : ContDiffBump (0 : Space3) :=
  ⟨3 / 2, 2, by norm_num, by norm_num⟩

private def outerBump : ContDiffBump (0 : Space3) :=
  ⟨1, 3 / 2, by norm_num, by norm_num⟩

/-- The support is within the receiver shell and the plateau contains the
complement of the checked inner and exterior error regions. -/
def shellCut (C R : ℝ) (x : Space3) : ℝ :=
  (1 - innerBump ((R ^ 2)⁻¹ • x)) * outerBump (((C + 2) * R ^ 3)⁻¹ • x)

theorem shellCut_smooth (C R : ℝ) : ContDiff ℝ ∞ (shellCut C R) := by
  unfold shellCut
  exact (contDiff_const.sub (innerBump.contDiff.comp (by fun_prop))).mul
    (outerBump.contDiff.comp (by fun_prop))

theorem shellCut_mem_Icc (C R : ℝ) (x : Space3) : shellCut C R x ∈ Icc (0 : ℝ) 1 := by
  change (1 - innerBump ((R ^ 2)⁻¹ • x)) * outerBump (((C + 2) * R ^ 3)⁻¹ • x) ∈ Icc _ _
  have hi : 0 ≤ 1 - innerBump ((R ^ 2)⁻¹ • x) := sub_nonneg.mpr innerBump.le_one
  have hi₁ : 1 - innerBump ((R ^ 2)⁻¹ • x) ≤ 1 := sub_le_self _ innerBump.nonneg
  exact ⟨mul_nonneg hi outerBump.nonneg,
    (mul_le_mul hi₁ outerBump.le_one outerBump.nonneg zero_le_one).trans_eq (by norm_num)⟩

private theorem norm_rescale {a : ℝ} (ha : 0 < a) (x : Space3) :
    ‖a⁻¹ • x‖ = ‖x‖ / a := by
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ha.le), div_eq_mul_inv, mul_comm]

/-- The inner plateau leaves the entire complement of the larger checked
ball untouched, and the outer plateau ends at the checked exterior radius. -/
theorem shellCut_one {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) {x : Space3}
    (hi : x ∉ innerBall R) (ho : x ∉ outerRegion C R) : shellCut C R x = 1 := by
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have hs : 0 < (C + 2) * R ^ 3 := by positivity
  have hin : innerBump ((R ^ 2)⁻¹ • x) = 0 := by
    apply innerBump.zero_of_le_dist
    rw [dist_zero_right, norm_rescale (pow_pos hRp _), le_div_iff₀ (pow_pos hRp _)]
    have hx : 2 * R ^ 2 ≤ ‖x‖ := le_of_lt (by simpa [innerBall, dist_zero_right] using hi)
    exact hx
  have hout : outerBump (((C + 2) * R ^ 3)⁻¹ • x) = 1 := by
    apply outerBump.one_of_mem_closedBall
    rw [mem_closedBall, dist_zero_right, norm_rescale hs, div_le_iff₀ hs]
    simpa [outerBump] using (show ‖x‖ ≤ (C + 2) * R ^ 3 from le_of_not_gt ho)
  simp only [shellCut, hin, hout, sub_zero, mul_one]

private theorem shellCut_closed_support {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) :
    tsupport (shellCut C R) ⊆
      {x | (3 / 2 : ℝ) * R ^ 2 ≤ ‖x‖} ∩
        closedBall 0 ((3 / 2 : ℝ) * ((C + 2) * R ^ 3)) := by
  apply closure_minimal _ ((isClosed_le continuous_const continuous_norm).inter isClosed_closedBall)
  intro x hx
  have hRp : 0 < R := zero_lt_one.trans_le hR
  have ho : 0 < (C + 2) * R ^ 3 := by positivity
  have hzero_i (h : ‖x‖ ≤ (3 / 2 : ℝ) * R ^ 2) : innerBump ((R ^ 2)⁻¹ • x) = 1 := by
    apply innerBump.one_of_mem_closedBall
    rwa [mem_closedBall, dist_zero_right, norm_rescale (pow_pos hRp _), div_le_iff₀ (pow_pos hRp _)]
  have hzero_o (h : (3 / 2 : ℝ) * ((C + 2) * R ^ 3) ≤ ‖x‖) :
      outerBump (((C + 2) * R ^ 3)⁻¹ • x) = 0 := by
    apply outerBump.zero_of_le_dist
    rwa [dist_zero_right, norm_rescale ho, le_div_iff₀ ho]
  constructor
  · change (3 / 2 : ℝ) * R ^ 2 ≤ ‖x‖
    exact le_of_not_gt fun h => hx (by rw [shellCut, hzero_i h.le, sub_self, zero_mul])
  · rw [mem_closedBall, dist_zero_right]
    exact le_of_not_gt fun h => hx (by rw [shellCut, hzero_o h.le, mul_zero])

theorem shellCut_compact {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) :
    HasCompactSupport (shellCut C R) :=
  (isCompact_closedBall (0 : Space3) _).of_isClosed_subset isClosed_closure
    ((shellCut_closed_support hC hR).trans inter_subset_right)

/-- The cutoff is strictly supported in the specified physical receiver
shell, with room at each boundary. -/
theorem shellCut_support {C C' R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R)
    (hC' : 2 * C + 4 < C') :
    tsupport (shellCut C R) ⊆ {x | R ^ 2 < ‖x‖ ∧ ‖x‖ < C' * R ^ 3} := by
  intro x hx
  obtain ⟨hi, ho⟩ := shellCut_closed_support hC hR hx
  have hRp := zero_lt_one.trans_le hR
  have hi' : R ^ 2 < (3 / 2 : ℝ) * R ^ 2 := by nlinarith [pow_pos hRp 2]
  have ho' : (3 / 2 : ℝ) * (C + 2) < C' := by linarith
  have ho'' : ‖x‖ ≤ (3 / 2 : ℝ) * ((C + 2) * R ^ 3) := by simpa [dist_zero_right] using ho
  exact ⟨hi'.trans_le hi, ho''.trans_lt (by rw [← mul_assoc]; exact mul_lt_mul_of_pos_right ho' (pow_pos hRp _))⟩

/-- Physical compact approximation and its omitted part. -/
def cutWave {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C R : ℝ) (f : Space3 → F) (x : Space3) : F :=
  shellCut C R x • f x

def omittedWave {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C R : ℝ) (f : Space3 → F) (x : Space3) : F :=
  (1 - shellCut C R x) • f x

theorem omittedWave_eq_sub {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C R : ℝ) (f : Space3 → F) :
    omittedWave C R f = fun x => f x - cutWave C R f x := by
  funext x
  rw [omittedWave, cutWave, sub_smul, one_smul]

theorem cutWave_support {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C R : ℝ) (f : Space3 → F) : tsupport (cutWave C R f) ⊆ tsupport (shellCut C R) :=
  tsupport_smul_subset_left (shellCut C R) f

theorem cutWave_compact {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) (f : Space3 → F) :
    HasCompactSupport (cutWave C R f) :=
  (shellCut_compact hC hR).of_isClosed_subset isClosed_closure (cutWave_support C R f)

theorem omittedWave_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C R : ℝ) (f : Space3 → F) (x : Space3) :
    ‖omittedWave C R f x‖ ≤ ‖f x‖ := by
  rw [omittedWave, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (shellCut_mem_Icc C R x).2)]
  exact mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (shellCut_mem_Icc C R x).1)

private theorem outerRegion_measurable (C R : ℝ) : MeasurableSet (outerRegion C R) :=
  measurableSet_lt measurable_const measurable_norm

/-- Both the Lebesgue (L^1) cost and the squared (L^2) cost of the
omitted wave are bounded by the actual inner and exterior losses. -/
theorem omittedWave_integral_pow_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {C R : ℝ} (hC : 0 ≤ C) (hR : 1 ≤ R) {f : Space3 → F} (hf : StronglyMeasurable f)
    {p : ℕ} (hp : p ≠ 0)
    (hi : IntegrableOn (fun x => ‖f x‖ ^ p) (innerBall R))
    (ho : IntegrableOn (fun x => ‖f x‖ ^ p) (outerRegion C R)) :
    Integrable (fun x => ‖omittedWave C R f x‖ ^ p) ∧
    (∫ x, ‖omittedWave C R f x‖ ^ p) ≤
      (∫ x in innerBall R, ‖f x‖ ^ p) + (∫ x in outerRegion C R, ‖f x‖ ^ p) := by
  let I := innerBall R
  let O := outerRegion C R
  let H := fun x : Space3 => ‖f x‖ ^ p
  let G := fun x : Space3 => I.indicator H x + O.indicator H x
  have hI : MeasurableSet I := measurableSet_closedBall
  have hO : MeasurableSet O := outerRegion_measurable C R
  have hGI : Integrable (I.indicator H) := hi.integrable_indicator hI
  have hGO : Integrable (O.indicator H) := ho.integrable_indicator hO
  have hmajor : Integrable G := hGI.add hGO
  have hpoint (x : Space3) : ‖omittedWave C R f x‖ ^ p ≤ G x := by
    have hle := pow_le_pow_left₀ (norm_nonneg _) (omittedWave_le C R f x) p
    by_cases hx : x ∈ I
    · change _ ≤ I.indicator H x + O.indicator H x
      rw [indicator_of_mem hx]
      exact hle.trans (le_add_of_nonneg_right (indicator_nonneg
        (fun _ _ => pow_nonneg (norm_nonneg _) p) x))
    · by_cases hy : x ∈ O
      · exact hle.trans_eq (by simp [G, H, hx, hy])
      · have hz := shellCut_one hC hR hx hy
        simp [omittedWave, hz, G, hx, hy, zero_pow hp]
  have hform : StronglyMeasurable (omittedWave C R f) :=
    ((continuous_const.sub (shellCut_smooth C R).continuous).stronglyMeasurable).smul hf
  have hint : Integrable (fun x => ‖omittedWave C R f x‖ ^ p) := by
    refine hmajor.mono' (hform.norm.pow p).aestronglyMeasurable (.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (pow_nonneg (norm_nonneg _) p)]
    exact hpoint x
  refine ⟨hint, (integral_mono hint hmajor hpoint).trans_eq ?_⟩
  change (∫ x, I.indicator H x + O.indicator H x) = _
  rw [integral_add hGI hGO, integral_indicator hI, integral_indicator hO]

/-- A spatial family with rapid losses on the two cutoff regions has rapid
loss under the compact cutoff, uniformly over the retained flight window. -/
theorem omittedWave_pow_rapid_of_tails {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (C : ℝ) (hC : 0 ≤ C) (f : ℝ → ℝ → Space3 → F) {p : ℕ} (hp : p ≠ 0)
    (hf : ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R, StronglyMeasurable (f R d))
    (hi : ∀ L : ℝ, ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖f R d x‖ ^ p) (innerBall R) ∧
      (∫ x in innerBall R, ‖f R d x‖ ^ p) ≤ M * R ^ (-L))
    (ho : ∀ L : ℝ, ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖f R d x‖ ^ p) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖f R d x‖ ^ p) ≤ M * R ^ (-L)) (L : ℝ) :
    ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      Integrable (fun x => ‖omittedWave C R (f R d) x‖ ^ p) ∧
      (∫ x, ‖omittedWave C R (f R d) x‖ ^ p) ≤ M * R ^ (-L) := by
  obtain ⟨Mi, hMi, hi⟩ := hi L
  obtain ⟨Mo, hMo, ho⟩ := ho L
  refine ⟨Mi + Mo, add_nonneg hMi hMo, fun R hR d hd => ?_⟩
  obtain ⟨hiInt, hiBound⟩ := hi R hR d hd
  obtain ⟨hoInt, hoBound⟩ := ho R hR d hd
  obtain ⟨hInt, hBound⟩ := omittedWave_integral_pow_le hC (by linarith) (hf R hR d hd) hp hiInt hoInt
  exact ⟨hInt, hBound.trans ((add_le_add hiBound hoBound).trans_eq (add_mul ..).symm)⟩

/-- A uniform pointwise bound gives the inner Lebesgue `L¹` loss. -/
theorem innerBall_l1_le {F : Type*} [NormedAddCommGroup F] {f : Space3 → F}
    (hf : StronglyMeasurable f) {R M : ℝ} (hbound : ∀ x ∈ innerBall R, ‖f x‖ ≤ M) :
    IntegrableOn (fun x => ‖f x‖) (innerBall R) ∧
    (∫ x in innerBall R, ‖f x‖) ≤ M * ((32 * Real.pi / 3) * R ^ (6 : ℝ)) := by
  have hs : MeasurableSet (innerBall R) := measurableSet_closedBall
  have hfinite : (volume : Measure Space3) (innerBall R) < ⊤ :=
    (isCompact_closedBall (0 : Space3) (2 * R ^ 2)).measure_lt_top
  have hmajor : IntegrableOn (fun _ : Space3 => M) (innerBall R) := integrableOn_const hfinite.ne
  have hi : IntegrableOn (fun x => ‖f x‖) (innerBall R) := by
    refine hmajor.mono' hf.norm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hs] with x hx
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact hbound x hx
  refine ⟨hi, (setIntegral_mono_on hi hmajor hs hbound).trans_eq ?_⟩
  rw [setIntegral_const, smul_eq_mul, TerminalInnerLocalization.innerBall_volume_real, mul_comm]

/-- An inverse spatial power of order greater than three bounds the exterior
Lebesgue `L¹` loss. The square root reduces its radial integral to the checked
squared-tail formula. -/
theorem exterior_l1_le {f : Space3 → ℂ} (hf : Continuous f) {a M p : ℝ}
    (ha : 0 < a) (hM : 0 ≤ M) (hp : 3 < p)
    (hpoint : ∀ x, a < ‖x‖ → ‖f x‖ ≤ M * ‖x‖ ^ (-p)) :
    IntegrableOn (fun x => ‖f x‖) {x | a < ‖x‖} ∧
    (∫ x in {x : Space3 | a < ‖x‖}, ‖f x‖) ≤
      M * (4 * Real.pi * (a ^ (3 - p) / (p - 3))) := by
  let g : Space3 → ℂ := fun x => (Real.sqrt ‖f x‖ : ℂ)
  have hg : Continuous g := Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp hf.norm)
  have heq : (fun x => ‖g x‖ ^ 2) = fun x => ‖f x‖ := by
    funext x
    simp [g, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (norm_nonneg _)]
  have hroot (x : Space3) (hx : a < ‖x‖) : ‖g x‖ ≤ Real.sqrt M * ‖x‖ ^ (-(p / 2)) := by
    rw [show ‖g x‖ = Real.sqrt ‖f x‖ by simp [g, abs_of_nonneg (Real.sqrt_nonneg _)]]
    refine (Real.sqrt_le_sqrt (hpoint x hx)).trans_eq ?_
    rw [Real.sqrt_mul hM]
    congr 1
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (norm_nonneg _)]
    ring
  obtain ⟨hi, hb⟩ := TerminalOuterLocalization.exterior_sq_le hg ha
    (by linarith : 3 / 2 < p / 2) hroot
  rw [heq] at hi hb
  rw [Real.sq_sqrt hM, show 3 - 2 * (p / 2) = 3 - p by ring,
    show 2 * (p / 2) - 3 = p - 3 by ring] at hb
  exact ⟨hi, hb⟩

open TerminalOuterLocalization (cartesianSymbol positionWave direction transportedSymbol)
open TerminalInnerLocalization (radialSymbol)

/-- The checked directional integration by parts yields the exterior `L¹`
tail with the original three-dimensional measure and a loss of nine powers
of the scale from radial volume. -/
theorem positionWave_outer_l1_rapid (A : ℝ → Space3 → ℂ) (C K rate : ℝ)
    (hC : 0 ≤ C) (hrate : rate < 3)
    (hregular : ∀ R, 1 ≤ R → ContDiff ℝ ∞ (A R) ∧ HasCompactSupport (A R) ∧
      (0 : Space3) ∉ tsupport (A R))
    (hbudget : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R,
        (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖) (A R) j k‖) ≤
          D * R ^ (K + rate * (j : ℝ))) (L : ℝ) :
    ∃ M ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖positionWave (A R) d x‖) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖positionWave (A R) d x‖) ≤ M * R ^ (-L) := by
  have hgap : 0 < 3 - rate := by linarith
  obtain ⟨j, hj⟩ := exists_nat_gt (max 3 ((K + 9 + L) / (3 - rate)))
  have hj' : (3 : ℝ) < j := (le_max_left _ _).trans_lt hj
  have hj₀ : 2 ≤ j := by exact_mod_cast (show (2 : ℝ) ≤ j by linarith)
  have horder := (div_lt_iff₀ hgap).mp
    ((le_max_right 3 ((K + 9 + L) / (3 - rate))).trans_lt hj)
  have hexp : K + 9 - (3 - rate) * (j : ℝ) ≤ -L := by linarith
  obtain ⟨D, hD, hB⟩ := hbudget j hj₀
  let Q := (2 * Real.pi) ^ (-3 / 2 : ℝ) * D
  let W := 4 * Real.pi * ((C + 2) ^ (3 - (j : ℝ)) / ((j : ℝ) - 3))
  have hQ : 0 ≤ Q := by unfold Q; positivity
  have hjden : 0 < (j : ℝ) - 3 := sub_pos.mpr hj'
  have hW : 0 ≤ W := by unfold W; positivity
  refine ⟨Q * W, mul_nonneg hQ hW, fun R hR d hd => ?_⟩
  obtain ⟨hA, hAc, hz⟩ := hregular R hR
  let a := (C + 2) * R ^ 3
  let e := K + rate * (j : ℝ)
  have hr : 0 < R := zero_lt_one.trans_le hR
  have ha : 0 < a := by unfold a; positivity
  have hpoint (x : Space3) (hx : a < ‖x‖) :
      ‖positionWave (A R) d x‖ ≤ (Q * R ^ e) * ‖x‖ ^ (-(j : ℝ)) := by
    refine (TerminalOuterLocalization.exterior_position_le hA hAc hz j hC hR hd hx).trans ?_
    rw [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right
      ((mul_le_mul_of_nonneg_left (hB R hR d hd x hx) (by positivity)).trans_eq
        (by dsimp only [Q, e]; ring)) (pow_nonneg (norm_nonneg _) _)
  obtain ⟨hInt, hBound⟩ := exterior_l1_le
    (TerminalOuterLocalization.positionWave_continuous (hA.continuous.integrable_of_hasCompactSupport hAc) d)
    ha (mul_nonneg hQ (Real.rpow_nonneg hr.le _)) hj' hpoint
  refine ⟨hInt, hBound.trans ?_⟩
  have hscale :
      (Q * R ^ e) * (4 * Real.pi * (a ^ (3 - (j : ℝ)) / ((j : ℝ) - 3))) =
        Q * W * R ^ (K + 9 - (3 - rate) * (j : ℝ)) := by
    unfold a W
    rw [Real.mul_rpow (by positivity : 0 ≤ C + 2) (by positivity : 0 ≤ R ^ (3 : ℕ)),
      ← Real.rpow_natCast R 3, ← Real.rpow_mul hr.le]
    calc
      _ = (Q * (4 * Real.pi * ((C + 2) ^ (3 - (j : ℝ)) / ((j : ℝ) - 3)))) *
          (R ^ e * R ^ ((↑(3 : ℕ) : ℝ) * (3 - (j : ℝ)))) := by ring
      _ = _ := by
        rw [← Real.rpow_add hr, show e + (↑(3 : ℕ) : ℝ) * (3 - (j : ℝ)) =
          K + 9 - (3 - rate) * (j : ℝ) by dsimp only [e]; push_cast; ring]
  rw [hscale]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hR hexp) (mul_nonneg hQ hW)

/-- Rapid `L¹` and squared `L²` errors of the actual tapered Cartesian wave
after smooth spatial localization. The radial Jacobian identifies the inner
wave with the same spatial field used for the exterior bound. -/
theorem positionWave_omitted_l1_sq_rapid (T : ℝ → Taper)
    (physical cottonInv : ℝ → Space3 → ℂ) (C Ki Ko rate : ℝ) (hC : 0 ≤ C) (hrate : rate < 3)
    (hpositive : ∀ R, 64 ≤ R → tsupport (T R).χ ⊆ Ioi 0)
    (hregular : ∀ R, 1 ≤ R →
      ContDiff ℝ ∞ (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      HasCompactSupport (cartesianSymbol (T R) (physical R) (cottonInv R)) ∧
      (0 : Space3) ∉ tsupport (cartesianSymbol (T R) (physical R) (cottonInv R)))
    (hT : ∀ R, 64 ≤ R → ContDiff ℝ ∞ (T R).χ)
    (hp : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => (r : ℂ)^2 * physical R (r • (n : Space3))))
    (hc : ∀ R, 64 ≤ R → ∀ n : Angle,
      ContDiff ℝ ∞ (fun r : ℝ => cottonInv R (r • (n : Space3))))
    (hpm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => (r : ℂ)^2 * physical R (r • (n : Space3)))))
    (hcm : ∀ R, 64 ≤ R → Measurable (Function.uncurry
      (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3)))))
    (hinner : ∀ j : ℕ, 0 < j → ∃ D ≥ 0, ∀ R, 64 ≤ R → ∀ n : Angle,
      derivativeL1 (radialSymbol (T R) (fun (n : Angle) (r : ℝ) =>
        (r : ℂ)^2 * physical R (r • (n : Space3)))
        (fun (n : Angle) (r : ℝ) => cottonInv R (r • (n : Space3))) n) j ≤
          D * R ^ (Ki + 3 * (j : ℝ) / 2))
    (houter : ∀ j : ℕ, 2 ≤ j → ∃ D ≥ 0, ∀ R, 1 ≤ R → ∀ d ∈ detectorInterval C R,
      ∀ x ∈ outerRegion C R, (∫ k, ‖transportedSymbol (direction x) (d / ‖x‖)
        (cartesianSymbol (T R) (physical R) (cottonInv R)) j k‖) ≤
          D * R ^ (Ko + rate * (j : ℝ))) (L : ℝ) :
    ∃ M₁ ≥ 0, ∃ M₂ ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      let f := positionWave (cartesianSymbol (T R) (physical R) (cottonInv R)) d
      Integrable (fun x => ‖omittedWave C R f x‖) ∧
      (∫ x, ‖omittedWave C R f x‖) ≤ M₁ * R ^ (-L) ∧
      Integrable (fun x => ‖omittedWave C R f x‖ ^ 2) ∧
      (∫ x, ‖omittedWave C R f x‖ ^ 2) ≤ M₂ * R ^ (-L) := by
  let A R := cartesianSymbol (T R) (physical R) (cottonInv R)
  let F R d := positionWave (A R) d
  let P R (n : Angle) (r : ℝ) := (r : ℂ)^2 * physical R (r • (n : Space3))
  let V R (n : Angle) (r : ℝ) := cottonInv R (r • (n : Space3))
  have hone (R : ℝ) (hR : 64 ≤ R) : 1 ≤ R := by linarith
  have hpolar (R : ℝ) (hR : 64 ≤ R) (d : ℝ) :
      F R d = TerminalInnerLocalization.positionWave (T R) (P R) (V R) d := by
    obtain ⟨hs, hcp, _⟩ := hregular R (hone R hR)
    funext x
    exact TerminalOuterLocalization.positionWave_eq_inner _ _ _ (hpositive R hR) hs.continuous hcp d x
  have hf (R : ℝ) (hR : 64 ≤ R) (d : ℝ) (_ : d ∈ detectorInterval C R) :
      StronglyMeasurable (F R d) := by
    obtain ⟨hs, hcp, _⟩ := hregular R (hone R hR)
    exact (TerminalOuterLocalization.positionWave_continuous
      (hs.continuous.integrable_of_hasCompactSupport hcp) d).stronglyMeasurable
  have hi₁ (l : ℝ) : ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖F R d x‖ ^ (1 : ℕ)) (innerBall R) ∧
      (∫ x in innerBall R, ‖F R d x‖ ^ (1 : ℕ)) ≤ M * R ^ (-l) := by
    obtain ⟨M, hM, hbound⟩ := TerminalInnerLocalization.positionWave_inner_rapid
      T P V Ki hT hp hc hpm hcm hinner (l + 6)
    refine ⟨M * (32 * Real.pi / 3), by positivity, fun R hR d hd => ?_⟩
    have hpoint (x : Space3) (hx : x ∈ innerBall R) : ‖F R d x‖ ≤ M * R ^ (-(l + 6)) := by
      rw [hpolar R hR d]
      exact hbound R hR d hd.1 x hx
    obtain ⟨hi, hb⟩ := innerBall_l1_le (hf R hR d hd) hpoint
    simp only [pow_one]
    refine ⟨hi, hb.trans_eq ?_⟩
    rw [mul_mul_mul_comm, ← Real.rpow_add (zero_lt_one.trans_le (hone R hR)),
      show -(l + 6) + 6 = -l by ring]
  have hi₂ (l : ℝ) : ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖F R d x‖ ^ (2 : ℕ)) (innerBall R) ∧
      (∫ x in innerBall R, ‖F R d x‖ ^ (2 : ℕ)) ≤ M * R ^ (-l) := by
    obtain ⟨M, hM, hbound⟩ := TerminalInnerLocalization.positionWave_inner_sq_rapid
      T P V Ki hT hp hc hpm hcm hinner l
    refine ⟨M, hM, fun R hR d hd => ?_⟩
    rw [hpolar R hR d]
    exact hbound R hR d hd.1
  have ho₁ (l : ℝ) : ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖F R d x‖ ^ (1 : ℕ)) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖F R d x‖ ^ (1 : ℕ)) ≤ M * R ^ (-l) := by
    obtain ⟨M, hM, hbound⟩ := positionWave_outer_l1_rapid A C Ko rate hC hrate hregular houter l
    exact ⟨M, hM, fun R hR d hd => by simpa only [pow_one] using hbound R (hone R hR) d hd⟩
  have ho₂ (l : ℝ) : ∃ M ≥ 0, ∀ R, 64 ≤ R → ∀ d ∈ detectorInterval C R,
      IntegrableOn (fun x => ‖F R d x‖ ^ (2 : ℕ)) (outerRegion C R) ∧
      (∫ x in outerRegion C R, ‖F R d x‖ ^ (2 : ℕ)) ≤ M * R ^ (-l) := by
    obtain ⟨M, hM, hbound⟩ := TerminalOuterLocalization.positionWave_outer_sq_rapid_of_rate
      A C Ko rate hC hrate hregular houter l
    exact ⟨M, hM, fun R hR => hbound R (hone R hR)⟩
  obtain ⟨M₁, hM₁, h₁⟩ := omittedWave_pow_rapid_of_tails C hC F (by decide : (1 : ℕ) ≠ 0) hf hi₁ ho₁ L
  obtain ⟨M₂, hM₂, h₂⟩ := omittedWave_pow_rapid_of_tails C hC F (by decide : (2 : ℕ) ≠ 0) hf hi₂ ho₂ L
  refine ⟨M₁, hM₁, M₂, hM₂, fun R hR d hd => ?_⟩
  obtain ⟨hInt₁, hBound₁⟩ := h₁ R hR d hd
  obtain ⟨hInt₂, hBound₂⟩ := h₂ R hR d hd
  exact ⟨by simpa only [pow_one] using hInt₁, by simpa only [pow_one] using hBound₁, hInt₂, hBound₂⟩

end QG.Scalar.Evaporation.TerminalShellCut
