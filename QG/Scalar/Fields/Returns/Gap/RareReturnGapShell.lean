import QG.Scalar.Fields.Returns.Gap.RareReturnGapSymbol
import QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
import QG.Scalar.Fields.Operators.Plane

/-! Physical support and fixed-shell estimates for the actual splitting row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson
open private cutDyad cutDyad_pos gapStageWidth rareGapFactor rareGapFactor_bounded
  rareGapFactor_measurable rareTripleRadius rareTripleRadius_nonneg rareTripleRadius_continuous
  rarePlane_continuous rareSplitGap_continuous cutStep_bounds rareSplitGap_smul rarePlane_smul
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters
open private rarePairPrefactor from QG.Scalar.Fields.Returns.Laws.RareFilters
open private ballMajorant ballMajorant_mem ballMajorant_sq from QG.Scalar.Fields.Returns.Closing.RareReturnWickCost
open private pairProduct pairProduct_mem pairProduct_sq from QG.Scalar.Fields.Operators.Plane

/-- One summand of the actual laboratory momentum gap multiplier. -/
def rareReturn_gapShell (cut : ShearCut) (D : RareGapCut) (n : ℕ) (z : Space3 × Space3) : ℝ :=
  let t := cutDyad D.first n
  D.rho (t * rareTripleRadius (planeTriple z)) * rareGapFactor cut D t z

private theorem gapShell_radius_bounds (D : RareGapCut) (n : ℕ) (z : Space3 × Space3)
    (h : D.rho (cutDyad D.first n * rareTripleRadius (planeTriple z)) ≠ 0) :
    cutDyad D.first n * rareTripleRadius (planeTriple z) ∈ Ioo (1 / 4 : ℝ) 1 :=
  D.support (subset_tsupport _ (Function.mem_support.mpr h))

private theorem triple_norm_le_radius (k : Shell 3) (i : Fin 3) :
    ‖k i‖ ≤ rareTripleRadius k := by
  apply (Real.le_sqrt (norm_nonneg _) (by positivity)).mpr
  exact Finset.single_le_sum (f := fun j : Fin 3 => ‖k j‖ ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

private theorem gapShell_measurable (cut : ShearCut) (D : RareGapCut) (n : ℕ) :
    Measurable (rareReturn_gapShell cut D n) := by
  have hr := rareTripleRadius_continuous.measurable.comp rarePlane_continuous.measurable
  exact ((D.smooth 0).continuous.measurable.comp (measurable_const.mul hr)).mul
    (rareGapFactor_measurable cut D _)

private theorem gapShell_contract (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) : rareReturn_gapShell cut D n z ∈ Icc (0 : ℝ) 1 := by
  let t := cutDyad D.first n
  let v := rareTripleRadius (planeTriple z)
  by_cases h : D.rho (t * v) = 0
  · change 0 ≤ D.rho (t * v) * rareGapFactor cut D t z ∧ D.rho (t * v) * rareGapFactor cut D t z ≤ 1
    rw [h, zero_mul]
    exact ⟨le_rfl, zero_le_one⟩
  have hv : 0 < v := by
    have hh := (gapShell_radius_bounds D n z h).1
    change 1 / 4 < t * v at hh
    exact (pos_of_mul_pos_right (by linarith : 0 < t * v) (cutDyad_pos D.first n).le)
  have hi (j : ℤ) : 0 ≤ D.rho ((2 : ℝ) ^ j * v) := D.nonneg _
  have hp := D.partition v hv
  have hρ : D.rho (t * v) ≤ 1 := by
    rw [← hp.tsum_eq]
    simpa only [t, cutDyad, ← zpow_natCast] using
      (hp.summable.le_tsum (((n + D.first : ℕ) : ℤ)) (fun j _ => hi j))
  obtain ⟨h₀, h₁⟩ := rareGapFactor_bounded cut D t z
  exact ⟨mul_nonneg (D.nonneg _) h₀, (mul_le_of_le_one_right (D.nonneg _) h₁).trans hρ⟩

/-- A nonzero dyad of the canonical gap multiplier has all three active legs
and the splitting gap above its physical lower scale. Every leg is below
the physical upper scale on the same dyad. -/
theorem rareReturn_gapShell_support (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    (z : Space3 × Space3) (h : rareReturn_gapShell cut D n z ≠ 0) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    D.firstStage ≤ D.stage t ∧ 0 < w ∧
      (∀ i, (4 * t * w)⁻¹ < ‖planeTriple z i‖ ∧ ‖planeTriple z i‖ < t⁻¹) ∧
      (4 * t * w)⁻¹ < rareSplitGap z := by
  intro t w
  let v := rareTripleRadius (planeTriple z)
  change D.rho (t * v) * rareGapFactor cut D t z ≠ 0 at h
  have hρ := (mul_ne_zero_iff.mp h).1
  have hG := (mul_ne_zero_iff.mp h).2
  have hrad := gapShell_radius_bounds D n z hρ
  change t * v ∈ Ioo (1 / 4 : ℝ) 1 at hrad
  have ht : 0 < t := cutDyad_pos _ _
  have hv : (4 * t)⁻¹ < v := by
    rw [inv_eq_one_div, div_lt_iff₀ (by positivity : 0 < 4 * t)]
    nlinarith [hrad.1]
  have hv₀ : 0 < v := (by positivity : 0 < (4 * t)⁻¹).trans hv
  by_cases hstage : D.firstStage ≤ D.stage t
  · simp only [rareGapFactor, ite_eq_left hstage] at hG
    change cut.mu (w * rareSplitGap z / v) *
      (∏ i, cut.mu (w * ‖planeTriple z i‖ / v)) ≠ 0 at hG
    have hpositive {a : ℝ} (ha : cut.mu (w * a / v) ≠ 0) : v < w * a := by
      rw [← one_mul v, ← lt_div_iff₀ hv₀]
      exact lt_of_not_ge (fun hle => ha (cut.step.2.1 _ hle))
    have hleg (i : Fin 3) : v < w * ‖planeTriple z i‖ :=
      hpositive ((Finset.prod_ne_zero_iff.mp (mul_ne_zero_iff.mp hG).2) i (Finset.mem_univ i))
    have hw : 0 < w := pos_of_mul_pos_left (hv₀.trans (hleg 0)) (norm_nonneg _)
    have hlower {a : ℝ} (ha : v < w * a) : (4 * t * w)⁻¹ < a := by
      rw [mul_inv_rev, mul_comm w⁻¹, ← div_eq_mul_inv, div_lt_iff₀ hw, mul_comm a w]
      exact hv.trans ha
    refine ⟨hstage, hw, fun i => ⟨hlower (hleg i), ?_⟩,
      hlower (hpositive (mul_ne_zero_iff.mp hG).1)⟩
    apply (triple_norm_le_radius _ _).trans_lt
    rw [inv_eq_one_div, lt_div_iff₀ ht]
    simpa only [mul_comm] using hrad.2
  · simp [rareGapFactor, hstage] at hG

/-- The laboratory dyad uses the same leg profile after common dilation,
with the radii and gap multiplied by the comoving scale. -/
theorem rareReturn_gapShell_comoving_support (cut : ShearCut) (D : RareGapCut) (n : ℕ)
    {L : ℝ} (hL : 0 < L) (z : Space3 × Space3)
    (h : rareReturn_gapShell cut D n (L⁻¹ • z) ≠ 0) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    (∀ i, L * (4 * t * w)⁻¹ < ‖planeTriple z i‖ ∧ ‖planeTriple z i‖ < L * t⁻¹) ∧
      L * (4 * t * w)⁻¹ < rareSplitGap z := by
  intro t w
  obtain ⟨_, _, hleg, hgap⟩ := rareReturn_gapShell_support cut D n (L⁻¹ • z) h
  rw [rareSplitGap_smul (inv_nonneg.mpr hL.le)] at hgap
  simp only [rarePlane_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL.le)] at hleg
  refine ⟨fun i => ⟨?_, ?_⟩, ?_⟩
  · simpa only [mul_inv_cancel_left₀ hL.ne'] using mul_lt_mul_of_pos_left (hleg i).1 hL
  · simpa only [mul_inv_cancel_left₀ hL.ne'] using mul_lt_mul_of_pos_left (hleg i).2 hL
  · simpa only [mul_inv_cancel_left₀ hL.ne'] using mul_lt_mul_of_pos_left hgap hL

private theorem gapWidth_pos (D : RareGapCut) (t : ℝ) : 0 < gapStageWidth D t := by
  unfold gapStageWidth
  rcases Nat.eq_zero_or_pos (D.stage t) with h | h
  · simp [h]
  · have hlog := Real.log_nonneg (show (1 : ℝ) ≤ D.stage t by exact_mod_cast h)
    have houter := Real.log_nonneg (show 1 ≤ 1 + Real.log (D.stage t : ℝ) by linarith)
    linarith

private def gapShellConstant (c : Constants) : ℝ :=
  |(-c.kappa * Real.sqrt c.hbar)| / (2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ))

private def gapShellEnvelope (c : Constants) (t w : ℝ) : ℝ :=
  let a := (4 * t * w)⁻¹
  2 * gapShellConstant c * (t⁻¹)^2 / (Real.sqrt (a^3) * a)

private theorem gapShellEnvelope_nonneg (c : Constants) {t w : ℝ} (ht : 0 < t) (hw : 0 < w) :
    0 ≤ gapShellEnvelope c t w := by
  unfold gapShellEnvelope gapShellConstant
  positivity

private theorem gapShell_kernel_bound (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) (f : Amp) (z : Space3 × Space3) (i j : Axis) :
    let t := cutDyad D.first n
    let w := gapStageWidth D t
    ‖rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j‖ ≤
      ballMajorant (gapShellEnvelope c t w) t⁻¹ z.1 * ‖f (z.1 + z.2) sc‖ := by
  intro t w
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos D t
  by_cases hcut : rareReturn_gapShell cut D n z = 0
  · simp only [rareReturn_openingPairKernel, Pi.zero_apply, hcut, Complex.ofReal_zero,
      zero_mul, zero_add, mul_zero, norm_zero]
    exact mul_nonneg (Set.indicator_nonneg (fun _ _ => gapShellEnvelope_nonneg c ht hw) _) (norm_nonneg _)
  obtain ⟨_, _, hleg, hδ⟩ := rareReturn_gapShell_support cut D n z hcut
  let a := (4 * t * w)⁻¹
  let u := t⁻¹
  let l := z.1 + z.2
  let S := ‖z.1‖ + ‖z.2‖ + ‖l‖
  let δ := rareSplitGap z
  let P := ‖z.1‖ * ‖z.2‖ * ‖l‖
  have ha : 0 < a := by dsimp [a]; positivity
  have hu : 0 < u := inv_pos.mpr ht
  have h1 : a < ‖z.1‖ ∧ ‖z.1‖ < u := hleg 0
  have h2 : a < ‖z.2‖ ∧ ‖z.2‖ < u := hleg 1
  have h3 : a < ‖l‖ ∧ ‖l‖ < u := by
    simpa only [show planeTriple z 2 = -l by change -z.1 - z.2 = -(z.1 + z.2); abel,
      norm_neg] using hleg 2
  have hk : z.1 ≠ 0 := norm_pos_iff.mp (ha.trans h1.1)
  have hδ₀ : 0 < δ := ha.trans hδ
  have hδS : δ ≤ S := by dsimp [δ, S, l, rareSplitGap]; linarith [norm_nonneg (z.1 + z.2)]
  have hS := hδ₀.trans_le hδS
  have hP : 0 < P := mul_pos (mul_pos (ha.trans h1.1) (ha.trans h2.1)) (ha.trans h3.1)
  have hPmin : a ^ 3 ≤ P := by
    rw [pow_succ, pow_two]
    exact mul_le_mul (mul_le_mul h1.1.le h2.1.le ha.le (norm_nonneg _)) h3.1.le
      ha.le (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hrecip : 1 / δ - 1 / S ≤ 1 / a := by
    linarith [one_div_le_one_div_of_le ha hδ.le, one_div_nonneg.mpr hS.le]
  have hrecip₀ : 0 ≤ 1 / δ - 1 / S := sub_nonneg.mpr (one_div_le_one_div_of_le hδ₀ hδS)
  have hproj := (rare_tt_abs_le z.1 l hk i j).trans
    (show 2 * ‖l‖ ^ 2 ≤ 2 * u ^ 2 by gcongr; exact h3.2.le)
  let Q := TTproject z.1 (Matrix.of fun b d => l b * l d) i j
  have hpref : ‖rarePairPrefactor c z i j‖ ≤
      gapShellConstant c * (2 * u^2) / Real.sqrt (a^3) := by
    let N := -c.kappa * Real.sqrt c.hbar
    let Z := 2 ^ (3 / 2 : ℝ) * (2 * Real.pi) ^ (3 / 2 : ℝ)
    have hZ : 0 < Z := by dsimp [Z]; positivity
    change ‖((N * Q / (Z * Real.sqrt P) : ℝ) : ℂ)‖ ≤ _
    rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_mul,
      abs_of_pos (mul_pos hZ (Real.sqrt_pos.mpr hP))]
    change |N| * |Q| / (Z * Real.sqrt P) ≤ (|N| / Z) * (2 * u^2) / Real.sqrt (a^3)
    rw [show |N| * |Q| / (Z * Real.sqrt P) = (|N| / Z) * |Q| / Real.sqrt P by
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring]
    exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hproj (by positivity))
      (Real.sqrt_pos.mpr (by positivity)) (Real.sqrt_le_sqrt hPmin)
  have hm : z.1 ∈ Metric.ball (0 : Space3) u := mem_ball_zero_iff.mpr h1.2
  have hcoef := gapShell_contract cut D n z
  simp only [rareReturn_openingPairKernel, Pi.zero_apply, Complex.ofReal_zero, zero_mul, zero_add]
  change ‖rarePairPrefactor c z i j *
    ((rareReturn_gapShell cut D n z : ℂ) * ((1 / (δ : ℂ) - 1 / (S : ℂ)) * f l sc))‖ ≤ _
  rw [← Complex.ofReal_one, ← Complex.ofReal_div, ← Complex.ofReal_div, ← Complex.ofReal_sub]
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hrecip₀,
    Real.norm_of_nonneg hcoef.1]
  rw [show ballMajorant (gapShellEnvelope c t w) t⁻¹ z.1 = gapShellEnvelope c t w from
    Set.indicator_of_mem hm _]
  calc
    _ ≤ (gapShellConstant c * (2 * u^2) / Real.sqrt (a^3)) *
        (1 * ((1 / a) * ‖f l sc‖)) := by
      exact mul_le_mul hpref
        (mul_le_mul hcoef.2 (mul_le_mul_of_nonneg_right hrecip (norm_nonneg _))
          (mul_nonneg hrecip₀ (norm_nonneg _)) zero_le_one)
        (mul_nonneg hcoef.1 (mul_nonneg hrecip₀ (norm_nonneg _)))
        (by unfold gapShellConstant; positivity)
    _ = gapShellEnvelope c t w * ‖f l sc‖ := by
      dsimp only [gapShellEnvelope, u, a]
      simp only [div_eq_mul_inv, mul_inv_rev]
      ring

private theorem gapShell_kernel_measurable (c : Constants) (cut : ShearCut) (D : RareGapCut)
    (n : ℕ) {f : Amp} (hf : Amplitude f) (i j : Axis) :
    AEStronglyMeasurable
      (fun z => rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j) volume := by
  have hL : Measurable (fun z : Space3 × Space3 => z.1 + z.2) :=
    measurable_fst.add measurable_snd
  have hq := tt_component_measurable i j
  have hPref : Measurable (fun z => rarePairPrefactor c z i j) := by
    unfold rarePairPrefactor
    dsimp only
    fun_prop
  have hf' : AEStronglyMeasurable (fun z : Space3 × Space3 => f (z.1 + z.2) sc) volume := by
    have h := ((hf.1 sc).comp_measurePreserving (Measure.measurePreserving_neg volume)).aestronglyMeasurable
      |>.comp_quasiMeasurePreserving (plane_leg_quasiMeasurePreserving 2)
    change AEStronglyMeasurable (fun z : Space3 × Space3 => f (-(planeTriple z 2)) sc) volume at h
    simpa only [show ∀ z : Space3 × Space3,
      -(planeTriple z 2) = z.1+z.2 by intro z; change -(-z.1-z.2) = _; abel] using h
  have hδ := rareSplitGap_continuous.measurable.complex_ofReal
  have hS : Measurable (fun z : Space3 × Space3 => ((‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ : ℝ) : ℂ)) :=
    ((measurable_fst.norm.add measurable_snd.norm).add hL.norm).complex_ofReal
  have hRecip : Measurable (fun z : Space3 × Space3 =>
      (1 : ℂ) / (rareSplitGap z : ℂ) - 1 / ((‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ : ℝ) : ℂ)) :=
    (measurable_const.div hδ).sub (measurable_const.div hS)
  have hK := hPref.aestronglyMeasurable.mul ((gapShell_measurable cut D n).complex_ofReal.aestronglyMeasurable.mul
    (hRecip.aestronglyMeasurable.mul hf'))
  change AEStronglyMeasurable (fun z : Space3 × Space3 => rarePairPrefactor c z i j *
    ((rareReturn_gapShell cut D n z : ℂ) * ((1 / (rareSplitGap z : ℂ) -
      1 / ((‖z.1‖ + ‖z.2‖ + ‖z.1+z.2‖ : ℝ) : ℂ)) * f (z.1+z.2) sc))) volume at hK
  simpa only [rareReturn_openingPairKernel, rareSplitGap, Pi.zero_apply, Complex.ofReal_zero,
    zero_mul, zero_add] using hK

/-- On the actual physical dyad, the scalar-single to mixed-pair coefficient
has squared weighted Lebesgue norm at most a constant times
`w^5 / t^2` times the incident scalar L² norm squared. The graph multiplier
is evaluated at the upper energy of this same dyad. -/
theorem rareReturn_gapShell_kernel_weighted (c : Constants) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (cut : ShearCut) (D : RareGapCut) (n : ℕ)
      (p : ℝ), 0 ≤ p → ∀ {f : Amp}, Amplitude f → ∀ i j : Axis,
      let t := cutDyad D.first n
      let w := gapStageWidth D t
      let K (z : Space3 × Space3) :=
        rareReturn_openingPairKernel c 0 (rareReturn_gapShell cut D n) f z i j
      let E (z : Space3 × Space3) := (1 + c.hbar * (‖z.1‖ + ‖z.2‖)) ^ (2*p)
      Integrable (fun z => E z * ‖K z‖^2) volume ∧
        (∫ z, E z * ‖K z‖^2) ≤
          C * (1 + 2*c.hbar/t) ^ (2*p) * w^5 / t^2 * (∫ k, ‖f k sc‖^2) := by
  let C := (4 * Real.pi / 3) * (2 * gapShellConstant c)^2 * 4^5
  refine ⟨C, by positivity, ?_⟩
  intro cut D n p hp f hf i j t w K E
  let a := (4 * t * w)⁻¹
  let u := t⁻¹
  let B := gapShellEnvelope c t w
  let F := (1 + 2*c.hbar/t) ^ (2*p)
  let g (k : Space3) := ‖f (-k) sc‖
  let M := pairProduct 0 2 (ballMajorant B u) g
  have ht : 0 < t := cutDyad_pos _ _
  have hw : 0 < w := gapWidth_pos D t
  have hu : 0 < u := inv_pos.mpr ht
  have hc := c.quantum
  have hB : 0 ≤ B := gapShellEnvelope_nonneg c ht hw
  have hF : 0 ≤ F := by dsimp only [F]; positivity
  have hg : MemLp g 2 volume :=
    ((hf.1 sc).comp_measurePreserving (Measure.measurePreserving_neg volume)).norm
  have hM : MemLp M 2 volume := pairProduct_mem (by decide) (ballMajorant_mem _ _) hg
  have hE : Measurable E := by
    apply (Real.continuous_rpow_const (by positivity : 0 ≤ 2*p)).measurable.comp
    exact measurable_const.add (measurable_const.mul (measurable_fst.norm.add measurable_snd.norm))
  have hE₀ (z : Space3 × Space3) : 0 ≤ E z := by dsimp only [E]; positivity
  have hM₀ (z : Space3 × Space3) : 0 ≤ M z :=
    mul_nonneg (Set.indicator_nonneg (fun _ _ => hB) _) (norm_nonneg _)
  have hpoint (z : Space3 × Space3) : E z * ‖K z‖^2 ≤ F * (M z)^2 := by
    by_cases hcut : rareReturn_gapShell cut D n z = 0
    · simp only [K, rareReturn_openingPairKernel, Pi.zero_apply, hcut, Complex.ofReal_zero,
        zero_mul, zero_add, mul_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)]
      exact mul_nonneg hF (sq_nonneg _)
    obtain ⟨_, _, hleg, _⟩ := rareReturn_gapShell_support cut D n z hcut
    have hEn : E z ≤ F := by
      apply Real.rpow_le_rpow (by positivity) _ (by positivity)
      have hbound : c.hbar * (‖z.1‖ + ‖z.2‖) ≤ c.hbar * (u + u) :=
        mul_le_mul_of_nonneg_left (add_le_add (hleg 0).2.le (hleg 1).2.le) hc.le
      have he : c.hbar * (u + u) = 2*c.hbar/t := by
        dsimp only [u]
        rw [div_eq_mul_inv]
        ring
      rw [he] at hbound
      linarith
    have hk : ‖K z‖ ≤ M z := by
      simpa only [K, M, pairProduct, g, show planeTriple z 0 = z.1 from rfl,
        show -(planeTriple z 2) = z.1+z.2 by change -(-z.1-z.2) = _; abel] using
          gapShell_kernel_bound c cut D n f z i j
    exact mul_le_mul hEn (pow_le_pow_left₀ (norm_nonneg _) hk 2)
      (sq_nonneg _) hF
  have hI : Integrable (fun z => F * (M z)^2) volume := hM.integrable_sq.const_mul _
  have hJ : Integrable (fun z => E z * ‖K z‖^2) volume := by
    refine hI.mono' (hE.aestronglyMeasurable.mul
      ((gapShell_kernel_measurable c cut D n hf i j).norm.pow 2)) ?_
    exact ae_of_all _ fun z => by
      rw [Real.norm_of_nonneg (mul_nonneg (hE₀ z) (sq_nonneg _))]
      exact hpoint z
  have hG : (∫ k, g k ^ 2) = ∫ k, ‖f k sc‖ ^ 2 :=
    (Measure.measurePreserving_neg (volume : Measure Space3)).integral_comp
      (MeasurableEquiv.neg Space3).measurableEmbedding (fun k : Space3 => ‖f k sc‖^2)
  have hscale : B^2 * ((4 * Real.pi / 3) * u^3) = C * w^5 / t^2 := by
    have ha : 0 < a := by dsimp [a]; positivity
    change (2 * gapShellConstant c * u^2 / (Real.sqrt (a^3) * a))^2 *
      ((4 * Real.pi / 3) * u^3) = _
    rw [div_pow, mul_pow (Real.sqrt (a^3)), Real.sq_sqrt (by positivity)]
    dsimp only [u, a, C]
    field_simp [ht.ne', hw.ne']
  refine ⟨hJ, (integral_mono hJ hI hpoint).trans_eq ?_⟩
  rw [integral_const_mul, pairProduct_sq (by decide) (ballMajorant_mem _ _) hg,
    ballMajorant_sq B hu.le, hG, hscale]
  change F * (C * w^5 / t^2 * (∫ k, ‖f k sc‖^2)) = C * F * w^5 / t^2 * _
  ring

end QG.Scalar.Fields
