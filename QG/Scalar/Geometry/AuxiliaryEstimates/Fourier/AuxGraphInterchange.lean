import QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxBanachSpace
import QG.Scalar.Geometry.AuxiliaryEstimates.Reconstruction.AuxReconstruct

/-! Interchange finite canonical price and the complete weighted mode graph. -/

noncomputable section
open Filter MeasureTheory
open scoped ENNReal

namespace QG.Scalar.Geometry.AuxiliaryPrice
open QG.ScalarModel QG.Canonical

local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

private theorem auxModeWeight_pos (s : ℕ) (l : ℤ) (k : Space3) :
    0 < auxModeWeight s l k := by
  unfold auxModeWeight bracket
  positivity

private theorem harmonicLp_enorm {p : ℝ≥0∞} [Fact (1 ≤ p)] (f : HarmonicLp p) :
    (∑' l, ‖f l‖ₑ) = ‖f‖ₑ := by
  have hs : Summable (fun l => ‖f l‖) := by
    simpa only [ENNReal.toReal_one, Real.rpow_one] using (lp.memℓp f).summable
      (show 0 < (1 : ℝ≥0∞).toReal by norm_num)
  have hn : ‖f‖ = ∑' l, ‖f l‖ := by
    simpa only [ENNReal.toReal_one, Real.rpow_one, one_div_one] using lp.norm_eq_tsum_rpow
      (show 0 < (1 : ℝ≥0∞).toReal by norm_num) f
  simpa only [ofReal_norm, ← hn] using
    (ENNReal.ofReal_tsum_of_nonneg (fun l => norm_nonneg (f l)) hs).symm

def graphDensity {Q : ℝ} (s : ℕ) (a : ModeGraph Q) (l : ℤ) (k : Space3) : ℂ :=
  ((auxModeWeight s l k : ℂ)⁻¹) * a.val.1 l k

theorem graphDensity_aestronglyMeasurable {Q : ℝ} (s : ℕ) (a : ModeGraph Q) (l : ℤ) :
    AEStronglyMeasurable (graphDensity s a l) volume := by
  unfold graphDensity
  have hm : Measurable (fun k : Space3 => ((auxModeWeight s l k : ℂ)⁻¹)) :=
    (Complex.continuous_ofReal.comp (continuous_auxModeWeight s l)).measurable.inv
  exact hm.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)

theorem weightedMode_graphDensity {Q : ℝ} (s : ℕ) (a : ModeGraph Q) (l : ℤ) :
    weightedMode s (graphDensity s a) l = a.val.1 l := by
  funext k
  have hn : (auxModeWeight s l k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (auxModeWeight_pos s l k).ne'
  rw [weightedMode, graphDensity, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]

theorem auxModeCost_graphDensity {Q : ℝ} (s : ℕ) (a : ModeGraph Q) :
    auxModeCost s Q (graphDensity s a) =
      ‖a.val.1‖ₑ + ∑ i : Axis, (‖a.val.2.1 i‖ₑ + ‖a.val.2.2 i‖ₑ) := by
  have ha := a.property
  change (∀ i l, ∀ᵐ k ∂volume, a.val.2.1 i l k = auxModeMultiplier Q i l k * a.val.1 l k) ∧
    (∀ i l, ∀ᵐ k ∂volume, a.val.2.2 i l k = auxModeMultiplier Q i l k * a.val.1 l k) at ha
  have h₁ (i : Axis) (l : ℤ) :
      eLpNorm (fun k => auxModeMultiplier Q i l k * a.val.1 l k) 1 volume = ‖a.val.2.1 i l‖ₑ :=
    (eLpNorm_congr_ae (Filter.EventuallyEq.symm (ha.1 i l))).trans (Lp.enorm_def _).symm
  have h₂ (i : Axis) (l : ℤ) :
      eLpNorm (fun k => auxModeMultiplier Q i l k * a.val.1 l k) 2 volume = ‖a.val.2.2 i l‖ₑ :=
    (eLpNorm_congr_ae (Filter.EventuallyEq.symm (ha.2 i l))).trans (Lp.enorm_def _).symm
  change (∑' l, (eLpNorm (weightedMode s (graphDensity s a) l) 1 volume +
    ∑ i : Axis, (eLpNorm (fun k => auxModeMultiplier Q i l k * weightedMode s (graphDensity s a) l k) 1 volume +
      eLpNorm (fun k => auxModeMultiplier Q i l k * weightedMode s (graphDensity s a) l k) 2 volume))) = _
  simp only [weightedMode_graphDensity, h₁, h₂, ← Lp.enorm_def]
  simp only [Axis, Fin.sum_univ_three, ENNReal.tsum_add, harmonicLp_enorm]

private def harmonicLpOf {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℤ → Space3 → ℂ}
    (h : ∀ l, MemLp (f l) p volume) (hs : (∑' l, eLpNorm (f l) p volume) < ∞) : HarmonicLp p :=
  ⟨fun l => (h l).toLp (f l), by
    apply memℓp_gen
    simpa only [ENNReal.toReal_one, Real.rpow_one, Lp.norm_toLp] using ENNReal.summable_toReal hs.ne⟩

private theorem harmonicLpOf_apply {p : ℝ≥0∞} [Fact (1 ≤ p)] {f : ℤ → Space3 → ℂ}
    (h : ∀ l, MemLp (f l) p volume) (hs : (∑' l, eLpNorm (f l) p volume) < ∞)
    (l : ℤ) :
    (harmonicLpOf h hs l : Space3 → ℂ) =ᵐ[volume] f l := (h l).coeFn_toLp

private theorem modeValue_sum_lt {Q : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    (hc : auxModeCost s Q b < ∞) :
    (∑' l, eLpNorm (weightedMode s b l) 1 volume) < ∞ :=
  (ENNReal.tsum_le_tsum fun _ => le_add_of_nonneg_right bot_le).trans_lt hc

def graphDerivative (Q : ℝ) (s : ℕ) (b : ℤ → Space3 → ℂ) (i : Axis) (l : ℤ) (k : Space3) : ℂ :=
  auxModeMultiplier Q i l k * weightedMode s b l k

private theorem modeDerivative_sum_lt {Q : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    (hc : auxModeCost s Q b < ∞) (i : Axis) :
    (∑' l, (eLpNorm (graphDerivative Q s b i l) 1 volume + eLpNorm (graphDerivative Q s b i l) 2 volume)) < ∞ := by
  refine (ENNReal.tsum_le_tsum fun l => ?_).trans_lt hc
  let cost (j : Axis) := eLpNorm (graphDerivative Q s b j l) 1 volume +
    eLpNorm (graphDerivative Q s b j l) 2 volume
  have hi : cost i ≤ ∑ j : Axis, cost j :=
    Finset.single_le_sum (f := cost) (fun j _ => show (0 : ℝ≥0∞) ≤ cost j from bot_le)
      (Finset.mem_univ i)
  refine hi.trans ?_
  exact le_add_of_nonneg_left bot_le

def graphOfPrice {Q : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    (hc : auxModeCost s Q b < ∞) : ModeGraph Q := by
  let V := weightedMode s b
  let D i := graphDerivative Q s b i
  have hv : (∑' l, eLpNorm (V l) 1 volume) < ∞ := modeValue_sum_lt hc
  have hd₁ (i : Axis) : (∑' l, eLpNorm (D i l) 1 volume) < ∞ :=
    (ENNReal.tsum_le_tsum fun _ => le_add_of_nonneg_right bot_le).trans_lt (modeDerivative_sum_lt hc i)
  have hd₂ (i : Axis) : (∑' l, eLpNorm (D i l) 2 volume) < ∞ :=
    (ENNReal.tsum_le_tsum fun _ => le_add_of_nonneg_left bot_le).trans_lt (modeDerivative_sum_lt hc i)
  have mv (l : ℤ) : MemLp (V l) 1 volume := (ENNReal.le_tsum l).trans_lt hv
  have md₁ (i : Axis) (l : ℤ) : MemLp (D i l) 1 volume := (ENNReal.le_tsum l).trans_lt (hd₁ i)
  have md₂ (i : Axis) (l : ℤ) : MemLp (D i l) 2 volume := (ENNReal.le_tsum l).trans_lt (hd₂ i)
  refine ⟨(harmonicLpOf mv hv, fun i => harmonicLpOf (md₁ i) (hd₁ i),
    fun i => harmonicLpOf (md₂ i) (hd₂ i)), ?_⟩
  refine ⟨fun i l => ?_, fun i l => ?_⟩
  · filter_upwards [harmonicLpOf_apply mv hv l, harmonicLpOf_apply (md₁ i) (hd₁ i) l] with k hvk hdk
    change harmonicLpOf (md₁ i) (hd₁ i) l k = auxModeMultiplier Q i l k * harmonicLpOf mv hv l k
    rw [hdk, hvk]
    rfl
  · filter_upwards [harmonicLpOf_apply mv hv l, harmonicLpOf_apply (md₂ i) (hd₂ i) l] with k hvk hdk
    change harmonicLpOf (md₂ i) (hd₂ i) l k = auxModeMultiplier Q i l k * harmonicLpOf mv hv l k
    rw [hdk, hvk]
    rfl

theorem graphDensity_graphOfPrice {Q : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    (hc : auxModeCost s Q b < ∞) (l : ℤ) :
    graphDensity s (graphOfPrice hc) l =ᵐ[volume] b l := by
  have hv : ∀ m, MemLp (weightedMode s b m) 1 volume := fun m =>
    (ENNReal.le_tsum m).trans_lt (modeValue_sum_lt hc)
  have h := harmonicLpOf_apply hv (modeValue_sum_lt hc) l
  filter_upwards [h] with k hk
  change ((auxModeWeight s l k : ℂ)⁻¹) *
    harmonicLpOf hv (modeValue_sum_lt hc) l k = b l k
  have hn : (auxModeWeight s l k : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (auxModeWeight_pos s l k).ne'
  rw [hk, weightedMode, ← mul_assoc, inv_mul_cancel₀ hn, one_mul]

set_option maxHeartbeats 1200000 in
theorem enorm_le_auxModeCost_graphDensity {Q : ℝ} (s : ℕ) (a : ModeGraph Q) :
    ‖a‖ₑ ≤ auxModeCost s Q (graphDensity s a) := by
  rw [auxModeCost_graphDensity]
  change ‖a.val‖ₑ ≤ _
  let cost (i : Axis) := ‖a.val.2.1 i‖ + ‖a.val.2.2 i‖
  have hcost (i : Axis) : 0 ≤ cost i := by unfold cost; positivity
  have hs : 0 ≤ ∑ i : Axis, cost i := Finset.sum_nonneg fun i _ => hcost i
  have hi (i : Axis) : cost i ≤ ∑ j : Axis, cost j :=
    Finset.single_le_sum (fun j _ => hcost j) (Finset.mem_univ i)
  have hsum : ENNReal.ofReal (∑ i : Axis, cost i) =
      ∑ i : Axis, (‖a.val.2.1 i‖ₑ + ‖a.val.2.2 i‖ₑ) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => hcost i)]
    apply Finset.sum_congr rfl
    intro i _
    dsimp only [cost]
    rw [ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _), ofReal_norm, ofReal_norm]
  rw [← hsum, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_add (norm_nonneg _) hs]
  apply ENNReal.ofReal_le_ofReal
  rw [Prod.norm_def, max_le_iff, Prod.norm_def, max_le_iff]
  refine ⟨le_add_of_nonneg_right hs, ?_, ?_⟩
  · apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hs)).2
    intro i
    exact ((le_add_of_nonneg_right (norm_nonneg (a.val.2.2 i))).trans (hi i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  · apply (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg _) hs)).2
    intro i
    exact ((le_add_of_nonneg_left (norm_nonneg (a.val.2.1 i))).trans (hi i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))

set_option maxHeartbeats 1200000 in
theorem auxModeCost_graphDensity_le {Q : ℝ} (s : ℕ) (a : ModeGraph Q) :
    auxModeCost s Q (graphDensity s a) ≤ 7 * ‖a‖ₑ := by
  rw [auxModeCost_graphDensity]
  change _ ≤ 7 * ‖a.val‖ₑ
  have h₀ : ‖a.val.1‖ₑ ≤ ‖a.val‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal (norm_fst_le a.val)
  have h₁ (i : Axis) : ‖a.val.2.1 i‖ₑ ≤ ‖a.val‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
      (((norm_le_pi_norm a.val.2.1 i).trans (norm_fst_le a.val.2)).trans (norm_snd_le a.val))
  have h₂ (i : Axis) : ‖a.val.2.2 i‖ₑ ≤ ‖a.val‖ₑ := by
    simpa only [← ofReal_norm] using ENNReal.ofReal_le_ofReal
      (((norm_le_pi_norm a.val.2.2 i).trans (norm_snd_le a.val.2)).trans (norm_snd_le a.val))
  refine (add_le_add h₀ (Finset.sum_le_sum fun i _ => add_le_add (h₁ i) (h₂ i))).trans_eq ?_
  simp only [Axis, Finset.sum_const, Finset.card_univ, Fintype.card_fin, three_nsmul]
  ring

theorem auxModeCost_congr_ae {s : ℕ} {Q : ℝ} {f g : ℤ → Space3 → ℂ}
    (h : ∀ l, f l =ᵐ[volume] g l) : auxModeCost s Q f = auxModeCost s Q g := by
  apply tsum_congr
  intro l
  have hw : weightedMode s f l =ᵐ[volume] weightedMode s g l :=
    (h l).mono fun k hk => by simp only [weightedMode, hk]
  change eLpNorm (weightedMode s f l) 1 volume + _ = eLpNorm (weightedMode s g l) 1 volume + _
  rw [eLpNorm_congr_ae hw]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hd : graphDerivative Q s f i l =ᵐ[volume] graphDerivative Q s g i l :=
    hw.mono fun k hk => by simp only [graphDerivative, hk]
  change eLpNorm (graphDerivative Q s f i l) 1 volume + eLpNorm (graphDerivative Q s f i l) 2 volume =
    eLpNorm (graphDerivative Q s g i l) 1 volume + eLpNorm (graphDerivative Q s g i l) 2 volume
  rw [eLpNorm_congr_ae hd, eLpNorm_congr_ae hd]

theorem enorm_graphOfPrice_le {Q : ℝ} {s : ℕ} {b : ℤ → Space3 → ℂ}
    (hc : auxModeCost s Q b < ∞) : ‖graphOfPrice hc‖ₑ ≤ auxModeCost s Q b :=
  (enorm_le_auxModeCost_graphDensity s (graphOfPrice hc)).trans_eq
    (auxModeCost_congr_ae (graphDensity_graphOfPrice hc))

theorem graphDensity_sub {Q : ℝ} (s : ℕ) (a b : ModeGraph Q) (l : ℤ) :
    graphDensity s (a - b) l =ᵐ[volume] fun k => graphDensity s a l k - graphDensity s b l k := by
  filter_upwards [Lp.coeFn_sub (a.val.1 l) (b.val.1 l)] with k hk
  change ((auxModeWeight s l k : ℂ)⁻¹) * (a.val.1 l - b.val.1 l) k = _
  rw [hk, Pi.sub_apply, mul_sub]
  rfl

end QG.Scalar.Geometry.AuxiliaryPrice
