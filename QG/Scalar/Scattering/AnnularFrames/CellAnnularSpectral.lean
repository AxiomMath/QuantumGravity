import QG.Scalar.Scattering.AnnularFrames.CellAnnularSection
import QG.Spectral.Continuous
import QG.Recognition.ScalarLaws

/-! Annular sections of the actual free spectral calculus on the joint source cut. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal InnerProductSpace NNReal Topology

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.CellFrame QG.Recognition

set_option maxHeartbeats 1100000
set_option backward.isDefEq.respectTransparency false

open private boundedNormSq boundedSmul from QG.Spectral.Continuous

variable {c : Constants} (x : Realized c) (massFloor high : ℝ)

def massEvent : Set Four := {p | massFloor ≤ invariantMass p / c.mass}

def highEvent : Set ℝ := {e | high ≤ e / c.mass}

theorem massEvent_measurable : MeasurableSet (massEvent (c := c) massFloor) := by
  have h : Measurable (fun p : Four => invariantMass p / c.mass) := by
    unfold invariantMass minkowski
    fun_prop
  exact h measurableSet_Ici

theorem highEvent_measurable : MeasurableSet (highEvent (c := c) high) :=
  (measurable_id.div_const c.mass) measurableSet_Ici

def sourceCut : Op x.H := massCut x massFloor * upperCut x high

theorem sourceCut_charge :
    sourceCut x massFloor high =
      x.F.charge.P (massEvent (c := c) massFloor ∩ Prod.fst ⁻¹' highEvent (c := c) high) := by
  change x.F.charge.P (massEvent (c := c) massFloor) * x.F.energy.P (highEvent (c := c) high) = _
  rw [x.F.totalEnergy _ (highEvent_measurable (c := c) high),
    x.F.charge.inter _ _ (massEvent_measurable (c := c) massFloor)
      (measurable_fst (highEvent_measurable (c := c) high))]

theorem sourceCut_high_commute :
    Commute (sourceCut x massFloor high) (upperCut x high) := by
  let s := massEvent (c := c) massFloor ∩ Prod.fst ⁻¹' highEvent (c := c) high
  let t : Set Four := Prod.fst ⁻¹' highEvent (c := c) high
  have ht : MeasurableSet t := measurable_fst (highEvent_measurable (c := c) high)
  have hs : MeasurableSet s := (massEvent_measurable (c := c) massFloor).inter ht
  show sourceCut x massFloor high * upperCut x high = _
  rw [sourceCut_charge]
  change x.F.charge.P s * x.F.energy.P (highEvent (c := c) high) =
    x.F.energy.P (highEvent (c := c) high) * x.F.charge.P s
  rw [x.F.totalEnergy _ (highEvent_measurable (c := c) high), ← x.F.charge.inter s t hs ht,
    ← x.F.charge.inter t s ht hs, Set.inter_comm]

theorem sourceCut_high_fixed (v : x.H.E) :
    upperCut x high (sourceCut x massFloor high v) = sourceCut x massFloor high v := by
  have h : upperCut x high * upperCut x high = upperCut x high := by
    change x.F.energy.P (highEvent (c := c) high) * x.F.energy.P (highEvent (c := c) high) =
      x.F.energy.P (highEvent (c := c) high)
    rw [← x.F.energy.inter _ _ (highEvent_measurable (c := c) high) (highEvent_measurable (c := c) high),
      Set.inter_self]
  change (upperCut x high * sourceCut x massFloor high) v = _
  rw [← (sourceCut_high_commute x massFloor high).eq, sourceCut, mul_assoc, h]

theorem sourceCut_mass_fixed (v : x.H.E) :
    massCut x massFloor (sourceCut x massFloor high v) = sourceCut x massFloor high v := by
  have h : massCut x massFloor * massCut x massFloor = massCut x massFloor := by
    change x.F.charge.P (massEvent (c := c) massFloor) * x.F.charge.P (massEvent (c := c) massFloor) =
      x.F.charge.P (massEvent (c := c) massFloor)
    rw [← x.F.charge.inter _ _ (massEvent_measurable (c := c) massFloor)
      (massEvent_measurable (c := c) massFloor), Set.inter_self]
  change (massCut x massFloor * (massCut x massFloor * upperCut x high)) v = _
  rw [← mul_assoc, h]
  rfl

theorem sourceCut_projection : IsProjection (sourceCut x massFloor high) := by
  let s := massEvent (c := c) massFloor ∩ Prod.fst ⁻¹' highEvent (c := c) high
  have hs : MeasurableSet s := (massEvent_measurable (c := c) massFloor).inter
    (measurable_fst (highEvent_measurable (c := c) high))
  rw [sourceCut_charge]
  exact ⟨x.F.charge.symm s hs, by rw [← x.F.charge.inter s s hs hs, Set.inter_self]⟩

theorem sourceCut_norm_le_one : ‖sourceCut x massFloor high‖ ≤ 1 := by
  rw [sourceCut_charge, ← boundedInd _ ((massEvent_measurable (c := c) massFloor).inter
    (measurable_fst (highEvent_measurable (c := c) high)))]
  exact boundedNorm _ (indBB ((massEvent_measurable (c := c) massFloor).inter
    (measurable_fst (highEvent_measurable (c := c) high)))) zero_le_one fun z => by
      classical
      by_cases h : z ∈ massEvent (c := c) massFloor ∩ Prod.fst ⁻¹' highEvent (c := c) high
      · simp [ind, h]
      · simp [ind, h]

variable (W : AnnularProfile) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C)

def layerSymbol (i : ℕ) (e : ℝ) : ℂ := coefficient W (e / c.mass) i

theorem layerSymbol_borel (i : ℕ) (C : ℝ) (hC : ∀ E, |W.χ E| ≤ C) :
    IsBoundedBorel (layerSymbol (c := c) W i) := by
  by_cases hi : W.firstLayer ≤ i
  · refine ⟨?_, C, fun e => ?_⟩
    · change Measurable (fun e : ℝ => (coefficient W (e / c.mass) i : ℂ))
      simp only [coefficient, ite_eq_left hi]
      exact (Complex.continuous_ofReal.comp
        ((W.smooth 0).continuous.comp ((continuous_id.div_const _).div_const _))).measurable
    · simpa only [layerSymbol, coefficient, ite_eq_left hi, Complex.norm_real, Real.norm_eq_abs]
        using hC (e / c.mass / (2 : ℝ)^i)
  · have hz : layerSymbol (c := c) W i = 0 := by
      funext e
      simp [layerSymbol, coefficient, hi]
    rw [hz]
    exact ⟨measurable_const, 0, fun _ => by simp⟩

def layerVector (v : x.H.E) (i : ℕ) : x.H.E :=
  x.F.energy.bounded (layerSymbol (c := c) W i) (sourceCut x massFloor high v)

include hC in
theorem layerVector_hasSum (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ high) (v : x.H.E) :
    HasSum (fun i => ‖layerVector x massFloor high W v i‖^2)
      (‖sourceCut x massFloor high v‖^2) := by
  let S := x.F.energy
  let z := sourceCut x massFloor high v
  let a (i : ℕ) := ‖layerVector x massFloor high W v i‖^2
  let sym := layerSymbol (c := c) W
  have hb (i : ℕ) : IsBoundedBorel (sym i) := layerSymbol_borel (c := c) W i C hC
  have hE : ∀ᵐ e ∂S.law z, e ∈ highEvent (c := c) high := by
    have hfix : S.P (highEvent (c := c) high) z = z := sourceCut_high_fixed x massFloor high v
    rw [← hfix, projLaw S (highEvent_measurable (c := c) high)]
    exact ae_restrict_mem (highEvent_measurable (c := c) high)
  let := S.finite z
  have hMeas (i : ℕ) : Measurable (fun e => ENNReal.ofReal (‖sym i e‖^2)) :=
    ENNReal.measurable_ofReal.comp ((hb i).1.norm.pow_const 2)
  have hp : ∀ᵐ e ∂S.law z, ∑' i, ENNReal.ofReal (‖sym i e‖^2) = 1 := by
    filter_upwards [hE] with e he
    have h := W.squares (e / c.mass) (starts.trans he)
    have hs : Summable (fun i => (coefficient W (e / c.mass) i)^2) := by
      by_contra hn
      have hz : (∑' i, (coefficient W (e / c.mass) i)^2) = 0 := tsum_eq_zero_of_not_summable hn
      exact zero_ne_one (hz.symm.trans h)
    simp only [sym, layerSymbol, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hs]
    change ENNReal.ofReal (∑' i, (coefficient W (e / c.mass) i)^2) = 1
    rw [show (∑' i, (coefficient W (e / c.mass) i)^2) = 1 from h, ENNReal.ofReal_one]
  have ha (i : ℕ) : ENNReal.ofReal (a i) = ∫⁻ e, ENNReal.ofReal (‖sym i e‖^2) ∂S.law z := by
    have hi : MemLp (sym i) 2 (S.law z) := bbLp _ (hb i)
    change ENNReal.ofReal (‖S.bounded (sym i) z‖^2) = _
    rw [boundedNormSq S (hb i),
      ofReal_integral_eq_lintegral_ofReal
        ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
        (Eventually.of_forall fun e => sq_nonneg ‖sym i e‖)]
  have he : (∑' i, ENNReal.ofReal (a i)) = ENNReal.ofReal (‖z‖^2) := by
    simp_rw [ha]
    rw [← lintegral_tsum (fun i => (hMeas i).aemeasurable), lintegral_congr_ae hp,
      lintegral_const, one_mul, ← lawMass S z, measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)]
  have hFinite : (∑' i, ENNReal.ofReal (a i)) ≠ ∞ := he.trans_ne ENNReal.ofReal_ne_top
  have hSum : Summable a := by
    have hFinite' : (∑' i, ((Real.toNNReal (a i) : ℝ≥0) : ℝ≥0∞)) ≠ ∞ := hFinite
    have h := ENNReal.tsum_coe_ne_top_iff_summable_coe.mp hFinite'
    have ha' (i : ℕ) : (0 : ℝ) ≤ a i := sq_nonneg _
    simpa only [Real.coe_toNNReal _ (ha' _)] using h
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun i => sq_nonneg _) hSum] at he
  have hEq := (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun i => sq_nonneg _)
    (sq_nonneg ‖z‖)).mp he
  exact hEq ▸ hSum.hasSum

local instance : InnerProductSpace ℝ x.H.E := InnerProductSpace.rclikeToReal ℂ _

variable (starts : (2 : ℝ)^(W.firstLayer + 1) ≤ high)

def spectralSection (v : x.H.E) : Lp x.H.E 2 velocityMeasure :=
  sectionLp W (layerVector x massFloor high W v)
    (layerVector_hasSum x massFloor high W C hC starts v).summable

theorem spectralSection_norm (v : x.H.E) :
    ‖spectralSection x massFloor high W C hC starts v‖ = ‖sourceCut x massFloor high v‖ := by
  have h : ‖spectralSection x massFloor high W C hC starts v‖^2 =
      ‖sourceCut x massFloor high v‖^2 := by
    rw [spectralSection, sectionLp_normSq, (layerVector_hasSum x massFloor high W C hC starts v).tsum_eq]
  exact le_antisymm (le_of_sq_le_sq h.le (norm_nonneg _)) (le_of_sq_le_sq h.ge (norm_nonneg _))

theorem spectralSection_ae (v : x.H.E) :
    ∀ᵐ u ∂velocityMeasure, spectralSection x massFloor high W C hC starts v u =
      x.F.energy.bounded (fun e => (W.atEnergy (e / c.mass) u : ℂ))
        (sourceCut x massFloor high v) := by
  filter_upwards [sectionLp_ae W (layerVector x massFloor high W v)
    (layerVector_hasSum x massFloor high W C hC starts v).summable] with u hu
  change spectralSection x massFloor high W C hC starts v u = _ at hu
  rw [hu]
  by_cases h : ∃ i, W.wave i u ≠ 0
  · obtain ⟨i, hi⟩ := h
    rw [sectionValue_at W _ hi]
    have hform :
        (fun e => (W.atEnergy (e / c.mass) u : ℂ)) =
          (W.wave i u : ℂ) • layerSymbol (c := c) W i := by
      funext e
      rw [atEnergy_eq_sectionValue, sectionValue_at W _ hi]
      simp [layerSymbol, smul_eq_mul, Complex.ofReal_mul]
    rw [hform, boundedSmul x.F.energy _ (layerSymbol_borel (c := c) W i C hC)]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) _ _
  · push Not at h
    rw [sectionValue_zero W _ h]
    have hzero : (fun e => (W.atEnergy (e / c.mass) u : ℂ)) = 0 := by
      funext e
      simp [atEnergy_eq_sectionValue, sectionValue_zero W _ h]
    rw [hzero]
    symm
    have hz := boundedSmul x.F.energy 0 (bbOne (X := ℝ)) (sourceCut x massFloor high v)
    simpa only [zero_smul] using hz

end QG.Scalar.Scattering.AnnularFrame
