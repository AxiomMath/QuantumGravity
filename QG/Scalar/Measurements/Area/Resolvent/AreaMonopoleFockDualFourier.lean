import QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
import QG.Scalar.Measurements.Area.Resolvent.AreaScalarDualFourier
import Mathlib.MeasureTheory.Integral.Pi

/-! The ordinary scalar dual trial on every physical coherent occupation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical.Null
open scoped BigOperators ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Laboratory

open private fockLogitPhase phase_norm phaseLp phase_mem from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit
open private measure_ac_volume from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitTomita
open private lp_sq from QG.Scalar.Measurements.Area.Modular.AreaMonopoleInteriorLogitGraphCore
open private lp_inner_integral lp_integrable_product from QG.Scalar.Measurements.Area.Modular.AreaMonopoleLogitMultiplierAdjoint
open private areaWeightedOrbit_integrable from QG.Scalar.Measurements.Area.Modular.AreaCommutantIntegral
open private fockWeyl_eq from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockPairedDensity
open private ordinary_vacuum_exp ordinary_vacuum_inverse from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockColumns
open private faceCoherent_congr from QG.Scalar.Measurements.NullFaces.Operators.FaceBandwiseCoherent

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The total log-modular frequency on an ordinary scalar occupation. -/
def areaMonopoleFockFrequency {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ j, 2 * Real.pi * p j

/-- The covariance measure on the physical scalar frequency occupation. -/
abbrev areaMonopoleFockFrequencyMeasure (c : Constants) (n : ℕ) : Measure (Fin n → ℝ) :=
  Measure.pi (fun _ => areaMonopoleLogitMeasure c)

private theorem cis_sum {n : ℕ} (p : Fin n → ℝ) (r : ℝ) :
    (∏ j, fockLogitPhase r (p j)) = cis (areaMonopoleFockFrequency p * r) := by
  unfold fockLogitPhase cis areaMonopoleFockFrequency
  rw [Finset.sum_mul, Complex.ofReal_sum, Finset.mul_sum, Complex.exp_sum]

private theorem weighted_frequency_integral (n : ℕ) {k f : ℝ → ℂ}
    (hk : Integrable k volume) (hf : Integrable f (areaMonopoleLogitMeasure c)) :
    (∫ r, k r * (∫ p, fockLogitPhase r p * f p ∂areaMonopoleLogitMeasure c)^n) =
      ∫ p : Fin n → ℝ, (∏ j, f (p j)) *
        (∫ r, k r * cis (areaMonopoleFockFrequency p * r))
        ∂areaMonopoleFockFrequencyMeasure c n := by
  let μ := areaMonopoleLogitMeasure c
  let ν := areaMonopoleFockFrequencyMeasure c n
  let A (p : Fin n → ℝ) := ∏ j, f (p j)
  let F (r : ℝ) (p : Fin n → ℝ) := k r * A p * cis (areaMonopoleFockFrequency p * r)
  have hA : Integrable A ν := Integrable.fintype_prod fun _ => hf
  have hc : Continuous (fun q : ℝ × (Fin n → ℝ) => cis (areaMonopoleFockFrequency q.2 * q.1)) := by
    unfold areaMonopoleFockFrequency cis
    fun_prop
  have hprod := hk.mul_prod hA
  have hi : Integrable (Function.uncurry F) (volume.prod ν) := by
    refine hprod.norm.mono' (hprod.aestronglyMeasurable.mul hc.aestronglyMeasurable) ?_
    exact ae_of_all _ fun q => by
      change ‖k q.1 * A q.2 * cis (areaMonopoleFockFrequency q.2 * q.1)‖ ≤ ‖k q.1 * A q.2‖
      rw [norm_mul, show ‖cis (areaMonopoleFockFrequency q.2 * q.1)‖ = 1 from
        Complex.norm_exp_I_mul_ofReal _, mul_one]
  calc
    _ = ∫ r, ∫ p, F r p ∂ν := by
      refine integral_congr_ae (ae_of_all _ fun r => ?_)
      change k r * (∫ p, fockLogitPhase r p * f p ∂μ)^n = ∫ p, F r p ∂ν
      have h := integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun p => fockLogitPhase r p * f p)
      rw [Fintype.card_fin] at h
      rw [← h, ← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      simp only [F, A, Finset.prod_mul_distrib, cis_sum]
      ring
    _ = ∫ p, (∫ r, F r p) ∂ν := integral_integral_swap hi
    _ = _ := by
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      change (∫ r, F r p) = A p * (∫ r, k r * cis (areaMonopoleFockFrequency p * r))
      rw [← integral_const_mul]
      apply integral_congr_ae
      exact ae_of_all _ fun r => by dsimp only [F]; ring

private theorem dual_conj_resolvent {s : ℝ} (hs : 0 < s) (ω : ℝ) :
    (Real.exp (-ω / 2) : ℂ) * (∫ r, conj (areaScalarDualKernel s r) * cis (ω * r)) =
      ((s * (1 + s * Real.exp ω)⁻¹ : ℝ) : ℂ) := by
  have hc (r : ℝ) : conj (areaScalarDualKernel s r) * cis (ω * r) =
      conj (areaScalarDualKernel s r * cis ((-ω) * r)) := by
    rw [map_mul]
    congr 1
    unfold cis
    rw [← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
    congr 1
    push_cast
    ring
  simp_rw [hc]
  rw [integral_conj, areaScalarDualKernel_fourier, Complex.conj_ofReal, ← Complex.ofReal_mul]
  norm_cast
  let a := Real.log s
  have ha : Real.exp a = s := Real.exp_log hs
  have hS : Real.sqrt s = Real.exp (a / 2) := by rw [Real.exp_half, ha]
  let b := (ω + a) / 2
  have hnum : Real.exp (-ω / 2) * Real.exp (a / 2) = s * Real.exp (-b) := by
    rw [← ha, ← Real.exp_add, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  have hden : s * Real.exp ω = Real.exp b ^ 2 := by
    rw [← ha, ← Real.exp_add, pow_two, ← Real.exp_add]
    congr 1
    dsimp [b]
    ring
  rw [show (-ω - Real.log s) / 2 = -b by dsimp [b, a]; ring, Real.cosh_neg,
    hS, ← mul_div_assoc, hnum, hden, Real.cosh_eq, Real.exp_neg]
  have hb := (Real.exp_pos b).ne'
  field_simp [hb, show 0 < Real.exp b + (Real.exp b)⁻¹ by positivity]
  ring

private theorem phaseLp_norm (r : ℝ) (u : Lp ℂ 2 (areaMonopoleLogitMeasure c)) :
    ‖phaseLp r u‖ = ‖u‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  have hu : ‖u‖ ^ 2 = ∫ p, ‖u p‖ ^ 2 ∂areaMonopoleLogitMeasure c := by
    simpa only [Lp.toLp_coeFn] using lp_sq (Lp.memLp u)
  rw [phaseLp, lp_sq, hu]
  simp only [norm_mul, phase_norm, one_mul]

private theorem complement_vacuum (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (r : ℝ) :
    let V := areaMonopoleFockComplementWeyl B t (areaMonopoleFockRealOrbit B t u r)
    let g := areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r)
    let C : ℂ := Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2)
    V x.F.o = C • (areaMonopoleFockExp B t g : x.H.E) ∧
      V.symm x.F.o = C • (areaMonopoleFockExp B t (-g) : x.H.E) := by
  intro V g C
  let f := frameRep g
  let U := areaMonopoleLogitPhysicalEquiv B t
  have hg := areaMonopoleFockAmp_valid B t g
  have hn : ‖g‖ = ‖(u : AreaMonopoleOneBody B t)‖ := by
    change ‖areaMonopolePhysicalLogitModularConj B t (U (phaseLp r (U.symm u)))‖ = _
    rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map, phaseLp_norm,
      LinearIsometryEquiv.norm_map]
  have hC : Complex.exp (-pairAmp f f / 2) = C := by
    rw [← ampLp_inner hg hg, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
      frameRep_ext (frameRep_ampLp hg)]
    change Complex.exp (-((‖g‖ : ℝ) : ℂ) ^ 2 / 2) = C
    rw [hn]
    dsimp only [C]
    push_cast
    rfl
  constructor
  · change x.F.D f x.F.o = C • x.F.expVec f
    rw [ordinary_vacuum_exp hg, hC]
  · change (x.F.D f).symm x.F.o = C • (areaMonopoleFockExp B t (-g) : x.H.E)
    rw [ordinary_vacuum_inverse hg, ordinary_vacuum_exp (amplitude_neg hg)]
    have haa : pairAmp (-f) (-f) = pairAmp f f := by
      rw [← ampLp_inner (amplitude_neg hg) (amplitude_neg hg), ampLp_neg hg, inner_neg_neg,
        ampLp_inner hg hg]
    have hrep : frameRep ((-g : AreaMonopoleOneBody B t) : RealFrameAmbient) =ᵐ[volume] -f := by
      change frameRep (-(g : RealFrameAmbient)) =ᵐ[volume] -frameRep (g : RealFrameAmbient)
      simpa only [neg_one_smul] using frameRep_smul (-1 : ℂ) (g : RealFrameAmbient)
    rw [haa, hC]
    exact congrArg (C • ·) (faceCoherent_congr x.F (amplitude_neg hg)
      (areaMonopoleFockAmp_valid B t (-g)) hrep.symm)

open private half_on_real from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockComplement
open private complement_weyl_continuous complement_amp_continuous from QG.Scalar.Measurements.Area.Resolvent.AreaMonopoleFockDualOrbit

private theorem complement_inverse_continuous (B : FlatInverse e H I) (t : ℝ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (v : x.H.E) :
    Continuous (fun r => (areaMonopoleFockComplementWeyl B t (areaMonopoleFockRealOrbit B t u r)).symm v) := by
  let g (r : ℝ) := areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r)
  let S := faceFockSectors x.F
  have he (r : ℝ) : (x.F.D (frameRep (g r))).symm = S.displacement (-frameRep (g r)) := by
    rw [fockWeyl_eq (areaMonopoleFockAmp_valid B t (g r)), S.displacement_symm
      (areaMonopoleFockAmp_valid B t (g r))]
  change Continuous (fun r => (x.F.D (frameRep (g r))).symm v)
  simp_rw [he]
  have hvalid (r : ℝ) := amplitude_neg (areaMonopoleFockAmp_valid B t (g r))
  have hc : Continuous (fun r => ampLp (-frameRep (g r))) := by
    simp_rw [ampLp_neg (areaMonopoleFockAmp_valid B t (g _))]
    exact (complement_amp_continuous B t u).neg
  rw [continuous_iff_continuousAt]
  intro r
  exact S.displacement_tendsto hvalid (hvalid r) (hc.tendsto r) v

/-- The polarized coherent density for one scalar occupation in the exact
covariance measure. -/
def areaMonopoleFockCoherentDensity (B : FlatInverse e H I) (t : ℝ)
    {n : ℕ} (a b : AreaMonopoleOneBody B t) (p : Fin n → ℝ) : ℂ :=
  ∏ j, conj ((areaMonopoleLogitPhysicalEquiv B t).symm a (p j)) *
    (areaMonopoleLogitPhysicalEquiv B t).symm b (p j)

private theorem dual_fourier_formula (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (a : AreaMonopoleOneBody B t)
    {k : ℝ → ℂ} (hk : Integrable k volume) :
    (∫ r, k r * ⟪a, areaMonopolePhysicalLogitModularConj B t
      (areaMonopoleFockRealOrbit B t u r)⟫_ℂ ^ n) =
    ∫ p, areaMonopoleFockCoherentDensity B t a (u : AreaMonopoleOneBody B t) p *
      ((Real.exp (-areaMonopoleFockFrequency p / 2) : ℂ) *
        (∫ r, k r * cis (areaMonopoleFockFrequency p * r))) ∂areaMonopoleFockFrequencyMeasure c n := by
  let U := areaMonopoleLogitPhysicalEquiv B t
  let J := areaMonopolePhysicalLogitModularConj B t
  let f (p : ℝ) := conj (U.symm a p) * U.symm (J u) p
  have hf : Integrable f (areaMonopoleLogitMeasure c) := lp_integrable_product _ _
  have hj : U.symm (J u) =ᵐ[areaMonopoleLogitMeasure c]
      fun p => (areaMonopoleLogitHalf p : ℂ) * U.symm u p :=
    (measure_ac_volume c).ae_eq ((areaMonopolePhysicalLogitMulGraph_mem_iff B t _ _ _).mp
      (half_on_real B t u))
  have hphase (r : ℝ) : ⟪a, J (areaMonopoleFockRealOrbit B t u r)⟫_ℂ =
      ∫ p, fockLogitPhase r p * f p ∂areaMonopoleLogitMeasure c := by
    rw [← U.symm.inner_map_map, lp_inner_integral]
    apply integral_congr_ae
    filter_upwards [(measure_ac_volume c).ae_eq (areaMonopoleFockComplementOrbit_ae B t u r), hj] with p hp hq
    change conj (U.symm a p) * U.symm (J (areaMonopoleFockRealOrbit B t u r)) p = fockLogitPhase r p * f p
    rw [hp]
    dsimp only [f]
    rw [hq]
    ring
  change (∫ r, k r * ⟪a, J (areaMonopoleFockRealOrbit B t u r)⟫_ℂ ^ n) = _
  simp_rw [hphase]
  rw [weighted_frequency_integral n hk hf]
  apply integral_congr_ae
  have he : ∀ᵐ p : Fin n → ℝ ∂areaMonopoleFockFrequencyMeasure c n, ∀ j,
      U.symm (J u) (p j) = (areaMonopoleLogitHalf (p j) : ℂ) * U.symm u (p j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => areaMonopoleLogitMeasure c) j).ae hj
  filter_upwards [he] with p hp
  have hx : ∏ j, (areaMonopoleLogitHalf (p j) : ℂ) = (Real.exp (-areaMonopoleFockFrequency p / 2) : ℂ) := by
    rw [← Complex.ofReal_prod]
    congr 1
    unfold areaMonopoleLogitHalf areaMonopoleFockFrequency
    rw [← Real.exp_sum, ← Finset.sum_neg_distrib, Finset.sum_div]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have ha : (∏ j, f (p j)) =
      (∏ j, (areaMonopoleLogitHalf (p j) : ℂ)) * areaMonopoleFockCoherentDensity B t a u p := by
    rw [areaMonopoleFockCoherentDensity, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro j hj'
    unfold f
    rw [hp j]
    ring
  rw [ha, hx]
  ring

set_option maxHeartbeats 800000 in
private theorem trial_pairing (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (a : AreaMonopoleOneBody B t) (s : ℝ) :
    let Y := areaMonopoleFockDualTrial B t u s
    let k := areaScalarDualKernel s
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let w := areaMonopoleFockOccupation B t n a
    let C : ℂ := Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2)
    let g (r : ℝ) := areaMonopolePhysicalLogitModularConj B t (areaMonopoleFockRealOrbit B t u r)
    ⟪w, P (Y x.F.o)⟫_ℂ = C / n.factorial * (∫ r, k r * ⟪a, g r⟫_ℂ ^ n) ∧
      ⟪w, P (Y.adjoint x.F.o)⟫_ℂ =
        ((-1 : ℂ) ^ n * C / n.factorial) * (∫ r, conj (k r) * ⟪a, g r⟫_ℂ ^ n) := by
  intro Y k P w C g
  let V (r : ℝ) := areaMonopoleFockComplementWeyl B t (areaMonopoleFockRealOrbit B t u r)
  have hk : Integrable k volume := areaScalarDualKernel_integrable s
  have hk' : Integrable (fun r => conj (k r)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  have hV (v : x.H.E) : AEStronglyMeasurable (fun r => V r v) volume :=
    (complement_weyl_continuous B t u v).aestronglyMeasurable
  have hV' (v : x.H.E) : AEStronglyMeasurable (fun r => (V r).symm v) volume :=
    (complement_inverse_continuous B t u v).aestronglyMeasurable
  have hY : Y x.F.o = ∫ r, k r • V r x.F.o := rfl
  have hY' : Y.adjoint x.F.o = ∫ r, conj (k r) • (V r).symm x.F.o :=
    areaWeightedOrbit_adjoint_apply V hV k hk x.F.o (hV' x.F.o)
  let L := (innerSL ℂ w).comp P
  constructor
  · change L (Y x.F.o) = _
    rw [hY, ← L.integral_comp_comm (areaWeightedOrbit_integrable V hk _ (hV _)),
      ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change L (k r • V r x.F.o) = _
    rw [map_smul, (complement_vacuum B t u r).1, map_smul]
    change k r * (C * ⟪w, areaMonopoleFockOccupation B t n (g r)⟫_ℂ) = _
    rw [areaMonopoleFockOccupation_inner]
    ring
  · change L (Y.adjoint x.F.o) = _
    rw [hY', ← L.integral_comp_comm (areaWeightedOrbit_integrable (fun r => (V r).symm)
      hk' _ (hV' _)), ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun r => ?_)
    change L (conj (k r) • (V r).symm x.F.o) = _
    rw [map_smul, (complement_vacuum B t u r).2, map_smul]
    change conj (k r) * (C * ⟪w, areaMonopoleFockOccupation B t n (-g r)⟫_ℂ) = _
    rw [areaMonopoleFockOccupation_neg, inner_smul_right, areaMonopoleFockOccupation_inner]
    ring

/-- The actual ordinary commutant trial and its adjoint, tested on every
coherent occupation of the installed scalar Fock factor. The spectral
multipliers are `1 - p_s(ω)` and `(-1)^n s p_s(-ω)`; the coherent
normalizer and factorial are retained. -/
theorem areaMonopoleFockDualTrial_fourier (B : FlatInverse e H I) (t : ℝ) (n : ℕ)
    (u : areaMonopolePhysicalLogitRealSpan B t) (a : AreaMonopoleOneBody B t) {s : ℝ} (hs : 0 < s) :
    let Y := areaMonopoleFockDualTrial B t u s
    let P := x.F.number.P ({(n : ℝ)} : Set ℝ)
    let w := areaMonopoleFockOccupation B t n a
    let C : ℂ := Real.exp (-‖(u : AreaMonopoleOneBody B t)‖ ^ 2 / 2)
    let A := areaMonopoleFockCoherentDensity B t a (u : AreaMonopoleOneBody B t)
    let ν := areaMonopoleFockFrequencyMeasure c n
    ⟪w, P (Y x.F.o)⟫_ℂ = C / n.factorial *
      (∫ p, A p * ((1 - (1 + s * Real.exp (-areaMonopoleFockFrequency p))⁻¹ : ℝ) : ℂ) ∂ν) ∧
    ⟪w, P (Y.adjoint x.F.o)⟫_ℂ = ((-1 : ℂ) ^ n * C / n.factorial) *
      (∫ p, A p * ((s * (1 + s * Real.exp (areaMonopoleFockFrequency p))⁻¹ : ℝ) : ℂ) ∂ν) := by
  intro Y P w C A ν
  let k := areaScalarDualKernel s
  have hk : Integrable k volume := areaScalarDualKernel_integrable s
  have hk' : Integrable (fun r => conj (k r)) volume :=
    hk.norm.mono' (Complex.continuous_conj.comp_aestronglyMeasurable hk.aestronglyMeasurable)
      (ae_of_all _ fun r => by simp)
  obtain ⟨h, h'⟩ := trial_pairing B t n u a s
  refine ⟨h.trans ?_, h'.trans ?_⟩
  · rw [dual_fourier_formula B t n u a hk]
    simp only [k, areaScalarDualKernel_resolvent hs]; rfl
  · rw [dual_fourier_formula B t n u a hk']
    simp only [k, dual_conj_resolvent hs]; rfl

end QG.Scalar.Laboratory
