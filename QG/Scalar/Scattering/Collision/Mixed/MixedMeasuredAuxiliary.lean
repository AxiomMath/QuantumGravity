import QG.Scalar.Scattering.Collision.Angular.MixedChartEvolution
import QG.Scalar.Scattering.Collision.Angular.MixedChartSeriesPairing

/-! Physical matrix coefficients of the auxiliary mixed collision unitary. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

local instance mixedMeasuredAuxiliaryPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

private theorem iterate_chart_zero (c : Constants) (A : CollisionData) (full : Bool)
    {f : Four → Angular} {P : Four} (hf : f P = 0) :
    ∀ n, ((mixedChartAction_of_prescription c A full)^[n] f) P = 0 := by
  intro n
  induction n with
  | zero => exact hf
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    funext a i
    exact mixedChartAction_eq_zero_of_prescription c A full (fun b j => congrFun (congrFun ih b) j) a i

/-- The bounded compression exponential is the angular exponential
on the common-total chart, with its identity term removed. The compact
total support stays at positive invariant mass and bounded lab energy. -/
theorem boundedCompression_mixedChart_inner (p : Packets x) (A : CollisionData)
    (full : Bool) (T : Op x.H) {D : ℝ}
    (hT : ∀ {f : Four → Angular} {B : ℝ},
      (∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) →
      (∀ P a i, ‖f P a i‖ ≤ B) → (∀ P, D < P.1 → f P = 0) →
      Ordered (cartesian c (mixedChartLabel f)) →
      Ordered (cartesian c (mixedChartLabel (mixedChartAction_of_prescription c A full f))) →
      T (p.inject 2 (mixedChartLabel f)) =
        p.inject 2 (mixedChartLabel (mixedChartAction_of_prescription c A full f))) {S : Set Four} (hSc : IsCompact S) (hS : S ⊆ futureCone)
    (henergy : ∀ P ∈ S, P.1 ≤ D) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f v : Four → Angular}
    (hfm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hvm : ∀ i, Measurable (fun z : Four × Angle => v z.1 z.2 i))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hfb : ∀ P a i, ‖f P a i‖ ≤ U) (hvb : ∀ P ∈ S, ∀ a i, ‖v P a i‖ ≤ V)
    (hzero : ∀ P ∉ S, f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hv : Ordered (cartesian c (mixedChartLabel v))) :
    ⟪p.inject 2 (mixedChartLabel v), (exp (Complex.I • T) - 1) (p.inject 2 (mixedChartLabel f))⟫_ℂ =
      ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
        angularPair (angularSeries (boostedOrderedSG c A full P)) (f P) (v P) := by
  let k : ℝ := ((2 * Real.pi)^4)⁻¹
  have hk : 0 < k := by dsimp [k]; positivity
  let μ := ENNReal.ofReal k • volume.restrict S
  have hfin : IsFiniteMeasure (volume.restrict S) := ⟨by
    rw [Measure.restrict_apply_univ]
    exact hSc.measure_lt_top⟩
  have hμfin : IsFiniteMeasure μ := Measure.smul_finite _ ENNReal.ofReal_ne_top
  have hμS : ∀ᵐ P ∂μ, P ∈ S := Measure.ae_smul_measure (ae_restrict_mem hSc.measurableSet) _
  let W (w : Four → Angular) := p.inject 2 (mixedChartLabel w)
  have hsum := exponential_inner_sub_one_hasSum T (W f) (W v)
  have hseries := mixedChartSpinPair_angularSeries_hasSum_of_prescription c A full μ hμS hS he hmass
    hV hfm hvm (fun P _ => hfb P) hvb
  have hCoeff (n : ℕ) : ⟪W v, (T ^ n) (W f)⟫_ℂ =
      ∫ P, mixedChartSpinPair ((mixedChartAction_of_prescription c A full)^[n] f) v P ∂μ := by
    let F := (mixedChartAction_of_prescription c A full)^[n] f
    obtain ⟨hcomp, hF⟩ := boundedCompression_pow_mixedChart p A full T hT hSc hS henergy he hmass
      hfm hU hfb hzero hf n
    have hmF := measurable_mixedChartAction_iterate_of_prescription c A full hfm n
    change ⟪W v, (T ^ n) (W f)⟫_ℂ =
      ∫ P, mixedChartSpinPair F v P ∂μ
    rw [show (T ^ n) (W f) = W F from hcomp]
    have hi := integrable_mixedChart_inner c hvm hmF hv hF
    have hi' := (integrable_smul_measure (ENNReal.ofReal_pos.mpr hk).ne'
      ENNReal.ofReal_ne_top).mp hi
    change ⟪p.inject 2 (mixedChartLabel v), p.inject 2 (mixedChartLabel F)⟫_ℂ = _
    rw [inject_mixedChartLabel_inner p hvm hmF hv hF, mixedChartMeasure, integral_smul_measure,
      ENNReal.toReal_ofReal hk.le, integral_prod _ hi']
    rw [show μ = ENNReal.ofReal k • volume.restrict S from rfl, integral_smul_measure,
      ENNReal.toReal_ofReal hk.le]
    congr 1
    exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_futureCone.measurableSet hS
      (fun P hP => by
        change mixedChartSpinPair F v P = 0
        unfold mixedChartSpinPair
        rw [show F P = 0 from iterate_chart_zero c A full (hzero P hP.2) n]
        simp)
  have hsum' : HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      ∫ P, mixedChartSpinPair ((mixedChartAction_of_prescription c A full)^[n+1] f) v P ∂μ)
      ⟪W v, (exp (Complex.I • T) - 1) (W f)⟫_ℂ := by
    convert hsum using 1
    funext n
    rw [hCoeff (n+1)]
  change ⟪W v, (exp (Complex.I • T) - 1) (W f)⟫_ℂ = _
  rw [hsum'.unique hseries]
  rw [show μ = ENNReal.ofReal k • volume.restrict S from rfl, integral_smul_measure,
    ENNReal.toReal_ofReal hk.le]
  congr 1
  symm
  exact setIntegral_eq_of_subset_of_forall_sdiff_eq_zero isOpen_futureCone.measurableSet hS
    (fun P hP => by simp [angularPair, hzero P hP.2])

theorem collision_mixedChart_inner (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {D : ℝ} {S : Set Four} (hSc : IsCompact S) (hS : S ⊆ futureCone)
    (henergy : ∀ P ∈ S, P.1 ≤ D) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f v : Four → Angular}
    (hfm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    (hvm : ∀ i, Measurable (fun z : Four × Angle => v z.1 z.2 i))
    {U V : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V)
    (hfb : ∀ P a i, ‖f P a i‖ ≤ U) (hvb : ∀ P ∈ S, ∀ a i, ‖v P a i‖ ≤ V)
    (hzero : ∀ P ∉ S, f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f)))
    (hv : Ordered (cartesian c (mixedChartLabel v))) :
    ⟪p.inject 2 (mixedChartLabel v), (collision x 1 - 1) (p.inject 2 (mixedChartLabel f))⟫_ℂ =
      ((((2 * Real.pi)^4)⁻¹) : ℝ) • ∫ P in futureCone,
        angularPair (angularSeries (boostedOrderedSG c A false P)) (f P) (v P) := by
  have hD : ∀ P, D < P.1 → f P = 0 :=
    fun P hP => hzero P (fun h => (not_lt_of_ge (henergy P h)) hP)
  obtain ⟨hproj, henergyF⟩ := mixedChartLabel_inject_support p hf hD
  rw [sub_apply, collision_mixedPair_exp g hA henergyF hproj, one_smul, ← sub_apply]
  exact boundedCompression_mixedChart_inner p A false (pairCompression p A hA D 3)
    (fun hm hb hcut hf hT => pairCompression_mixedChartAction p A g hA hm hb hcut hf hT)
    hSc hS henergy he hmass hfm hvm hU hV hfb hvb hzero hf hv

end QG.Scalar.Scattering
