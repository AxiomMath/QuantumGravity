import QG.Scalar.Scattering.Radial.RadialSchurProduct
import QG.Scalar.Scattering.Radial.RadialEnergyScalarGraph
import QG.Scalar.Scattering.Radial.RadialProductFree

/-! Energy-graph intertwining in the spectator and log-mass product. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The exact relative commutator may depend measurably on momentum and spectator energy. -/
def radialEnergyProductKernel (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ) : RadialSchurKernel X where
  value s x y := radialEnergyCommuteKernel ϑ width (v s) (S s) a x y
  measurable := (measurable_radialEnergyCommuteKernel ϑ width hv hS a).complex_ofReal
  entryBound := radialEnergyCommuteEntryBound B a
  entryBound_nonneg := radialEnergyCommuteEntryBound_nonneg hB a
  entry_le s x y := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    refine (abs_radialEnergyCommuteKernel_le ϑ hw hB hcut (v s) (hS₀ s) a x y).trans ?_
    by_cases hy : y ∈ Icc (x-1) (x+1)
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy]
      exact radialEnergyCommuteEntryBound_nonneg hB a
  schurBound := radialEnergyCommuteSchurBound width B a
  schurBound_nonneg := radialEnergyCommuteSchurBound_nonneg hw hB a
  row_le s x := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (radialEnergyCommuteKernel_schur ϑ hw hB hcut (v s) (hS₀ s) a).1 x
  col_le s y := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using
      (radialEnergyCommuteKernel_schur ϑ hw hB hcut (v s) (hS₀ s) a).2 y

/-- Relative bounded commutator on the spectator and log-mass product. -/
def radialEnergyProductCommute (μ : Measure X) (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ) :
    RadialProductL2 μ →L[ℂ] RadialProductL2 μ :=
  (radialEnergyProductKernel ϑ hw hB hcut hv hS hS₀ a).operator μ

theorem norm_radialEnergyProductCommute_le (μ : Measure X) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    {v : X → Space3} {S : X → ℝ} (hv : Measurable v) (hS : Measurable S)
    (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ) :
    ‖radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a‖ ≤ radialEnergyCommuteSchurBound width B a :=
  (radialEnergyProductKernel ϑ hw hB hcut hv hS hS₀ a).norm_operator_le μ

theorem radialEnergyProductCommute_ae (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ) (f : RadialProductL2 μ) :
    radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a f =ᵐ[μ.prod volume]
      fun z => ∫ y, (radialEnergyCommuteKernel ϑ width (v z.1) (S z.1) a z.2 y : ℂ) * f (z.1,y) :=
  (radialEnergyProductKernel ϑ hw hB hcut hv hS hS₀ a).operator_ae f

/-- A graph pair for multiplication by the exact spectator-inclusive energy power. -/
def RadialEnergyProductGraph (ϑ : Cutoff) (v : X → Space3) (S : X → ℝ) (a : ℝ)
    (f g : RadialProductL2 μ) : Prop :=
  g =ᵐ[μ.prod volume] fun z => ((radialEnergy ϑ (v z.1) (S z.1) z.2 ^ a : ℝ) : ℂ) * f z

private theorem measurable_radialEnergyPower (ϑ : Cutoff) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (a : ℝ) :
    Measurable (fun z : X × ℝ => ((radialEnergy ϑ (v z.1) (S z.1) z.2 ^ a : ℝ) : ℂ)) := by
  unfold radialEnergy momentumAt massAt
  fun_prop

/-- The exact fixed or star product carrier preserves the full multiplication graph. -/
theorem radialEnergyProduct_graph (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ)
    {f g : RadialProductL2 μ} (hg : RadialEnergyProductGraph ϑ v S a f g) :
    RadialEnergyProductGraph ϑ v S a (radialProductOperator μ (radialWidthOperator ϑ width) f)
      ((radialProductOperator μ (radialWidthOperator ϑ width) +
        radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a) g) := by
  let T := radialWidthOperator ϑ width
  let P := radialProductOperator μ T
  let C := radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a
  have hG := ae_ae_eq_curry_of_prod hg
  have hC := ae_ae_eq_curry_of_prod (radialEnergyProductCommute_ae ϑ hw hB hcut hv hS hS₀ a g)
  have hA := ae_ae_eq_curry_of_prod (Lp.coeFn_add (P g) (C g))
  change (P g + C g : RadialProductL2 μ) =ᵐ[μ.prod volume]
    fun z => ((radialEnergy ϑ (v z.1) (S z.1) z.2 ^ a : ℝ) : ℂ) * P f z
  refine (ae_prod_iff_ae_ae (measurableSet_eq_fun (Lp.stronglyMeasurable (P g + C g)).measurable
    ((measurable_radialEnergyPower ϑ hv hS a).mul (Lp.stronglyMeasurable (P f)).measurable))).2 ?_
  filter_upwards [ae_radialSection_coe (Lp.memLp f), ae_radialSection_coe (Lp.memLp g),
    ae_radialSection_coe (Lp.memLp (P f)), ae_radialSection_coe (Lp.memLp (P g)),
    ae_radialProductOperator_section T f, ae_radialProductOperator_section T g, hG, hC, hA]
      with s hfi hgi hfo hgo hfT hgT hG hC hA
  have hgraph : radialSection g s =ᵐ[volume] fun y =>
      ((radialEnergy ϑ (v s) (S s) y ^ a : ℝ) : ℂ) * radialSection f s y := by
    filter_upwards [hG, hfi, hgi] with y hy hfy hgy
    exact hgy.trans (hy.trans (congrArg (((radialEnergy ϑ (v s) (S s) y ^ a : ℝ) : ℂ) * ·) hfy.symm))
  have hscalar := radialEnergyScalar_weighted_ae ϑ hw hB hcut (v s) (hS₀ s) a _ _ hgraph
  rw [hfT] at hfo
  rw [hgT] at hgo
  filter_upwards [hscalar, hfo, hgo, hC, hA] with x hx hfx hgx hcx hax
  change (P g + C g : RadialProductL2 μ) (s,x) = P g (s,x) + C g (s,x) at hax
  change C g (s,x) = ∫ y, (radialEnergyCommuteKernel ϑ width (v s) (S s) a x y : ℂ) * g (s,y) at hcx
  change ((radialEnergy ϑ (v s) (S s) x ^ a : ℝ) : ℂ) * T (radialSection f s) x = _ at hx
  change (P g + C g : RadialProductL2 μ) (s,x) =
    ((radialEnergy ϑ (v s) (S s) x ^ a : ℝ) : ℂ) * P f (s,x)
  rw [hax, ← hfx, ← hgx, hcx, hx]
  congr 1
  apply integral_congr_ae
  exact hgi.mono fun y hy => congrArg ((radialEnergyCommuteKernel ϑ width (v s) (S s) a x y : ℂ) * ·) hy.symm

/-- The graph image is bounded by the sum of the unweighted and exact Schur bounds. -/
theorem norm_radialEnergyProduct_graphOperator_le (μ : Measure X) (ϑ : Cutoff) {width : Option ℝ}
    (hw : WidthValid width) {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B)
    {v : X → Space3} {S : X → ℝ} (hv : Measurable v) (hS : Measurable S)
    (hS₀ : ∀ s, 0 ≤ S s) (a : ℝ) :
    ‖radialProductOperator μ (radialWidthOperator ϑ width) +
        radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a‖ ≤
      ‖radialWidthOperator ϑ width‖ + radialEnergyCommuteSchurBound width B a :=
  (norm_add_le _ _).trans (add_le_add (norm_radialProductOperator_le _)
    (norm_radialEnergyProductCommute_le μ ϑ hw hB hcut hv hS hS₀ a))

/-- Free phase multiplication acts identically on both components of the graph. -/
theorem RadialEnergyProductGraph.phase (ϑ : Cutoff) {v : X → Space3} (hv : Measurable v)
    {S : X → ℝ} {a : ℝ} {f g : RadialProductL2 μ} (hg : RadialEnergyProductGraph ϑ v S a f g)
    (t : ℝ) : RadialEnergyProductGraph ϑ v S a
      (productRadialPhase ϑ hv t f) (productRadialPhase ϑ hv t g) := by
  filter_upwards [hg, productRadialPhase_ae ϑ hv t f, productRadialPhase_ae ϑ hv t g]
    with z hz hf hg'
  rw [hg', hz, hf]
  exact mul_left_comm _ _ _

/-- The free conjugate preserves the same graph with the conjugated bounded graph operator. -/
theorem radialEnergyProduct_graph_freeConjugate (ϑ : Cutoff) {width : Option ℝ} (hw : WidthValid width)
    {B : ℝ} (hB : 0 ≤ B) (hcut : ∀ z, |ϑ.value z| ≤ B) {v : X → Space3} {S : X → ℝ}
    (hv : Measurable v) (hS : Measurable S) (hS₀ : ∀ s, 0 ≤ S s) (a t : ℝ)
    {f g : RadialProductL2 μ} (hg : RadialEnergyProductGraph ϑ v S a f g) :
    RadialEnergyProductGraph ϑ v S a
      (productRadialConjugate ϑ hv (radialWidthOperator ϑ width) t f)
      (productRadialPhase ϑ hv (-t)
        ((radialProductOperator μ (radialWidthOperator ϑ width) +
          radialEnergyProductCommute μ ϑ hw hB hcut hv hS hS₀ a)
            (productRadialPhase ϑ hv t g))) :=
  (radialEnergyProduct_graph ϑ hw hB hcut hv hS hS₀ a (hg.phase ϑ hv t)).phase ϑ hv (-t)

end QG.Scalar.Scattering
