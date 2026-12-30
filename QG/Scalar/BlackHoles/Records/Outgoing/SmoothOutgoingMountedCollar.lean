import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingCollarFourier
import QG.Scalar.BlackHoles.Records.Outgoing.SmoothOutgoingHardProduct

/-! The hard-coordinate test on an ordered scalar product and the
identification of that product with the phased old-vacuum mount. -/

noncomputable section

set_option maxHeartbeats 1500000

open Set Filter MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Topology

namespace QG.Scalar.Records.SmoothOutgoingHard

open ScalarModel ScalarModel.BH QG.Canonical QG.Scalar.Binding
open MovingBlockSymmetrization QG.ScalarModel.BH.Driven Recognition QG.Canonical.BH.Driven
open QG.Scalar.Binding.GlobalRowSpans (SectionEnergyEnclosure)
open QG.Canonical.BindingRanges (scale rowSpan)

private theorem position_measurable (c : Constants) (b : Radius) {g : Shell 8 → ℝ}
    (hg : Measurable g) : Measurable (ReferenceShell.position c b g) := by
  have h : Measurable (fun p : Shell 8 × Shell 8 =>
      cis (c.length * ∑ j, ⟪p.2 j,p.1 j⟫_ℝ) * ReferenceShell.coefficient c b g p.2) := by
    unfold ReferenceShell.coefficient Body.energy frequency cis
    fun_prop (disch := exact hg)
  exact (h.stronglyMeasurable.integral_prod_right').measurable.const_mul _

/-- After ordered-band extraction, the hard-coordinate test on a unit
filling, marker and reference factor is exactly the isolated squared
collar mass. The other factor may be Hilbert-valued. -/
theorem hard_collar_product {W E : Type*} [MeasurableSpace W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure W) [SFinite μ] (c : Constants) (b : Radius) (m η : ℝ)
    {f : W → E} (hf : AEMeasurable (fun z => ‖f z‖) μ)
    (hunit : ∫⁻ z, ENNReal.ofReal (‖f z‖ ^ 2) ∂μ = 1)
    {g : Shell 8 → ℝ} (hg : Measurable g) :
    let C := {y : Shell 8 | ∃ i, η ≤ |‖y i‖/m-b.b|}
    (∫⁻ z : W × Shell 8, ENNReal.ofReal (‖ReferenceShell.position c b g z.2 • f z.1‖ ^ 2)
      ∂μ.prod (volume.restrict C)) = ReferenceShell.collarTail c b m η g := by
  dsimp only
  let C := {y : Shell 8 | ∃ i, η ≤ |‖y i‖/m-b.b|}
  have hx : Measurable (fun y => ENNReal.ofReal (‖ReferenceShell.position c b g y‖ ^ 2)) :=
    ((position_measurable c b hg).norm.pow_const 2).ennreal_ofReal
  simp_rw [norm_smul, mul_pow, ENNReal.ofReal_mul (sq_nonneg _)]
  simp_rw [mul_comm (ENNReal.ofReal (‖ReferenceShell.position c b g _‖ ^ 2))]
  rw [lintegral_prod_mul (hf.pow_const 2).ennreal_ofReal hx.aemeasurable, hunit, one_mul]
  rfl

/-- The isolated rapid estimate carries over to the ordered product
with a normalized, possibly reference-valued complementary factor. -/
theorem hard_collar_product_rapid {W E : Type*} [MeasurableSpace W]
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (μ : Measure W) [SFinite μ] (c : Constants) (b : Radius)
    {g : ℝ → Shell 8 → ℝ} {f : ℝ → W → E}
    (hlocal : ReferenceShell.Localized c b g)
    (hf : ∀ᶠ m in atTop, AEMeasurable (fun z => ‖f m z‖) μ ∧
      (∫⁻ z, ENNReal.ofReal (‖f m z‖ ^ 2) ∂μ) = 1)
    (hg : ∀ᶠ m in atTop, Measurable (g m)) :
    ∀ η r : ℝ, 0 < η → 0 < r → ∀ᶠ m in atTop,
      let C := {y : Shell 8 | ∃ i, η ≤ |‖y i‖/m-b.b|}
      (∫⁻ z : W × Shell 8, ENNReal.ofReal (‖ReferenceShell.position c b (g m) z.2 • f m z.1‖ ^ 2)
        ∂μ.prod (volume.restrict C)) ≤ ENNReal.ofReal (m ^ (-r)) := by
  intro η r hη hr
  filter_upwards [hf,hg,hlocal.2 η r hη hr] with m ⟨hm,hn⟩ hg htail
  exact (hard_collar_product μ c b m η hm hn hg).le.trans htail

private theorem hard_phase_eq_coefficient (c : Constants) (b : Radius) (g : Shell 8 → ℝ) :
    (fun k => outgoingHardPhaseSymbol b.b (Body.energy c k) * (g k : ℂ)) =
      ReferenceShell.coefficient c b g := by
  funext k
  have harg : b.b / 2 * Body.energy c k ^ 2 = b.b * Body.energy c k ^ 2 / 2 := by ring
  simp only [outgoingHardPhaseSymbol, wave, ReferenceShell.coefficient, cis, harg]

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- The admitted scalar filling and marker mount the exact canonical
phased hard factor in the ordered section. -/
theorem mount_centered_hard_factor {l m first : ℕ} {R : ℝ} {U : Set ℝ}
    (T : Sides x R) {old : T.O.E} (hold : ‖old‖ = 1)
    {blank : T.Z.E} (hblank : T.divide.pair old blank = x.o)
    {v : x.H.E} {ζ : Space3 → ℂ} {F : Shell l → ℂ} {g : Shell 8 → ℝ}
    (E : SectionEnergyEnclosure p x (p.κ ^ (-8 / 3 : ℝ)) first)
    (hm : max 1024 first ≤ m) (ha : 0 < scale m)
    (hmark : R ^ (-7 / 8 : ℝ) ≤ (scale m) ^ (-1 / 2 : ℝ) -
      (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (hoffF : ∀ y, F y ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (y i))
    (hoffH : ∀ k, g k ≠ 0 → ∀ i, R ^ (-7 / 8 : ℝ) < frequency c (k i))
    (hF : ∀ y, F y ≠ 0 → ∀ i, frequency c (y i) ∉ Body.hardBand (scale m))
    (hH : ∀ k, g k ≠ 0 → ∀ i, frequency c (k i) ∈ Body.hardBand (scale m))
    (hzero : ∀ j, j ≠ (l + 8) + 3 → x.F.wave j v =ᵐ[volume] 0)
    (hwave : x.F.wave ((l + 8) + 3) v =ᵐ[volume]
      Body.sectionWave p x (scale m) false true U
        (scalarResidual (fun q => sectionNormalization l * ζ q) F (fun k => (g k : ℂ))))
    (allowed : ∀ q y k, ζ q ≠ 0 → F y ≠ 0 → g k ≠ 0 →
      Body.row p c (scale m) false true q (Fin.append y k) (vacancyScalarSpin (l + 8)) ∧
      Body.price p c (scale m) true (Fin.append y k) ∈ U) :
    ∃ w : T.Z.E, ‖w‖ = ‖v‖ ∧ T.divide.pair old w = outgoingHardPhase x m b.b v ∧
      T.divide.pair old w ∈ rowSpan x p m false U ∧
      (outgoingBodyFrequency x R).P (Ioi (2 * p.κ ^ (-8 / 3 : ℝ) * (scale m) ^ (5 / 3 : ℝ)))
        (T.divide.pair old w) = 0 ∧
      x.F.wave ((l + 8) + 3) (T.divide.pair old w) =ᵐ[volume]
        assemble (n := l) (h := 8) (l := 3) (orderedScalarProduct c (scale m) ζ F (ReferenceShell.coefficient c b g)) := by
  have hoffH' (k : Shell 8) (hk : (g k : ℂ) ≠ 0) := hoffH k (by exact_mod_cast hk)
  have hH' (k : Shell 8) (hk : (g k : ℂ) ≠ 0) := hH k (by exact_mod_cast hk)
  obtain ⟨w,hn,hp,hr,hcap,hw⟩ :=
    mount_scalarProduct T hold hblank b.b E hm ha hmark hoffF hoffH' hF hH' hzero hwave
  rw [hard_phase_eq_coefficient] at hw
  have hallow (q : Space3) (y : Shell l) (k : Shell 8)
      (hq : ζ q ≠ 0) (hy : F y ≠ 0) (hk : ReferenceShell.coefficient c b g k ≠ 0) :=
    allowed q y k hq hy (fun h => hk (by simp [ReferenceShell.coefficient, h]))
  exact ⟨w,hn,hp,hr,hcap,hw.trans (ae_of_all _
    (congrFun (sectionWave_eq_assemble_scalarProduct (x := x) hallow)))⟩

end QG.Scalar.Records.SmoothOutgoingHard
