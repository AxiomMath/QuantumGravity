import QG.Scalar.Geometry.MassVariation.MassRayCoefficientBounds
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Strong continuity of spatial translations in the multiplier norms. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel

variable {E : Type*} [NormedAddCommGroup E]

def multiplierTranslate {p : ℝ≥0∞} (s : Space3) (F : Lp E p (volume : Measure Space3)) :
    Lp E p (volume : Measure Space3) :=
  Lp.compMeasurePreserving (· + s) (measurePreserving_add_right volume s) F

theorem multiplierTranslate_ae {p : ℝ≥0∞} (s : Space3)
    (F : Lp E p (volume : Measure Space3)) :
    ⇑(multiplierTranslate s F) =ᵐ[volume] fun x => F (x + s) :=
  Lp.coeFn_compMeasurePreserving F (measurePreserving_add_right volume s)

/-- Lebesgue translations are strongly continuous for every finite
multiplier exponent. -/
theorem continuous_multiplierTranslate_of_ne_top {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞)
    (F : Lp E p (volume : Measure Space3)) :
    Continuous (fun s => multiplierTranslate s F) := by
  let g (s : Space3) : C(Space3,Space3) := ⟨(· + s), continuous_id.add continuous_const⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry (f := g) (continuous_snd.add continuous_fst)
  exact continuous_const.compMeasurePreservingLp hg
    (fun s => measurePreserving_add_right volume s) hp

/-- At exponent infinity uniform continuity of the physical
representative gives norm continuity of its translates. -/
theorem continuous_multiplierTranslate_top (F : Lp E ∞ (volume : Measure Space3))
    {f : Space3 → E} (hf : ⇑F =ᵐ[volume] f) (hc : UniformContinuous f) :
    Continuous (fun s => multiplierTranslate s F) := by
  rw [Metric.continuous_iff]
  intro s ε hε
  obtain ⟨η, hη, hu⟩ := Metric.uniformContinuous_iff.mp hc (ε/2) (half_pos hε)
  refine ⟨η, hη, fun t ht => ?_⟩
  rw [dist_eq_norm, Lp.norm_def]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [eLpNorm_exponent_top (Lp.memLp _).aestronglyMeasurable]
  have htranslate (y : Space3) :
      ⇑(multiplierTranslate y F) =ᵐ[volume] fun x => f (x+y) :=
    (multiplierTranslate_ae y F).trans
      (hf.comp_tendsto (measurePreserving_add_right volume y).quasiMeasurePreserving.tendsto_ae)
  have hbound : ∀ᵐ x ∂volume, ‖(multiplierTranslate t F - multiplierTranslate s F) x‖ ≤ ε/2 := by
    filter_upwards [Lp.coeFn_sub (multiplierTranslate t F) (multiplierTranslate s F),
      htranslate t, htranslate s] with x hsub h₁ h₂
    rw [hsub, Pi.sub_apply, h₁, h₂, ← dist_eq_norm]
    exact (hu (by simpa only [dist_add_left] using ht)).le
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (eLpNormEssSup_le_of_ae_bound hbound)).trans_eq
    (ENNReal.toReal_ofReal (half_pos hε).le)

end QG.Scalar.Geometry.Dirichlet
