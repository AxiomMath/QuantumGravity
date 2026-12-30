import QG.Scalar.Scattering.Collision.Angular.MixedChartIntertwine
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Compression powers and their collision series on physical mixed packets. -/

noncomputable section

open Filter MeasureTheory Set NormedSpace
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c}

local instance mixedChartEvolutionPhaseFinite : IsFiniteMeasure phaseTwo := by
  unfold phaseTwo solid
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem mixedChartMeasure_finite_of_compact {S : Set Four} (hS : IsCompact S) :
    mixedChartMeasure (Prod.fst ⁻¹' S) < ⊤ := by
  rw [mixedChartMeasure, Measure.smul_apply, show Prod.fst ⁻¹' S = S ×ˢ (univ : Set Angle) by
    ext z; simp, Measure.prod_prod]
  apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
  exact ENNReal.mul_lt_top (Measure.restrict_le_self S |>.trans_lt hS.measure_lt_top)
    (measure_lt_top _ _)

/-- Powers of the exact bounded compression are the iterated action at
each conserved total. The positive mass floor gives a uniform bound
on each iterate over the fixed compact support. -/
theorem boundedCompression_pow_mixedChart (p : Packets x) (A : CollisionData)
    (full : Bool) (T : Op x.H) {D : ℝ}
    (hT : ∀ {f : Four → Angular} {B : ℝ},
      (∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i)) →
      (∀ P a i, ‖f P a i‖ ≤ B) →
      (∀ P, D < P.1 → f P = 0) →
      Ordered (cartesian c (mixedChartLabel f)) →
      Ordered (cartesian c (mixedChartLabel (mixedChartAction_of_prescription c A full f))) →
      T (p.inject 2 (mixedChartLabel f)) =
        p.inject 2 (mixedChartLabel (mixedChartAction_of_prescription c A full f))) {S : Set Four}
    (hS : IsCompact S) (hcone : S ⊆ futureCone)
    (henergy : ∀ P ∈ S, P.1 ≤ D) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f : Four → Angular} (hm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ P a i, ‖f P a i‖ ≤ B)
    (hzero : ∀ P ∉ S, f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f))) :
    ∀ n : ℕ, (T ^ n) (p.inject 2 (mixedChartLabel f)) =
      p.inject 2 (mixedChartLabel ((mixedChartAction_of_prescription c A full)^[n] f)) ∧
      Ordered (cartesian c (mixedChartLabel ((mixedChartAction_of_prescription c A full)^[n] f))) := by
  obtain ⟨R, hR, hbound⟩ := mixedChartAction_bound_away_zero_of_prescription c A full he hcone hmass
  let F (n : ℕ) : Four → Angular := (mixedChartAction_of_prescription c A full)^[n] f
  have hrec (n : ℕ) : F (n+1) = mixedChartAction_of_prescription c A full (F n) :=
    Function.iterate_succ_apply' (mixedChartAction_of_prescription c A full) n f
  have hspec (n : ℕ) :
      (∀ i, Measurable (fun z : Four × Angle => F n z.1 z.2 i)) ∧
      (∀ P ∉ S, F n P = 0) ∧ ∀ P a j, ‖F n P a j‖ ≤ R ^ n * B := by
    induction n with
    | zero => simpa [F] using And.intro hm (And.intro hzero hb)
    | succ n ih =>
      rw [hrec]
      refine ⟨measurable_mixedChartAction_of_prescription c A full ih.1, ?_, fun P a j => ?_⟩
      · intro P hP
        funext a j
        exact mixedChartAction_eq_zero_of_prescription c A full (fun b i =>
          congrFun (congrFun (ih.2.1 P hP) b) i) a j
      · simpa only [pow_succ', mul_assoc] using hbound (
          mul_nonneg (pow_nonneg hR n) hB) (fun Q hQ b i => congrFun (congrFun (ih.2.1 Q hQ) b) i)
          (fun Q _ => ih.2.2 Q) P a j
  intro n
  induction n with
  | zero => simpa [F] using hf
  | succ n ih =>
    have hs : Ordered (cartesian c (mixedChartLabel (F (n+1)))) := by
      refine mixedChartLabel_ordered_of_bounded c hS.measurableSet
        (mixedChartMeasure_finite_of_compact hS) (hspec (n+1)).1 (hspec (n+1)).2.1
        (hspec (n+1)).2.2 ?_
      intro P hP a
      rw [hrec]
      exact screen_mixedChartAction_of_prescription c A full (hspec n).1 hP ((hspec n).2.2 P) a
    refine ⟨?_, hs⟩
    rw [pow_succ', mul_apply_eq_comp, ih.1]
    change T (p.inject 2 (mixedChartLabel (F n))) =
      p.inject 2 (mixedChartLabel (F (n+1)))
    rw [hrec]
    have hcut (P : Four) (hP : D < P.1) : F n P = 0 :=
      (hspec n).2.1 P (fun h => (not_lt_of_ge (henergy P h)) hP)
    have hs' : Ordered (cartesian c (mixedChartLabel (mixedChartAction_of_prescription c A full (F n)))) := by
      rwa [hrec n] at hs
    exact hT (hspec n).1
      (hspec n).2.2 hcut ih.2 hs'

theorem pairCompression_pow_mixedChart (p : Packets x) (A : CollisionData)
    (g : GeneratorLaw p A false) (hA : A.ratio = ratio) {D : ℝ} {S : Set Four}
    (hS : IsCompact S) (hcone : S ⊆ futureCone)
    (henergy : ∀ P ∈ S, P.1 ≤ D) {e : ℝ} (he : 0 < e)
    (hmass : ∀ P ∈ S, e ≤ c.G * invariantMass P ^ 2 / c.hbar)
    {f : Four → Angular} (hm : ∀ i, Measurable (fun z : Four × Angle => f z.1 z.2 i))
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ P a i, ‖f P a i‖ ≤ B)
    (hzero : ∀ P ∉ S, f P = 0)
    (hf : Ordered (cartesian c (mixedChartLabel f))) :
    ∀ n : ℕ, (pairCompression p A hA D 3 ^ n) (p.inject 2 (mixedChartLabel f)) =
      p.inject 2 (mixedChartLabel ((mixedChartAction c A)^[n] f)) ∧
      Ordered (cartesian c (mixedChartLabel ((mixedChartAction c A)^[n] f))) :=
  boundedCompression_pow_mixedChart p A false (pairCompression p A hA D 3)
    (fun hm hb hcut hf hT => pairCompression_mixedChartAction p A g hA hm hb hcut hf hT)
    hS hcone henergy he hmass hm hB hb hzero hf

/-- The identity term of the unitary exponential cancels exactly.
The coefficient of every remaining power uses the physical Hilbert
pairing of the bounded compression. -/
theorem exponential_inner_sub_one_hasSum (T : Op x.H) (u v : x.H.E) :
    HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      ⟪v, (T ^ (n+1)) u⟫_ℂ)
      ⟪v, (exp (Complex.I • T) - 1) u⟫_ℂ := by
  let L : Op x.H →L[ℂ] ℂ := (innerSL ℂ v).comp (ContinuousLinearMap.apply ℂ x.H.E u)
  have he := L.hasSum (exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I • T))
  have hf : HasSum (fun n : ℕ => (Complex.I ^ n / (n.factorial : ℂ)) *
      ⟪v, (T ^ n) u⟫_ℂ) ⟪v, exp (Complex.I • T) u⟫_ℂ := by
    convert he using 1
    · funext n
      change (Complex.I ^ n / (n.factorial : ℂ)) * ⟪v, (T ^ n) u⟫_ℂ =
        ⟪v, (((n.factorial : ℂ)⁻¹) • (Complex.I • T) ^ n) u⟫_ℂ
      simp only [smul_pow, smul_smul, smul_apply, inner_smul_right, div_eq_inv_mul]
    · rfl
  have hs := (hasSum_nat_add_iff' 1).mpr hf
  change HasSum _ _
  rw [sub_apply, one_apply_eq_self, inner_sub_right]
  simpa using hs
theorem pairCompression_exponential_inner_hasSum (D : ℝ) (p : Packets x)
    (A : CollisionData) (g : GeneratorLaw p A false) (hA : A.ratio = ratio)
    {u v : x.H.E} (hD : boundedEnergy x D u) (hP : mixedPairProjection x u = u) :
    HasSum (fun n : ℕ => (Complex.I ^ (n+1) / ((n+1).factorial : ℂ)) *
      ⟪v, (pairCompression p A hA D 3 ^ (n+1)) u⟫_ℂ)
      ⟪v, (collision x 1 - 1) u⟫_ℂ := by
  rw [sub_apply, collision_mixedPair_exp g hA hD hP, one_smul, ← sub_apply]
  exact exponential_inner_sub_one_hasSum _ _ _

end QG.Scalar.Scattering
