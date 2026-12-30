import QG.Scalar.Fields.Transfers.MovingOrderedWaitCollisionComplementCount
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Exact normalized restriction of the annular column to a distinguished
hard pattern in the complementary coordinates. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Fields

open ScalarModel Scattering

variable {p q : ℕ} {V W : Set Space3}

private def complementPatternEvent (W : Set Space3) (I : Finset (Fin q)) :
    Set (Shell p × Shell q) :=
  Prod.snd ⁻¹' trialActivePattern W I

def complementCountEvent (W : Set Space3) (m : ℕ) :
    Set (Shell p × Shell q) :=
  {z | (trialActiveLegs W z.2).card = m}

/-- The normalized column on one hard pattern. Its weight accounts
only for permutations of the complement of the participating annulus. -/
def movingOrderedWait_collisionComplementInput {H : Hilbert} {h₀ : ℝ}
    (F : Fock H h₀) (hV : MeasurableSet V) (I : Finset (Fin q)) :
    H.E →L[ℂ] Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2
      ((trialAnnularMeasure V p q).restrict (complementPatternEvent (p := p) W I)) :=
  ((Real.sqrt (q.choose I.card : ℝ)) : ℂ) •
    (LpToLpRestrictCLM _ _ ℂ _ 2 (complementPatternEvent W I)).comp
      (trialAnnularFockLabelledInput F hV p q)

private theorem LpToLpRestrictCLM_enorm_sq {X E : Type*} [MeasurableSpace X]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure X} (S : Set X)
    (u : Lp E 2 μ) :
    ‖LpToLpRestrictCLM X E ℂ μ 2 S u‖ₑ^2 = ∫⁻ x in S, ‖u x‖ₑ^2 ∂μ := by
  let v := LpToLpRestrictCLM X E ℂ μ 2 S u
  change ‖v‖ₑ^2 = _
  rw [Lp.enorm_def]
  have hv := eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num)
    (Lp.aestronglyMeasurable v)
  rw [show eLpNorm v 2 (μ.restrict S) ^ (2 : ℕ) =
    ∫⁻ x, ‖v x‖ₑ ^ (2 : ℕ) ∂μ.restrict S from by
      simpa only [NNReal.coe_ofNat, ENNReal.coe_ofNat,
        ← ENNReal.rpow_natCast, Nat.cast_ofNat] using hv]
  exact lintegral_congr_ae ((LpToLpRestrictCLM_coeFn ℂ S u).mono
    fun _ hx => congrArg (fun a : E => ‖a‖ₑ^2) hx)

/-- The norm on the normalized distinguished pattern equals the entire
hard-count norm of the same physical annular column. -/
theorem movingOrderedWait_collisionComplementInput_norm {H : Hilbert} {h₀ : ℝ}
    (F : Fock H h₀) (hV : MeasurableSet V) (hW : MeasurableSet W)
    (I : Finset (Fin q)) (v : H.E) :
    ‖movingOrderedWait_collisionComplementInput (p := p) (W := W) F hV I v‖ =
      ‖LpToLpRestrictCLM _ _ ℂ _ 2 (complementCountEvent (p := p) (q := q) W I.card)
        (trialAnnularFockLabelledInput F hV p q v)‖ := by
  let u := trialAnnularFockLabelledInput F hV p q v
  let a := LpToLpRestrictCLM _ _ ℂ _ 2 (complementPatternEvent W I) u
  let d := LpToLpRestrictCLM _ _ ℂ _ 2 (complementCountEvent (p := p) (q := q) W I.card) u
  change ‖((Real.sqrt (q.choose I.card : ℝ)) : ℂ) • a‖ = ‖d‖
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt (by positivity)]
  have h := movingOrderedWait_collisionComplement_count_norm F hV hW p q I v
  change (∫⁻ z in complementCountEvent W I.card, ‖u z‖ₑ^2 ∂trialAnnularMeasure V p q) =
    (q.choose I.card : ℝ≥0∞) *
      ∫⁻ z in complementPatternEvent W I, ‖u z‖ₑ^2 ∂trialAnnularMeasure V p q at h
  rw [← LpToLpRestrictCLM_enorm_sq, ← LpToLpRestrictCLM_enorm_sq] at h
  change ‖d‖ₑ^2 = (q.choose I.card : ℝ≥0∞) * ‖a‖ₑ^2 at h
  simpa only [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_natCast, toReal_enorm]
    using (congrArg ENNReal.toReal h).symm


/-- Cartesian measure on the active soft annulus, the hard list and the
inactive soft list, in that order. -/
def movingOrderedWait_collisionCartesianMeasure (V : Set Space3) (h r : ℝ) (p b d : ℕ) :
    Measure (Shell p × (Shell b × Shell d)) :=
  let W := movingOrderedWait_softBand h r
  (volume.restrict (trialLegSet V p)).prod
    ((volume.restrict (trialLegSet Wᶜ b)).prod (volume.restrict (trialLegSet (W \ V) d)))

private def collisionComplementAppend (p b d : ℕ) : Shell p × (Shell b × Shell d) ≃ᵐ
    Shell p × Shell (b+d) :=
  (MeasurableEquiv.refl (Shell p)).prodCongr (trialAnnularAppend b d)

private theorem collisionComplementAppend_preserving (hV : MeasurableSet V) (h r : ℝ)
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) :
    let W := movingOrderedWait_softBand h r
    MeasurePreserving (collisionComplementAppend p b d)
      (movingOrderedWait_collisionCartesianMeasure V h r p b d)
      ((trialAnnularMeasure V p (b+d)).restrict (complementPatternEvent Wᶜ (trialAnnularPattern b d))) := by
  intro W
  have hProd := (MeasurePreserving.id (volume.restrict (trialLegSet V p))).prod
    (movingOrderedWait_collisionComplement_measure hV h r hSoft b d)
  rw [trialAnnularMeasure, complementPatternEvent, show
    (Prod.snd : Shell p × Shell (b+d) → Shell (b+d)) ⁻¹' trialActivePattern Wᶜ (trialAnnularPattern b d) =
      univ ×ˢ (trialActivePattern Wᶜ (trialAnnularPattern b d)) by ext; simp,
    ← Measure.prod_restrict, Measure.restrict_univ,
    Measure.restrict_restrict (trialActivePattern_measurable
      (movingOrderedWait_softBand_measurable h r).compl (trialAnnularPattern b d)), inter_comm]
  exact hProd

/-- The physical annular input with its hard factor written on the
unmodified three-list Cartesian measure. -/
def movingOrderedWait_collisionCartesianInput {H : Hilbert} {h₀ : ℝ}
    (F : Fock H h₀) (hV : MeasurableSet V) (h r : ℝ)
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) :
    H.E →L[ℂ] Lp (EuclideanSpace ℂ (Spins p × Spins (b+d))) 2
      (movingOrderedWait_collisionCartesianMeasure V h r p b d) :=
  (Lp.compMeasurePreservingₗᵢ ℂ (collisionComplementAppend p b d)
    (collisionComplementAppend_preserving hV h r hSoft p b d)).toContinuousLinearMap.comp
      (movingOrderedWait_collisionComplementInput (W := (movingOrderedWait_softBand h r)ᶜ)
        F hV (trialAnnularPattern b d))

theorem movingOrderedWait_collisionCartesianInput_norm {H : Hilbert} {h₀ : ℝ}
    (F : Fock H h₀) (hV : MeasurableSet V) (h r : ℝ)
    (hSoft : V ⊆ movingOrderedWait_softBand h r) (p b d : ℕ) (v : H.E) :
    ‖movingOrderedWait_collisionCartesianInput F hV h r hSoft p b d v‖ =
      ‖LpToLpRestrictCLM _ _ ℂ _ 2
        (complementCountEvent (p := p) (q := b+d) (movingOrderedWait_softBand h r)ᶜ b)
        (trialAnnularFockLabelledInput F hV p (b+d) v)‖ := by
  rw [movingOrderedWait_collisionCartesianInput, ContinuousLinearMap.comp_apply,
    LinearIsometry.coe_toContinuousLinearMap, LinearIsometry.norm_map,
    movingOrderedWait_collisionComplementInput_norm F hV (movingOrderedWait_softBand_measurable h r).compl,
    card_trialAnnularPattern]


end QG.Scalar.Fields
