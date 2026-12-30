import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossing
import QG.Scalar.Scattering.Collision.Generators.DuhamelSmoothStrongLimit
import QG.Scalar.Scattering.Collision.Angular.MixedAngularUniformJets

/-! The normalized two-crossing correction on the common log chart. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private measurable_physicalMixedDeflectionWeight norm_physicalMixedDeflectionWeight_le
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
open private exp_log_price_half from QG.Scalar.Scattering.Collision.Angular.MixedAngularUniformJets

local notation "Column" => Lp ℂ 2 (angularPhase.prod angularPhase)

/-- The normalized full two-crossing correction. -/
def mixedLogCrossing (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
      (restTrialPoint c x).property)) (x : ℝ) : Column :=
  Real.exp (-(5/2)*x) • fixedTotalPhysicalMixedDuhamel A c β hβ (restTrialPoint c x) (G x)
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable (by norm_num : (0 : ℝ) ≤ 2)
    (ae_of_all _ norm_physicalMixedDeflectionWeight_le)

private theorem exists_halfExp_logPower_bound (p : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ x ≤ 0, Real.exp (x/2) * (1+|x|)^p ≤ C := by
  obtain ⟨C,hC,hP⟩ := exp_log_price_half p
  refine ⟨C,hC,?_⟩
  intro x hx
  apply (mul_le_mul_iff_right₀ (Real.exp_pos (x/2))).mp
  calc
    Real.exp (x/2) * (Real.exp (x/2) * (1+|x|)^p) = Real.exp x * (1+|x|)^p := by
      rw [← mul_assoc, ← Real.exp_add, add_halves]
    _ ≤ Real.exp x * (1+|x|)^p * (1+(Real.log (2/Real.exp x))^2) :=
      le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (sq_nonneg _))
    _ ≤ C * Real.exp (x/2) := hP x (Real.exp_le_one_iff.mpr hx)
    _ = Real.exp (x/2) * C := mul_comm _ _

set_option maxHeartbeats 1300000 in
/-- The weighted strong limit is smooth, with normalized bounds uniform
in the endpoint profile, middle family, and open germ. -/
theorem exists_mixedLogCrossing_jets {A : CollisionData} {c : Constants}
    {SExit : Set ℝ} (hneg : ∀ x ∈ SExit, x < 0)
    (CE : ℕ → ℝ) (pE : ℕ → ℕ) (D : ℕ → ℝ) :
    ∃ L : ℕ → ℝ, (∀ k, 0 ≤ L k) ∧
      ∀ {β : ℝ → ℝ} {hβ : ContinuousOn β (Ioi 0)}
        {T : ∀ x : ℝ, ℕ → Op (fixedTotalOccupationSumHilbert (restTrialPoint c x)
          (restTrialPoint c x).property)}
        {G : ∀ x : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c x)
          (restTrialPoint c x).property)}
        {V : Set ℝ}, IsOpen V → V ⊆ SExit →
        MixedTimedEnds A c β hβ SExit CE pE → MixedTimedMiddle c V T G D →
        ContDiffOn ℝ ∞ (mixedLogCrossing A c β hβ G) V ∧
        ∀ k, ∀ x ∈ V, ∀ i ≤ k, ‖iteratedDeriv i (mixedLogCrossing A c β hβ G) x‖ ≤ L k := by
  let p (k : ℕ) := pE k + pE k
  choose H hH hExp using fun k => exists_halfExp_logPower_bound (p k)
  let Q (k : ℕ) :=
    max 0 (((2 : ℝ)^(k+k) * D k * CE k * CE k * mixedDuhamelMeasure.real univ) * 2)
  let B (k : ℕ) (x : ℝ) := Q k * Real.exp (3*x) * (1+|x|)^(p k)
  let C (k : ℕ) := ∑ j ∈ Finset.range (k+1), Q j * H j
  have hQ (j : ℕ) : 0 ≤ Q j := le_max_left _ _
  have hC (k : ℕ) : 0 ≤ C k := Finset.sum_nonneg fun j _ => mul_nonneg (hQ j) (hH j)
  let L (k : ℕ) := (7/2 : ℝ)^k * C k
  have hL (k : ℕ) : 0 ≤ L k := mul_nonneg (by positivity) (hC k)
  refine ⟨L,hL,?_⟩
  intro β hβ T G V hV hIn hEnds hMiddle
  let hm : AEStronglyMeasurable physicalMixedDeflectionWeight (angularPhase.prod angularPhase) :=
    measurable_physicalMixedDeflectionWeight.aestronglyMeasurable
  let h2 : (0 : ℝ) ≤ 2 := by norm_num
  let hb : ∀ᵐ z ∂(angularPhase.prod angularPhase), ‖physicalMixedDeflectionWeight z‖ ≤ 2 :=
    ae_of_all _ norm_physicalMixedDeflectionWeight_le
  let F : ℕ → ℝ → Column := fixedTotalTimedCrossingCut A c β hβ T hm h2 hb
  let f (x : ℝ) : Column :=
    fixedTotalPhysicalMixedDuhamel A c β hβ (restTrialPoint c x) (G x) hm h2 hb
  have hCut := fixedTotalTimedCrossingCut_logJets hV (fun _ hx => hIn hx) hEnds hMiddle hm h2 hb
  have hB (j : ℕ) : ContinuousOn (B j) V := by
    dsimp only [B]
    fun_prop
  have hBound (N j : ℕ) (x : ℝ) (hx : x ∈ V) : ‖iteratedDeriv j (F N) x‖ ≤ B j x := by
    refine (hCut.2.2 N j x hx).trans ?_
    dsimp only [B, Q, p]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)) (by positivity)
  obtain ⟨hSmooth,hLimit⟩ := contDiffOn_duhamelJetStrongLimit hV F f B
    (fun N => contDiffOn_infty.mpr (hCut.1 N)) hB hBound hCut.2.1
  have hScale : ContDiffOn ℝ ∞ (fun x : ℝ => Real.exp (-(5/2)*x)) V := by fun_prop
  refine ⟨hScale.smul hSmooth,?_⟩
  intro k x hx i hi
  have hGrowth (j : ℕ) (hj : j ≤ k) :
      ‖iteratedDeriv j f x‖ ≤ C k * Real.exp ((5/2 : ℝ)*x) := by
    have hS : Q j * H j ≤ C k :=
      Finset.single_le_sum (fun l _ => mul_nonneg (hQ l) (hH l))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
    have he : Real.exp (3*x) = Real.exp (x/2) * Real.exp ((5/2 : ℝ)*x) := by
      rw [← Real.exp_add]
      congr 1
      ring
    calc
      _ ≤ B j x := (hLimit j x hx).2
      _ = Q j * (Real.exp (x/2) * (1+|x|)^(p j)) * Real.exp ((5/2 : ℝ)*x) := by
        dsimp only [B]
        rw [he]
        ring
      _ ≤ Q j * H j * Real.exp ((5/2 : ℝ)*x) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (hExp j x (hneg x (hIn hx)).le) (hQ j)) (Real.exp_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hS (Real.exp_nonneg _)
  change ‖iteratedDeriv i (fun y => Real.exp (-(5/2)*y) • f y) x‖ ≤ L k
  refine (norm_iteratedDeriv_exp_smul_on hV
    (hSmooth.of_le (by simp : (i : WithTop ℕ∞) ≤ ∞)) hx (-(5/2))
    (fun j hj => hGrowth j (hj.trans hi))).trans ?_
  have he : Real.exp (-(5/2)*x) * Real.exp ((5/2 : ℝ)*x) = 1 := by
    rw [← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]
  rw [show |-(5/2 : ℝ)|+1 = 7/2 by norm_num, mul_mul_mul_comm, he, mul_one]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hi) (hC k)

/-- Restore the physical correction for the actual trial at the evaluation mass. -/
theorem MixedLogWickFamily.normalized_crossing_eq {A : CollisionData} {c : Constants} {T : ℝ}
    (F : MixedLogWickFamily A c) (P : RealizedMixedPicard A c T) (hT : 0 < T)
    (r : MixedAdjustmentTrial T) (x : ℝ) (β : ℝ → ℝ) (hβ : ContinuousOn β (Ioi 0))
    (G : ∀ y : ℝ, BoundedInteraction.Group (fixedTotalOccupationSumHilbert (restTrialPoint c y)
      (restTrialPoint c y).property))
    (he : β (Real.exp x) = mixedAdjustmentProfile r (Real.exp x))
    (hG : G x = F.group (mixedAdjustmentProfile r) x) :
    Real.exp (3/2*x) • mixedLogCrossing A c β hβ G x =
      mixedAdjustmentCorrection A c (fun q t => P.group q (physicalRestCentre c t))
        r ⟨Real.exp x,Real.exp_pos x⟩ := by
  rw [mixedLogCrossing, hG, F.crossing_eq P hT r x β hβ he, smul_smul, smul_smul,
    ← Real.exp_add, ← Real.exp_add]
  rw [show (3/2*x + -(5/2)*x + x : ℝ) = 0 by ring, Real.exp_zero, one_smul]

end QG.Scalar.Scattering
