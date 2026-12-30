import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedQuarticJets
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalSignedCutFamily
import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticWeightSum
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalQuarticWeightedSecant

/-! Realize the exact measured finite-count quartic jets as bounded Wick matrices. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private norm_le_of_inner_bound from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryJetLimitDerivative
open private inner_fixedTotalWeightCut_swap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalWeightedOrdinary
open private quarticJetDomain contDiffAt_dilatedPairKernel_on_domain
  from QG.Scalar.Scattering.Collision.Generators.QuarticLogJetMeasurable
open private dilatedPairKernel from QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticChargeLogJet
open private extendedCorrectionProfile from QG.Scalar.Scattering.Collision.Generators.AdjustedQuarticLogJet
open private restTrialPoint quarticRestWickCut from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private quarticRestWickCut_eq_sum_physicalQuarticLogRow physicalQuarticLogRow
  from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalQuarticWeightedSecant

local notation "H₀" => fixedTotalOccupationSumHilbert (1,0) unitOccupationTotal_future
local notation "Fibre" => FixedTotalOccupationSum (1,0) unitOccupationTotal_future
local notation "Op₀" => Op H₀
local notation "restUnitary" =>
  fixedTotalOccupationSumUnitary (1,0) unitOccupationTotal_future

def fixedTotalTimedQuarticJetBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (k : ℕ) (X x : ℝ) : BlockLaw :=
  pairOnlyBlock (fun p q i j => measuredAdjustedQuarticLogJet A c β k X x i j p q)

private theorem fixedTotalTimedQuarticJetBlock_off_diagonal
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (k : ℕ) (X x : ℝ)
    (a b : ℕ) (h : ¬(a = 0 ∧ b = 0)) :
    fixedTotalTimedQuarticJetBlock A c β k X x (2+a) (2+b) = 0 := by
  unfold fixedTotalTimedQuarticJetBlock pairOnlyBlock
  rw [dite_eq_right]
  intro he
  exact h (by obtain ⟨h₁,h₂⟩ := Prod.ext_iff.mp he; omega)

private theorem symmetric_fixedTotalTimedQuarticJetBlock
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (k : ℕ) (X x : ℝ) :
    SymmetricBlocks (fixedTotalTimedQuarticJetBlock A c β k X x) := by
  intro r s p q i j h
  by_cases h₂ : (r,s) = (2,2)
  · obtain ⟨rfl,rfl⟩ := Prod.ext_iff.mp h₂
    let m := Real.exp (logMassOfLogCollision c x)
    let γ := extendedCorrectionProfile β k X
    have hscale : total (m • p) = total (m • q) := by
      rw [total_smul m (Real.exp_pos _).le, total_smul m (Real.exp_pos _).le,h]
    have hCorrection :
        trialPairCorrection A c γ (m • q) (m • p) j i =
          conj (trialPairCorrection A c γ (m • p) (m • q) i j) := by
      have h₀ := symmetric_trialPrescribedBlock A c γ 2 2 _ _ i j hscale
      change pairKernel A c false (m • q) (m • p) j i + _ = conj
        (pairKernel A c false (m • p) (m • q) i j + _) at h₀
      rw [map_add, pairKernel_adjoint A c false _ _ i j hscale] at h₀
      exact add_left_cancel h₀
    have hBase :
        measuredUnadjustedQuarticLogJet A c k x j i q p =
          conj (measuredUnadjustedQuarticLogJet A c k x i j p q) := by
      have hDom : (x,(q,p)) ∈ quarticJetDomain A ↔ (x,(p,q)) ∈ quarticJetDomain A := by
        simp only [quarticJetDomain, mem_ofPred_eq, ← h]
      unfold measuredUnadjustedQuarticLogJet
      by_cases hx : (x,(p,q)) ∈ quarticJetDomain A
      · rw [indicator_of_mem (hDom.mpr hx),indicator_of_mem hx]
        have hPair (y : ℝ) :
            dilatedPairKernel A c q p j i y = conj (dilatedPairKernel A c p q i j y) := by
          let m' := Real.exp (logMassOfLogCollision c y)
          have hy : total (m' • p) = total (m' • q) := by
            rw [total_smul m' (Real.exp_pos _).le,total_smul m' (Real.exp_pos _).le,h]
          exact pairKernel_adjoint A c false _ _ i j hy
        have hf := contDiffAt_dilatedPairKernel_on_domain A c hCharge k i j x p q hx
        change iteratedDeriv k (dilatedPairKernel A c q p j i) x =
          conj (iteratedDeriv k (dilatedPairKernel A c p q i j) x)
        rw [funext hPair]
        exact congrArg (fun F => F (fun _ => 1))
          (Complex.conjCLE.toContinuousLinearMap.iteratedFDeriv_comp_left hf (i := k) le_rfl)
      · rw [indicator_of_notMem (fun hq => hx (hDom.mp hq)),indicator_of_notMem hx,map_zero]
    simp only [fixedTotalTimedQuarticJetBlock,pairOnlyBlock_two_two,measuredAdjustedQuarticLogJet,map_add]
    exact congrArg₂ (· + ·) hBase hCorrection
  · have h₂' : (s,r) ≠ (2,2) := fun e => h₂ (congrArg Prod.swap e)
    simp [fixedTotalTimedQuarticJetBlock,pairOnlyBlock,h₂,h₂']

/-- Count-`N` sum of the exact measured Wick jets in the common rest coordinates. -/
def fixedTotalTimedQuarticFiniteLogJet (A : CollisionData) (c : Constants) (β : ℝ → ℝ)
    (N k : ℕ) (X : ℝ) (u v : Fibre) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.range (N+1), fixedTotalLifted (fixedTotalTimedQuarticJetBlock A c β k X x)
    (1,0) 0 0 n (fixedTotalOccupationSumWave (restUnitary u))
      (fixedTotalOccupationSumWave (restUnitary v))

private theorem fixedTotalTimedQuarticJetBlock_sum
    (A : CollisionData) (c : Constants) (β : ℝ → ℝ) (N k : ℕ) (X x : ℝ)
    (u v : ∀ n, Sector (2+n)) :
    let M := fixedTotalTimedQuarticJetBlock A c β k X x
    fixedTotalLiftElement M (1,0) N u v =
      ∑ n ∈ Finset.range (N+1), fixedTotalLifted M (1,0) 0 0 n u v := by
  intro M
  unfold fixedTotalLiftElement
  apply Finset.sum_congr rfl
  intro n _
  have h (a b : ℕ) (hz : ¬(a = 0 ∧ b = 0)) : fixedTotalLifted M (1,0) a b n u v = 0 := by
    simp [fixedTotalLifted, fixedTotalEntry, M, fixedTotalTimedQuarticJetBlock_off_diagonal A c β k X x a b hz]
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
  · rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.zero_lt_succ _))]
    exact fun b _ hb => h 0 b fun e => hb e.2
  · exact fun a _ ha => Finset.sum_eq_zero fun b _ => h a b fun e => ha e.1

/-- At order zero the measured jet matrix is the original signed quartic
cutoff, using the same rest transport on each side. -/
theorem fixedTotalTimedQuarticFiniteLogJet_zero
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (hm : Measurable β) {X x : ℝ}
    (hβ : ContDiffOn ℝ 0 (fun y => β (Real.exp y)) (Iio X))
    (hx : Real.exp x ≤ fixedTotalTimedQuarticCap A) (hxX : x < X) (N : ℕ) (u v : Fibre) :
    fixedTotalTimedQuarticFiniteLogJet A c β N 0 X u v x = quarticRestWickCut A c β N u v x := by
  rw [quarticRestWickCut_eq_sum_physicalQuarticLogRow,fixedTotalTimedQuarticFiniteLogJet]
  refine Finset.sum_congr rfl fun n _ => ?_
  exact (fixedTotalLifted_quartic_rest_eq_measuredJet_zero A c β hm hCharge hβ hxX
    (hx.trans_lt (fixedTotalTimedQuarticCap_lt_edge A)) n u v (restTrialPoint c x).property).symm

theorem hasDerivAt_fixedTotalTimedQuarticFiniteLogJet
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (β : ℝ → ℝ) (N k : ℕ) {X B : ℝ}
    (hβ : ContDiffOn ℝ (k+2 : ℕ) (fun y => β (Real.exp y)) (Iio X)) (hB₀ : 0 ≤ B)
    (hB : ∀ j ≤ k+2, ∀ y < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) y‖ ≤ B)
    {x : ℝ} (hx : Real.exp x < fixedTotalTimedQuarticCap A) (hxX : x < X) (u v : Fibre) :
    HasDerivAt (fixedTotalTimedQuarticFiniteLogJet A c β N k X u v)
      (fixedTotalTimedQuarticFiniteLogJet A c β N (k+1) X u v x) x := by
  unfold fixedTotalTimedQuarticFiniteLogJet fixedTotalTimedQuarticJetBlock
  exact HasDerivAt.fun_sum fun n _ =>
    hasDerivAt_fixedTotalTimedQuarticLiftLogJet A c hCharge β k hβ hB₀ hB hx hxX n
      (restUnitary u) (restUnitary v)

/-- Exact bounded operators for all finite cutoffs at a fixed jet order.
The bound uses only the derivatives of the correction profile through that order. -/
theorem exists_fixedTotalTimedQuarticJetCompressions
    (A : CollisionData) (c : Constants) (hCharge : OrderedChargeEquation c A)
    (k : ℕ) (B : ℝ) (hB₀ : 0 ≤ B) :
    ∃ C ≥ (0 : ℝ), ∀ (β : ℝ → ℝ) {X : ℝ},
      ContDiffOn ℝ k (fun y => β (Real.exp y)) (Iio X) →
      (∀ j ≤ k, ∀ y < X, ‖iteratedDeriv j (fun y => β (Real.exp y)) y‖ ≤ B) →
      ∀ x, Real.exp x ≤ fixedTotalTimedQuarticCap A → x < X →
      ∃ T : ℕ → Op₀,
        (∀ N (u v : Fibre), ⟪v,T N u⟫_ℂ = fixedTotalTimedQuarticFiniteLogJet A c β N k X u v x) ∧
        (∀ N, ‖T N‖ ≤ C * (Real.exp x * (1+|x|)^(k+7)) *
          ∑ n ∈ Finset.range (N+1), quarticWeightPrice 0 n) ∧
        ∀ {a b : ℝ} (hb : 0 ≤ b) (hba : b < a) (N : ℕ),
          ‖(fixedTotalWeightCut b hb N).comp
            ((T N).comp (fixedTotalWeightDecode a (hb.trans hba.le)))‖ ≤
          C * (Real.exp x * (1+|x|)^(k+7)) * ∑' n, quarticWeightPrice (a-b) n := by
  obtain ⟨C,hC,hIntegrable⟩ := exists_fixedTotalTimedQuarticJetEntry_integrable A c hCharge k B hB₀
  refine ⟨C,hC,?_⟩
  intro β X hβ hB x hx hxX
  have hJet := hIntegrable β hβ hB
  let M := fixedTotalTimedQuarticJetBlock A c β k X x
  let D := C * (Real.exp x * (1+|x|)^(k+7))
  have hD : 0 ≤ D := by unfold D; positivity
  have hI (N : ℕ) : FixedTotalCompressionIntegrable M (1,0) unitOccupationTotal_future N := by
    intro n _ a _ b _ u v i j
    by_cases h : a = 0 ∧ b = 0
    · obtain ⟨rfl,rfl⟩ := h
      exact ((hJet x hx hxX n u v).1 i j).1
    · have hz : fixedTotalEntry M a b n (fixedTotalOccupationSumWave u)
          (fixedTotalOccupationSumWave v) i j = 0 := by
        funext z
        simp [fixedTotalEntry,M,fixedTotalTimedQuarticJetBlock_off_diagonal A c β k X x a b h]
      rw [hz]
      exact integrable_zero _ _ _
  let P (N : ℕ) := D * ∑ n ∈ Finset.range (N+1), quarticWeightPrice 0 n
  have hP (N : ℕ) : 0 ≤ P N := mul_nonneg hD
    (Finset.sum_nonneg fun n _ => quarticWeightPrice_nonneg 0 n)
  have hB (N : ℕ) : FixedTotalCompressionBound M (1,0) unitOccupationTotal_future N (P N) := by
    intro u v
    rw [fixedTotalTimedQuarticJetBlock_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ n ∈ Finset.range (N+1), D * quarticWeightPrice 0 n * ‖u‖ * ‖v‖ := by
        refine Finset.sum_le_sum fun n _ => ((hJet x hx hxX n u v).2).trans ?_
        simp only [quarticWeightPrice,neg_zero,zero_mul,Real.exp_zero,one_mul]
        rw [mul_comm D]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) u (0+n)) (by positivity))
          (lp.norm_apply_le_norm (by norm_num) v (0+n)) (norm_nonneg _) (by positivity)
      _ = _ := by simp only [P,Finset.mul_sum,Finset.sum_mul]
  let F (N : ℕ) : Op₀ :=
    fixedTotalOccupationCompression M
      (symmetric_fixedTotalTimedQuarticJetBlock A c hCharge β k X x) N (hI N) (hP N) (hB N)
  have hF (N : ℕ) (u v : Fibre) : ⟪v,F N u⟫_ℂ =
      fixedTotalLiftElement M (1,0) N (fixedTotalOccupationSumWave u) (fixedTotalOccupationSumWave v) :=
    fixedTotalOccupationCompression_inner M
      (symmetric_fixedTotalTimedQuarticJetBlock A c hCharge β k X x) N (hI N) (hP N) (hB N) u v
  let T (N : ℕ) : Op₀ := fixedTotalWickCutToRest (1,0) unitOccupationTotal_future (F N)
  have hT (N : ℕ) (u v : Fibre) : ⟪v,T N u⟫_ℂ = fixedTotalTimedQuarticFiniteLogJet A c β N k X u v x := by
    change ⟪v,fixedTotalWickCutToRest (1,0) unitOccupationTotal_future (F N) u⟫_ℂ = _
    rw [fixedTotalWickCutToRest_pairing M N _ (hF N),fixedTotalTimedQuarticJetBlock_sum]
    rfl
  refine ⟨T,hT,?_,?_⟩
  · intro N
    apply norm_le_of_inner_bound _ (hP N)
    intro u v
    rw [hT, fixedTotalTimedQuarticFiniteLogJet, ← fixedTotalTimedQuarticJetBlock_sum]
    let e := restUnitary
    simpa only [e.norm_map] using hB N (e u) (e v)
  · intro a b hb hba N
    let V (L : ℕ) : Op₀ := (fixedTotalWeightCut b hb L).comp
      ((T L).comp (fixedTotalWeightDecode a (hb.trans hba.le)))
    have hV (L : ℕ) (u v : Fibre) : ⟪v,V L u⟫_ℂ =
        ∑ n ∈ Finset.range (L+1), fixedTotalLifted M (1,0) 0 0 n
          (fixedTotalOccupationSumWave (restUnitary (fixedTotalWeightDecode a (hb.trans hba.le) u)))
          (fixedTotalOccupationSumWave (restUnitary (fixedTotalWeightCut b hb L v))) := by
      change ⟪v,fixedTotalWeightCut b hb L (T L (fixedTotalWeightDecode a (hb.trans hba.le) u))⟫_ℂ = _
      rw [inner_fixedTotalWeightCut_swap,hT]
      rfl
    obtain ⟨_,_,hVn,_⟩ := exists_fixedTotalQuartic_weightedCount_limit M unitOccupationTotal_future hD hb hba
      (fun n u v => (hJet x hx hxX n u v).2) V hV
    exact hVn N

end QG.Scalar.Scattering
