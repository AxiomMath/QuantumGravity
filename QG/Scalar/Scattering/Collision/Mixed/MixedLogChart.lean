import QG.Scalar.Scattering.Collision.Angular.MixedAngularNormalizedJets
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossing
import QG.Scalar.Scattering.PhaseSpace.CollisionRadii
import QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedWeightRest

/-! One log mass chart for the exact Wick middle and the dressed endpoints. -/

noncomputable section
open MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Scattering
open ScalarModel

open private restTrialPoint from QG.Scalar.Scattering.Collision.Generators.FixedTotalSignedTrialWickSecant
open private physicalRestLogCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalExitLogDerivative
open private markedExitMass from QG.Scalar.Scattering.Collision.Occupation.MarkedMeasuredExitLogJet
open private decoder₂ from QG.Scalar.Scattering.Collision.Generators.FixedTotalTimedCrossing

structure MixedLogChart (A : CollisionData) (c : Constants) (s : Set ℝ)
    (F : MixedLogWickFamily A c) : Prop where
  chart : ∀ y ∈ s, Real.exp y ≤ fixedTotalTimedQuarticCap A ∧ y < 0
  charge : OrderedChargeEquation c A
  ratio_eq : A.ratio = ratio
  mark : A.Rs ≤ 1/2
  ordinary : ∀ d, A.R d ≤ Real.exp (-2)
  integrable : ∀ y ∈ s, ∀ M, FixedTotalCompressionIntegrable (higherOrdinaryBlock A c univ)
    (restTrialPoint c y) (restTrialPoint c y).property M
  prices : F.Prices s
  ends : ∀ B : ℕ → ℝ, (∀ k, 0 ≤ B k) →
    ∃ CE : ℕ → ℝ, ∃ pE : ℕ → ℕ, ∀ {f : ℝ → ℝ} (hf : MixedLogTest f),
      (∀ k i, i ≤ k → ∀ y, ‖iteratedDeriv i f y‖ ≤ B k) →
      MixedTimedEnds A c (mixedLogLift f) (mixedLogLift_continuousOn hf.smooth.continuous) s CE pE

set_option maxHeartbeats 3500000 in
theorem exists_mixedLogChart (base : CollisionData) (c : Constants)
    (hRatio : base.ratio = ratio) (hCharge : OrderedChargeEquation c base) :
    ∃ R : ℕ → ℝ, (∀ d, 0 < R d) ∧ ∃ a ∈ Ioc (0 : ℝ) 1,
      ∀ widths : CollisionData, (∀ d, widths.R d ≤ R d) → widths.Rs ≤ 1/2 →
      let A := withExitRadii base widths
      ∃ F : MixedLogWickFamily A c, MixedLogChart A c {y | Real.exp y < a} F := by
  obtain ⟨Q,_,hQp,hQc,hI⟩ := exists_fixedTotalHigherOrdinary_bounded
    (fun _ => Real.exp (-2)) (fun _ => Real.exp_pos _)
  obtain ⟨E,_,hEp,hEc,hExit⟩ := exists_exact_dressedPhysicalExit_allOrders_uniform base Q hQp
  obtain ⟨J,_,hJp,hJc,hGen⟩ := exists_fixedTotalTimedSignedGenerator_prices_uniform base E hEp
  obtain ⟨U,_,hUp,hUc,hTime⟩ := exists_trialPrescribed_fixedTotal_restTimedWeighted_evolution_uniform J hJp
  obtain ⟨R,_,hRp,hRc,hFamily⟩ := exists_mixedLogWickFamily U hUp
  obtain ⟨aExit,haExit,hExit⟩ := hExit base rfl c hCharge
  obtain ⟨εGen,hεGen,hGen⟩ := hGen base rfl hRatio c hCharge
  obtain ⟨εTime,hεTime,hTime⟩ := hTime base hRatio c (B := 1) zero_le_one
  let ε := min εTime (min εGen (1/c.vertex))
  have hε : 0 < ε := lt_min hεTime (lt_min hεGen (one_div_pos.mpr (vertex_pos c)))
  let aMass := Real.exp (2 * Real.log ε + Real.log (c.G/c.hbar))
  let a := min aExit (min (fixedTotalTimedQuarticCap base) aMass)
  have ha : a ∈ Ioc (0 : ℝ) 1 :=
    ⟨lt_min haExit.1 (lt_min (fixedTotalTimedQuarticCap_pos base) (Real.exp_pos _)),
      (min_le_left _ _).trans haExit.2⟩
  let s : Set ℝ := {y | Real.exp y < a}
  have hMass (y : ℝ) (hy : y ∈ s) : Real.exp (logMassOfLogCollision c y) < ε := by
    have hy' : y < 2 * Real.log ε + Real.log (c.G/c.hbar) :=
      Real.exp_lt_exp.mp (hy.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    rw [← Real.exp_log hε]
    apply Real.exp_lt_exp.mpr
    unfold logMassOfLogCollision
    linarith
  refine ⟨R,hRp,a,ha,?_⟩
  intro widths hR hRs A
  have hAU (d : ℕ) : A.R d ≤ U d := (hR d).trans (hRc d)
  have hAJ (d : ℕ) : A.R d ≤ J d := (hAU d).trans (hUc d)
  have hAE (d : ℕ) : A.R d ≤ E d := (hAJ d).trans (hJc d)
  have hAQ (d : ℕ) : A.R d ≤ Q d := (hAE d).trans (hEc d)
  obtain ⟨F⟩ := hFamily A hR hRatio hRs c
  have hChart (y : ℝ) (hy : y ∈ s) : Real.exp y ≤ fixedTotalTimedQuarticCap A ∧ y < 0 :=
    ⟨hy.le.trans ((min_le_right _ _).trans (min_le_left _ _)), Real.exp_lt_one_iff.mp (hy.trans_le ha.2)⟩
  refine ⟨F,⟨hChart,hCharge,hRatio,hRs,fun d => (hAQ d).trans (hQc d),?_,?_,?_⟩⟩
  · intro y _ M
    exact (hI A hAQ c (Real.exp_nonneg _) (restTrialPoint c y).property le_rfl univ).1 M
  · constructor
    · intro β hβ hB y hy
      obtain ⟨hStone,hCore,hD,hEntry⟩ := F.entry β hβ hB y
      exact hTime widths hAU hRs β hβ hB (restTrialPoint c y).property
        ((hMass y hy).le.trans (min_le_left _ _)) (F.spectrum β y) (F.group β y) (F.cut β y)
        hStone hCore hD hEntry (F.pairing β hβ hB y)
    · obtain ⟨C,hC,hGen⟩ := hGen widths hAJ hRs
      refine ⟨C,hC,?_⟩
      intro β hβ B hB hSmooth M hM hJets y hy
      exact hGen β hβ hB hSmooth M hM hJets (ε' := εGen) le_rfl (F.cut β)
        (fun z _ _ => F.pairing β hβ hB z) y
        ((hMass y hy).trans_le ((min_le_right _ _).trans (min_le_left _ _))) (hChart y hy).2
  · intro B hB
    obtain ⟨hCut,hPrice⟩ := hExit widths hAE 2 (by norm_num) hRs
    let cost (k : ℕ) := (7/2 : ℝ)^k * B k
    have hCost (k : ℕ) : 0 ≤ cost k := by unfold cost; positivity [hB k]
    choose CE hCE pE hEndpoint using fun k => hPrice k (cost k) (hCost k)
    refine ⟨CE,pE,?_⟩
    intro f hf hJets
    let β := mixedLogLift f
    let hβ := mixedLogLift_continuousOn hf.smooth.continuous
    let right (y t : ℝ) := signedPhysicalAngularDressing A c β hβ y t
      (weightedPhysicalExitLogJet A c 2 hRs hCut 0 y)
    let sExit : Set ℝ := {y | Real.exp y < aExit ∧ markedExitMass c y < 1}
    have hIn : s ⊆ sExit := by
      intro y hy
      refine ⟨hy.trans_le (min_le_left _ _),?_⟩
      unfold markedExitMass
      exact (lt_div_iff₀' (vertex_pos c)).mp
        ((hMass y hy).trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hInput (k i : ℕ) (hi : i ≤ k) (y : ℝ) (hy : y < 0) :
        ‖iteratedDeriv i (fun x => Real.exp x * β (Real.exp x)) y‖ ≤ cost k * Real.exp y := by
      refine ((mixedLogLift_jets hf.smooth k (hB k) (hJets k) i hi y).2).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (hCost k)
    have hPC (y : ℝ) : physicalRestLogCentre c y = restTrialPoint c y :=
      Subtype.ext (fixedTotalMixedRestCentre_exp_logCollision c y)
    refine ⟨hCE,right,fun k => ?_⟩
    obtain ⟨hDecode,hRight,hLeft,hBounds⟩ := hEndpoint k β hβ
      (contDiff_infty.mp (mixedLogLift_smooth hf.smooth) k) (hInput k)
    refine ⟨fun y hy t => ?_, hRight.mono (preimage_mono hIn), ?_, fun j hj y hy t ht => ?_⟩
    · simpa only [right,decoder₂,hPC] using hDecode y (hIn hy) t
    · simpa only [hPC] using hLeft.mono (preimage_mono hIn)
    · simpa only [right,hPC] using hBounds j hj y (hIn hy) t ht

end QG.Scalar.Scattering
