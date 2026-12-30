import QG.Scalar.Fields.Newton.Spin.HighRawExpansion
import QG.Scalar.Fields.Newton.Spin.HighRawSelected
import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Flow.ScaleLimit

/-! Displaced expansions on the six actual compressed operators at each
moving near dyad. Both edges use the same physical scale and curve. -/

noncomputable section

open Filter Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_order xNorm_zero_eq_normAmp)
open private validStage from QG.Scalar.Fields.Newton.Spin.NewtonWickCost
open private trialOrderedGuard from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- The raw Taylor, unit Gram and reserve Gram of one installed edge. -/
def highEdgeOps (c : Constants) {a : ℝ} (ha : 0 < a) (b : ℕ → ℕ) (ℓ : ℕ → ℝ)
    (j : ℕ) (r : ℝ) {q : ℝ} (hq : 1 ≤ q) :
    Op completedHilbert × Op completedHilbert × Op completedHilbert :=
  if h : validStage (fun k => b k) ℓ j ∧ 1 ≤ r then
    let x := base c
    let hj := h.1.1
    let hℓ := h.1.2.2.2
    (trialStagePhysicalTaylorWick x trialProfiles j hj ha hq h.2 (ℓ j) hℓ
        (trialOrderedGuard a j) (trialOrderedEinsteinTerms c j),
      trialOrderedOneGram x trialProfiles j hj ha h.2 (ℓ j) hℓ hq,
      trialOrderedReserveGram x trialProfiles j hj ha h.2 h.1.2.1 h.1.2.2.1 (ℓ j) hℓ hq)
  else 0

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {b : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors b ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}

include trial in
/-- One choice of the trial gives all six moving expansions at every
fixed precision. The curve can be extended constantly at the end dates.
The factor two leaves the larger compression a full dyadic margin. -/
theorem high_selected_raw
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highStageRate old (highRawCost c S.blocks.a b ℓ) j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hCurve : ∀ᶠ n in atTop,
      (∀ s, SmoothEnergy (y n s) ∧ Amplitude (toAmp c (y n s))) ∧
      (∀ s m, Amplitude (weightAmp (labelWeight m) (toAmp c (y n s)))) ∧
      Continuous (fun s => ampLp (toAmp c (y n s))) ∧
      (∀ s, L n*xNorm 0 (y n s)^2 ≤ 2*(c.mass*S.blocks.a)*scale (i n)))
    (I : Set ℝ) {q : ℝ} (edge : q = 1 ∨ q = 2) (hq : 1 ≤ q) :
    let j n := S.design.windows.stage (scale (i n))
    let op n := highEdgeOps c S.blocks.a_pos b ℓ (j n) (scale (i n)) hq
    let w n f := newtonDyadWick S.design S.blocks.a (fun k => b k) ℓ f (L n) (i n) q
    (HighJet c I L y (fun n => (op n).1) (fun n f => (w n f).1)) ∧
    (HighJet c I L y (fun n => (op n).2.1) (fun n f => (w n f).2.1)) ∧
    (HighJet c I L y (fun n => (op n).2.2) (fun n f => (w n f).2.2)) := by
  intro j op w
  let a := S.blocks.a
  let r n := scale (i n)
  let f n s := toAmp c (y n s)
  let B n := highRawBudget c a b ℓ (j n)
  have hB (n p : ℕ) : 1 ≤ B n p := highRawBudget_one c a b ℓ (j n) p
  have hm : 0 < c.mass*a := trial.bounds.scale_pos
  have hEdge : ∀ᶠ n in atTop, ∀ s ∈ I,
      L n*xNorm 0 (y n s)^2 + L n^(9/10:ℝ) ≤ c.mass*(4*a*r n) := by
    filter_upwards [hCurve, hNear, hL.eventually_gt_atTop 0,
      ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 8/100)).comp hL).eventually_ge_atTop
        (c.mass*a)⁻¹] with n hc hn hl hSize
    intro s _
    have hWidth : L n^(9/10:ℝ) ≤ c.mass*a*r n := by
      rw [← div_le_iff₀' hm,div_eq_inv_mul]
      exact (mul_le_mul_of_nonneg_right hSize (Real.rpow_nonneg hl.le _)).trans (by
        rw [Function.comp_apply,← Real.rpow_add hl,show (8/100:ℝ)+9/10 = 98/100 by norm_num]
        exact hn.band.1)
    have h₀ := (Real.rpow_nonneg hl.le _).trans hWidth
    have hEnergy : L n*xNorm 0 (y n s)^2 ≤ 2*(c.mass*a)*r n := hc.2.2.2 s
    linarith only [hWidth,h₀,hEnergy]
  obtain ⟨price,stage⟩ := high_raw_selected S trial windows hRate hL hNear (f := f) (by
    filter_upwards [hCurve] with n hn
    refine ⟨fun s => (hn.1 s).2,hn.2.1,hn.2.2.1,fun s => ?_,fun s => ?_⟩
    · exact amplitude_of_ae_eq (amplitude_norm_of_order ((hn.1 s).1 0)).1
        (toEnergy_toAmp c (y n s)).symm
    · dsimp only [f]
      rw [normAmp_ae_eq (toEnergy_toAmp c _),← xNorm_zero_eq_normAmp]
      exact hn.2.2.2 s)
  have jets : ∀ᶠ n in atTop,
      let jet := HighRawJet c a (L n) (r n) (f n)
      jet (op n).1 (fun u => (w n u).1) (B n) ∧
      jet (op n).2.1 (fun u => (w n u).2.1) (B n) ∧
      jet (op n).2.2 (fun u => (w n u).2.2) (B n) := by
    filter_upwards [stage, high_raw_selected_valid S trial hL hNear] with n hs hn
    obtain ⟨hj,hb,hbj,hℓ,hr⟩ := hn
    have valid : validStage (fun k => b k) ℓ (j n) ∧ 1 ≤ scale (i n) :=
      ⟨⟨hj,hb,hbj,hℓ⟩,hr⟩
    simp only [op,highEdgeOps,dite_eq_left valid]
    exact hs hj S.blocks.a_pos hb hbj hℓ hr q edge hq
  exact ⟨high_raw_expansion hL hB price hEdge (jets.mono fun _ h => h.1),
    high_raw_expansion hL hB price hEdge (jets.mono fun _ h => h.2.1),
    high_raw_expansion hL hB price hEdge (jets.mono fun _ h => h.2.2)⟩

end QG.Scalar.Fields
