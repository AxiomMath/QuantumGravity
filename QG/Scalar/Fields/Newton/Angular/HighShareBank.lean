import QG.Scalar.Fields.Newton.Angular.HighShareUniform
import QG.Scalar.Fields.Newton.Evolution.HighSolvedArc
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceSum

/-! Cancellation of the differentiated mass partition on the
actual live list. The identity is applied with scale Lρ² and the
free energy of the normalized phase. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open Boson Recognition
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private trialOrderedHeight from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

private abbrev E := ↥freeSpace
open QG.Scalar.Dynamics.Radiation
open private highStrongFree_smul from QG.Scalar.Fields.Newton.Angular.HighShareDensity
open private strongFree_hasFDerivAt from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open QG.Scalar.Dynamics.Einstein (orbit_reference_sum)
open private weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (ha : S.blocks.a ≤ highFlightCap c) (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hAngular : HighTrialAngular S.design trial.stages)
    (hW : TrialOnsets S.design.windows)
    {L ρ : ℕ → ℝ} {w : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hTop : Tendsto L atTop atTop)
    (hSmall : Tendsto (fun n => xNorm 0 (toEnergy c (w n))) atTop (𝓝 0))
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (w n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (w n))^2) (B n))
    {v : ℕ → E} {x : E} (hx : 0 < weakNorm x) (hv : Tendsto v atTop (𝓝 x))
    (hρ : ∀ᶠ n in atTop, ρ n ≠ 0) (ht : Tendsto ρ atTop (𝓝 0))
    (hCollar : ∀ᶠ n in atTop, let d := L n*xNorm 0 (toEnergy c (w n))^2
      L n * strongFree (ρ n • v n) ∈ Icc (31/32*d) (33/32*d))
    {δ : ℝ} (hδ : 0 < δ)

include ha hWide hAngular hW hTop hSmall hFloor hLive hx hv hρ ht hCollar hδ

/-- The signed physical first variation tends to the cubic response
with its complementary share. Both signs use the same cubic jet. -/
theorem high_share_bank {V : ℕ → E → ℝ}
    (hV : ∀ᶠ n in atTop, ∃ hl : 0 < L n, V n = highBank S trial hl (B n)) :
    Tendsto (fun n => weakNorm ((ρ n ^ 2)⁻¹ • newtonGradient (V n) (ρ n • v n) -
      (1 - broadShare S.design.windows δ S.blocks.a (L n) (ρ n)) • highQuadratic c x))
      atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ h => .of_forall fun _ => h.trans_le (weakNorm_nonneg _),?_⟩
  intro ε hε
  let a := c.mass*S.blocks.a
  have ha₀ : 0 < a := trial.bounds.scale_pos
  have hE := (strongFree_hasFDerivAt x).continuousAt.tendsto.comp hv
  have hx₀ : 0 < strongFree x := by rw [strongFree_weakNorm]; exact pow_pos hx 2
  have hBig := ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 99/100)).comp hTop).eventually_gt_atTop
    (4*a)
  have hRows := high_share_rows S trial ha hWide hAngular hW hTop hSmall hFloor
    hLive hx hv hρ ht hCollar hδ (show 0 < ε/3 by positivity)
  filter_upwards [hRows,hV,hCollar,hLive,hFloor,hE.eventually_const_lt hx₀,hBig]
    with n hRow hVn hC hB hf hEn hLarge
  obtain ⟨hl,rfl'⟩ := hVn
  let d₀ := L n*xNorm 0 (toEnergy c (w n))^2
  let e := strongFree (v n)
  let L' := L n * ρ n^2
  let f := highTrialRow S.design trial.stages hl
  let ref i := newtonDyadGradient c S.blocks.a (L n/scale i * ρ n^2) e
    (highCubic c x) x (highQuadratic c x)
  have hd₀ : 0 < d₀ := (Real.rpow_pos_of_pos hl _).trans_le hf.2
  have hd : L' * e ∈ Icc (31/32*d₀) (33/32*d₀) := by
    rw [highStrongFree_smul,← mul_assoc] at hC
    exact hC
  have hMass : 2 * a < L' * e := by
    change 4*a < (L n)^(99/100:ℝ) at hLarge
    have hScale : (L n)^(99/100:ℝ) ≤ d₀ := hf.2
    linarith only [hLarge,hScale,hd.1,ha₀]
  have hRef : ∑ i ∈ B n, ref i = highQuadratic c x := by
    simp only [ref,div_mul_eq_mul_div]
    exact orbit_reference_sum S trial (L := L') hB hd₀ hEn hMass hd
      (highCubic c x) x (highQuadratic c x)
  let p := ρ n • v n
  let α := 1 - broadShare S.design.windows δ S.blocks.a (L n) (ρ n)
  have hSum := newton_gradient_sum (I := B n) (f := f) (x := p)
    (fun i hi => (hRow hl i hi).1 p)
  rw [rfl']
  change weakNorm ((ρ n^2)⁻¹ • newtonGradient (fun z => ∑ i ∈ B n, f i z) p -
    α • highQuadratic c x) < ε
  rw [hSum.2,← hRef,Finset.smul_sum,Finset.smul_sum,← Finset.sum_sub_distrib,weakNorm,map_sum]
  have hCard : ((B n).card:ℝ) ≤ 2 := by exact_mod_cast hB.card ha₀
  calc
    _ ≤ ∑ i ∈ B n, weakNorm ((ρ n^2)⁻¹ • newtonGradient (f i) p - α • ref i) :=
      norm_sum_le _ _
    _ ≤ ∑ _ ∈ B n, ε/3 := Finset.sum_le_sum fun i hi => (hRow hl i hi).2
    _ = ((B n).card:ℝ) * (ε/3) := by rw [Finset.sum_const,nsmul_eq_mul]
    _ ≤ 2 * (ε/3) := mul_le_mul_of_nonneg_right hCard (by positivity)
    _ < ε := by linarith only [hε]

end QG.Scalar.Fields
