import QG.Scalar.Fields.Newton.Readings.HighGradient
import QG.Scalar.Fields.Newton.Evolution.HighLiveTime
import QG.Scalar.Fields.Newton.Evolution.HighIncidentRadial
import QG.Scalar.Fields.Newton.Evolution.HighInactiveObservation
import QG.Scalar.Fields.Newton.Evolution.HighFittedCover

/-! Closing time and smooth gradient on the selected signed radial bank. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Witness QG.Approximation Scattering Canonical
open Scattering.RadialRegistration (base before)
open QG.Scalar.Dynamics.Einstein
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost newtonSignedValue)
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison
open private rareReturn_registered_radial_lowerGain from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredLower

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 3200000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {U : UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {r₀ cap horizon : ℝ} (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon)
    {axes : WeightedAxes} {m : ℕ → ℕ} (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws axes m) (o : OperatingData completedHilbert)
    (bnd : PhysicalRadialBounds S.low U) (hU : U.fit = S.fit)
    (hr : F.radial = RadialRegistration.factor S.core bnd)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {L : ℕ → ℝ} {b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hW : TrialOnsets S.design.windows) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    {b' : ℕ → ℝ} (hb' : ∀ᶠ n in atTop, b' n ≠ 0)

local notation "ops" => RadialRegistration.operating S.core o

include hU hr windows hRate hW hL hx hFloor hLive hb'

/-- The uncut time tests for a bounded label under the spectral
margin or the fitted incident cover. -/
theorem high_bounded_time_cover
    (hBound : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n)) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hCover : ∀ {σ : Comparison completedHilbert} {pack : Packets (before c σ)}
      {factors : Factors (before c σ)} (R₀ : RadialProduct.Data pack A factors),
      R₀.d.windows = S.design.windows →
      QG.Scalar.Integration.PowerOrderOn (before c σ).F.energy factors.radial univ 1 1 →
      ∀ ε > (0:ℝ), ∀ᶠ n in atTop, let y := toEnergy c (x n)
        HighRadialCover S R₀ (L n) y
          (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i) ε) :
    let y := fun n => toEnergy c (x n)
    let a := fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i
    let value := fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      (∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value ∧
      ∃ k, ∀ᶠ n in atTop, BroadTimeBand (D.factors F p ops) completedSectors
        (L n) (b' n) (y n) (y n + g n) (value n) k := by
  intro y a value
  let R₀ := RadialProduct.assemble S.low U bnd.mass bnd.above bnd.outside bnd.shift
    (f := RadialRegistration.factors F ops) (congrArg FactorMap.map hr)
  have hFlat : U.fit.flat = S.fit.flat := by rw [hU]
  obtain ⟨d₀,hd₀,hForward,hReverse⟩ := closingList_registered_radial_homogeneous
    (installedBounds S.core) S.core.fullSignedRealization_generator R₀ bnd.prescription
  have hGain := rareReturn_registered_radial_lowerGain S bnd F hr p o
  have hOrders := fun i : ℕ => QG.Scalar.Integration.registeredRadialProduct_power F p ops
    (rareReturnRegisteredRadial S bnd F hr p o) (hGain.1 false) (Nat.cast_nonneg i)
  obtain ⟨U₁,Q,_,_,hJet⟩ := high_orbit_incident S trial windows hRate hW hL hFloor hLive
    hBound hx hCap hSmall
    (isCompact_singleton (x := (0:ℝ))) (singleton_nonempty _)
  obtain ⟨_,hy,hI⟩ := orbit_entry_labels R₀.d.windows hL (high_orbit_entry hBound hx)
  obtain ⟨M,_,hM⟩ := hy.bounded
  have hSize (m : ℕ) : subpower atTop L (fun n => xNorm m (y n)) 0 := by
    refine high_subpower_mono (high_subpower_const hL (M m)) ?_
    filter_upwards [hM] with n hn
    rw [abs_of_nonneg (show 0 ≤ xNorm m (y n) from Real.sqrt_nonneg _)]
    exact hn m
  obtain ⟨g,hg,hPrice⟩ := hJet.gradient hL (hy.smooth.mono fun _ hn => hn.1) hSize
  have hOrder := (hOrders 1).1
  rw [Nat.cast_one] at hOrder
  have hTime : BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value := by
    refine high_live_time_cover S trial (σ := S.core.fullSignedComparisonData)
      (pack := S.core.fullSignedPackets) R₀ hFlat hd₀ hForward hReverse hOrders
      (d₀ := fun n => L n*xNorm 0 (y n)^2) hJet hL hb' hy hI ?_ (hCover R₀ rfl hOrder) ?_
    · filter_upwards [hFloor,hLive,hL.eventually_gt_atTop 0] with n hn hl hp
      let d := L n*xNorm 0 (y n)^2
      have hd : 0 < d := (Real.rpow_pos_of_pos hp _).trans_le hn.2
      refine ⟨(div_le_self (Real.rpow_nonneg hp.le _) (by norm_num : (1:ℝ) ≤ 4)).trans hn.2,hd,?_,hl⟩
      exact (show d ∈ Icc (31/32*d) (33/32*d) from ⟨by linarith,by linarith⟩)
    · exact hg.mono fun _ hn => ⟨hn.1 2,fun z => hn.2.2 _ (amplitude_valid c.quantum z)
        (fun k => weighted_amplitude_valid k c.quantum z)⟩
  exact ⟨g,hg,hPrice,hTime,(hTime.prices rfl hL).1⟩

/-- The uncut time tests for a bounded label, in particular for
the calibrated unit-strength orbit. -/
theorem high_bounded_time
    (hBound : ∀ᶠ n in atTop, |b n| ≤ 1)
    (hCap : ∀ᶠ n in atTop, xNorm 0 (toEnergy c (x n))^2 ≤ 2)
    (hSmall : ∀ᶠ n in atTop, xNorm 2 (toEnergy c (x n)) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i)) :
    let y := fun n => toEnergy c (x n)
    let a := fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i
    let value := fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      (∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value ∧
      ∃ k, ∀ᶠ n in atTop, BroadTimeBand (D.factors F p ops) completedSectors
        (L n) (b' n) (y n) (y n + g n) (value n) k :=
  high_bounded_time_cover S trial D F p o bnd hU hr windows hRate hW hL hx hFloor hLive hb'
    hBound hCap hSmall (fun _ _ _ _ _ => hGap.mono fun _ h => Or.inl h)

include hb

/-- The time insertion and the gradient use precisely the same sum of
physical readings. The nonzero displacement parameter can be chosen
independently of the shrinking size bound on the label. -/
theorem high_selected_time
    (hGap : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i)) :
    let y := fun n => toEnergy c (x n)
    let a := fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i
    let value := fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      (∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value ∧
      ∃ k, ∀ᶠ n in atTop, BroadTimeBand (D.factors F p ops) completedSectors
        (L n) (b' n) (y n) (y n + g n) (value n) k := by
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  exact high_bounded_time S trial D F p o bnd hU hr windows hRate hW hL hx hFloor hLive hb'
    (hb.abs.eventually_le_const (by simp)) (high_live_cap hb hx)
    ((high_live_energy_tendsto c hx.input hb 2).eventually_le_const hRadius) hGap

/-- The fitted incident cover gives the time insertion and gradient
for the same sum of physical readings on the whole sequence. -/
theorem high_selected_time_cover
    (ha : S.blocks.a ≤ highFlightCap c)
    (hWide : ∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j)
    (hSlow : ∀ᶠ j in atTop, bits j ≤ j) :
    let y := fun n => toEnergy c (x n)
    let a := fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i
    let value := fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      (∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value ∧
      ∃ k, ∀ᶠ n in atTop, BroadTimeBand (D.factors F p ops) completedSectors
        (L n) (b' n) (y n) (y n + g n) (value n) k := by
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  exact high_bounded_time_cover S trial D F p o bnd hU hr windows hRate hW hL hx hFloor hLive hb'
    (hb.abs.eventually_le_const (by simp)) (high_live_cap hb hx)
    ((high_live_energy_tendsto c hx.input hb 2).eventually_le_const hRadius)
    (fun R₀ hw order => high_incident_cover S trial R₀ hw order ha hWide hW hSlow hL hb hx
      hFloor hLive)

/-- In the relatively separated range the incident expansion supplies
all input to the installed time comparison. -/
theorem high_selected_incident_time (ha : S.blocks.a ≤ 1) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    (hDefect : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      xNorm 0 y^2/100000 ≤ xNorm 0 y^2 - ‖flux y‖) :
    let y := fun n => toEnergy c (x n)
    let a := fun n f => ∑ i ∈ B n, newtonSignedValue S.design trial.stages f (L n) i
    let value := fun n => xNorm 0 (y n)^2 + a n (toAmp c (y n))
    ∃ g : ℕ → Amp,
      (∀ᶠ n in atTop, SmoothEnergy (g n) ∧ SmoothEnergy (y n + g n) ∧
        ∀ u : Amp, Amplitude u → (∀ k, Amplitude (weightAmp (labelWeight k) u)) →
          HasDerivAt (fun r : ℝ => a n (toAmp c (y n) + r • u))
            (2 * (pairAmp (g n) (toEnergy c u)).re) 0) ∧
      (∀ m, subpower atTop L (fun n => xNorm m (y n + g n)) 0) ∧
      BroadTimeSteps (D.factors F p ops) completedSectors L b' y (fun n => y n + g n) value ∧
      ∃ k, ∀ᶠ n in atTop, BroadTimeBand (D.factors F p ops) completedSectors
        (L n) (b' n) (y n) (y n + g n) (value n) k :=
  high_selected_time S trial D F p o bnd hU hr windows hRate hW hL hb hx hFloor hLive hb'
    (high_incident_margin S trial hW ha hslow hL hb hx hFloor hLive hDefect)

end QG.Scalar.Fields
