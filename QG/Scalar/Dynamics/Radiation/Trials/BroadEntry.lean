import QG.Scalar.Dynamics.Radiation.Trials.LargeBroadShearIntervals
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadImpulseInput
import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadDriftDifference
import QG.Scalar.Dynamics.Einstein.Opening.OpeningArcIntervals

/-! Entry bounds at a shrinking signed strength and their propagation through a fitted impulse. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering Einstein
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting (Choice)
open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Canonical.RadialDelay (Windows legEnergy)

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

open private broad_energy_amplitude from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadShearIntervals
open private opening_interval_stage_price from QG.Scalar.Dynamics.Einstein.Opening.OpeningArcIntervals
open private amplitude_indicator from QG.Scalar.Fields.Operators.MomentumFlights
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity
open private normAmp_add_bound from QG.Scalar.Integration.Calibration.CutWeylDriftBudget
open QG.Scalar.Geometry.Dirichlet (normAmp_sub_le_add)

/-- Comoving amplitude data at the entry or exit of one letter.
The strength can have either sign and can vanish. -/
structure BroadEntry (c : Constants) (L b : ℕ → ℝ) (x : ℕ → Amp) : Prop where
  input : MiddleInput (fun n => |b n|) x
  intervals : OpeningIntervals c L x

/-- Canonical energy representative at physical displacement scale L. -/
def broadFrameLabel (c : Constants) (L : ℕ → ℝ) (x : ℕ → Amp) : ℕ → Amp :=
  fun n => L n • toAmp c (toEnergy c (x n))

theorem BroadEntry.labels (h : BroadEntry c L b x) (hL : Tendsto L atTop atTop)
    (hb : Tendsto b atTop (𝓝 0)) (W : Windows) :
    BroadLabels c L (fun n => toEnergy c (x n)) ∧ BroadIntervals c W L (fun n => toEnergy c (x n)) := by
  refine ⟨(h.input.labels hL (by simpa only [abs_zero] using hb.abs)).1,?_⟩
  obtain ⟨K,hK,hI⟩ := h.intervals
  filter_upwards [hI,hL.eventually (opening_interval_stage_price W hK)]
    with n hi hp lo high hl hu hR hD
  exact (hi lo high hl hu hR hD).trans hp

theorem BroadEntry.zero (c : Constants) (L b : ℕ → ℝ) : BroadEntry c L b 0 := by
  have hw (m : ℕ) : weightAmp (labelWeight m) 0 = 0 := by funext k; simp [weightAmp]
  have hE : toEnergy c 0 = 0 := by funext k; simp [toEnergy,weightedAmp]
  refine ⟨⟨fun _ => zero_amplitude,fun _ m => ?_,fun m => ⟨0,le_rfl,?_⟩⟩,⟨0,le_rfl,?_⟩⟩
  · simpa only [Pi.zero_apply,hw] using (show Amplitude (0:Amp) from zero_amplitude)
  · exact .of_forall fun _ => by simp only [Pi.zero_apply,hw,normAmp_zero,zero_mul,le_refl]
  · exact .of_forall fun _ _ _ _ _ _ _ => by simp [hE]

private theorem BroadEntry.restrict (h : BroadEntry c L b x) (n : ℕ) {A : Set Space3}
    (hA : MeasurableSet A) : Amplitude (A.indicator (toEnergy c (x n))) :=
  amplitude_indicator (broad_energy_amplitude c (h.input.valid n) (h.input.weighted n 1)) hA

theorem BroadEntry.add (h : BroadEntry c L b x) (h' : BroadEntry c L b y) :
    BroadEntry c L b (fun n => x n + y n) := by
  obtain ⟨K,hK,h₁⟩ := h.intervals
  obtain ⟨M,hM,h₂⟩ := h'.intervals
  refine ⟨broad_input_add h.input h'.input,⟨K+M,by positivity,?_⟩⟩
  filter_upwards [h₁,h₂] with n hx hy lo hi h₀ h₁ h₂ h₃
  let S := legEnergy c ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have e : toEnergy c (x n + y n) = toEnergy c (x n) + toEnergy c (y n) :=
    funext fun _ => smul_add _ _ _
  rw [e,Set.indicator_add',add_mul]
  exact (normAmp_add_bound (h.restrict n hS) (h'.restrict n hS)).trans
    (add_le_add (hx lo hi h₀ h₁ h₂ h₃) (hy lo hi h₀ h₁ h₂ h₃))

theorem BroadEntry.sub (h : BroadEntry c L b x) (h' : BroadEntry c L b y) :
    BroadEntry c L b (fun n => x n - y n) := by
  obtain ⟨K,hK,h₁⟩ := h.intervals
  obtain ⟨M,hM,h₂⟩ := h'.intervals
  refine ⟨broad_input_sub h.input h'.input,⟨K+M,by positivity,?_⟩⟩
  filter_upwards [h₁,h₂] with n hx hy lo hi h₀ h₁ h₂ h₃
  let S := legEnergy c ⁻¹' Icc lo hi
  have hS : MeasurableSet S := measurableSet_Icc.preimage (by unfold legEnergy; fun_prop)
  have e : toEnergy c (x n - y n) = toEnergy c (x n) - toEnergy c (y n) :=
    funext fun _ => smul_sub _ _ _
  rw [e,Set.indicator_sub',add_mul]
  exact (normAmp_sub_le_add (h.restrict n hS) (h'.restrict n hS)).trans
    (add_le_add (hx lo hi h₀ h₁ h₂ h₃) (hy lo hi h₀ h₁ h₂ h₃))

private theorem BroadEntry.scale {l : ℕ → ℝ} (h : BroadEntry c L b x) (e : L =ᶠ[atTop] l) :
    BroadEntry c l b x := by
  obtain ⟨K,hK,hI⟩ := h.intervals
  refine ⟨h.input,⟨K,hK,?_⟩⟩
  filter_upwards [e,hI] with n hn hi
  rwa [← hn]

/-- The value on nonpositive scales lies outside the eventual range. -/
def broadKick (A : Shear c) (L b : ℕ → ℝ) (z : Label) (x : ℕ → Amp) : ℕ → Amp :=
  fun n =>
    let hl : 0 < max 1 (L n) := zero_lt_one.trans_le (le_max_left ..)
    let F := responseLargeKickCenterLabel A hl
    x n + (F (x n + b n • amplitude c.hbar z) - F (x n))

theorem BroadEntry.kick (h : BroadEntry c L b x) (A : Shear c) (z : Label)
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) :
    BroadEntry c L b (broadKick A L b z x) := by
  let l (n : ℕ) := max 1 (L n)
  have hp (n : ℕ) : 0 < l n := zero_lt_one.trans_le (le_max_left ..)
  have e : L =ᶠ[atTop] l := (hL.eventually_ge_atTop 1).mono (fun _ hn => (max_eq_right hn).symm)
  have hAbs : Tendsto (fun n => |b n|) atTop (𝓝 0) := by simpa only [abs_zero] using hb.abs
  have shear {u : ℕ → Amp} (hu : BroadEntry c L b u) :
      BroadEntry c L b (fun n => responseLargeKickCenterLabel A (hp n) (u n)) := by
    have hI := broad_shear_intervals A hp (hL.congr' e) hAbs hu.input (hu.scale e).intervals
    exact BroadEntry.scale (L := l) ⟨broad_input_shear A hp hAbs hu.input,hI⟩ e.symm
  have hz : BroadEntry c L b (fun n => b n • amplitude c.hbar z) :=
    ⟨broad_input_label c b z,broad_label_intervals c hL hb z⟩
  exact h.add ((shear (h.add hz)).sub (shear h))

/-- The actual translated Wick kick has this representative in the
centre coordinates, for every positive scale. -/
theorem BroadEntry.kick_eq (h : BroadEntry c L b x) (A : Shear c) (z : Label)
    (hL : Tendsto L atTop atTop) :
    ∀ᶠ n in atTop, broadFrameLabel c L (broadKick A L b z x) n =ᵐ[volume]
      idealImpulseExit A (L n) (broadFrameLabel c L x n)
        (dilate (L n) ((L n*b n) • amplitude c.hbar z)) := by
  filter_upwards [hL.eventually_ge_atTop 1] with n hn
  have hl := zero_lt_one.trans_le hn
  have he := toAmp_toEnergy c (x n)
  have hf := (amplitude_congr he).mpr (h.input.valid n)
  have hK := broad_impulse_ae A hl hf (line_valid (amplitude_valid c.quantum z) (b n))
    (h.input.valid n) he
  rw [smul_smul] at hK
  refine ((toAmp_toEnergy c (broadKick A L b z x n)).const_smul (L n)).trans ?_
  have hF {l u : ℝ} (hl : 0 < l) (hu : 0 < u) (e : l = u) :
      responseLargeKickCenterLabel A hl = responseLargeKickCenterLabel A hu := by cases e; rfl
  simpa only [broadKick,broadFrameLabel,hF (zero_lt_one.trans_le (le_max_left ..)) hl (max_eq_right hn)] using hK.symm

end QG.Scalar.Dynamics.Radiation
