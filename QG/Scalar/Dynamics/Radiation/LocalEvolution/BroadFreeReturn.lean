import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadFreePrimitive
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadTelescope
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadJetEnergy
import QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListJetFitted

/-! Closing the same free-clock trajectory against the canonical ReturnWave. -/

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

open QG.Scalar.Integration.RegisteredSplitting (Scheduled)
open Recognition hiding duration

variable {c : Constants} {W : Windows} {L b : ℕ → ℝ} {x y : ℕ → Amp}

variable {N j₀ visible : ℕ} {η Ec δ a : ℝ} {C : WickVertexCubeFamily N}
    {w : SplittingWindows N c} {Z : Choice c C 25 η j₀ W}
    {F : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c}
    {d : ℕ → ℝ} {j : ℕ → ℕ} {sign : Bool}

variable {A : Shear c} {u : Amp} {v : ℕ → Amp}

open private freeFlight_add_amp from QG.Scalar.Dynamics.Radiation.SoftModes.ClosingListAlgebra
open private annular_add from QG.Scalar.Fields.Reconstruction.ReadingBasis
open private flight_congr from QG.Scalar.Fields.Returns.Closing.RareReturnWickCubicFactor
open private freeFlight_zero_amp from QG.Scalar.Fields.Returns.Laws.ClosingReturnWave
open QG.Scalar.Laboratory (newton_energy_label)

variable {s : History}

/-- Subtract the primitive at both endpoints. The interior terms cancel,
leaving one pulse coefficient per letter transported by the suffix time. -/
theorem BroadFreePath.expansion (h : BroadFreePath C w δ a j A L b s x y)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hz : ∀ z ∈ s, Annular (amplitude c.hbar z.1)) (hx : BroadFreeExpansion c W L b x u v) :
    ∃ z v', BroadFreeExpansion c W L b y z v' ∧
      z = freeFlight (duration s) u + ((dated s).map (fun a => freeFlight a.2
        (amplitude c.hbar a.1))).sum ∧
      ∀ᶠ n in atTop, toEnergy c (v' n - broadFreePrimitive C w A (L n) z) =ᵐ[volume]
        freeFlight (duration s) (toEnergy c (v n - broadFreePrimitive C w A (L n) u)) +
          closingListCoefficient c w completedSectors (newtonCubicContact C w) A (L n) u s := by
  induction s generalizing x u v with
  | nil =>
    change y = x at h
    cases h
    refine ⟨u,v,hx,?_,.of_forall fun n => ?_⟩
    · simp [dated,duration,freeFlight_zero]
    · simp only [duration,List.map_nil,List.sum_nil,freeFlight_zero,closingListCoefficient,add_zero]
      exact EventuallyEq.rfl
  | cons z s ih =>
    obtain ⟨z,T⟩ := z
    obtain ⟨p,q,hp,hq,hTail⟩ := h
    have hz₀ : Annular (amplitude c.hbar z) := hz (z,T) (by simp)
    have hNext := hx.letter T hp hq hz₀ hw hδ ha hs hsmall hm
    obtain ⟨z',v',hy,he,hC⟩ := ih hTail (fun a ha => hz a (List.mem_cons_of_mem _ ha)) hNext
    refine ⟨z',v',hy,?_,?_⟩
    · rw [he]
      simp only [dated,duration,List.map_cons,List.sum_cons,freeFlight_add_time,freeFlight_add_amp,
        add_assoc]
    · filter_upwards [hC, hs.1.eventually (broad_free_primitive_flight C w A T
        (annular_add hx.linear hz₀))] with n hC hc
      exact broad_coefficient_cons hc hC

/-- The endpoint approaches the actual restricted classical history
with error o(b²) in amplitude and every smooth energy norm. -/
theorem BroadFreePath.fitted {e : Canonical.Background (base c)}
    (h : BroadFreePath C w δ a j A L b s 0 y)
    (hw : Scheduled W j₀ w) (hδ : 0 < δ) (ha : 0 < a) (hs : SmallSignal L b)
    (hsmall : Tendsto (fun n => (b n)^2 * (1 + (W.stage ((L n)^5) : ℝ))) atTop (𝓝 0))
    (hm : ∀ᶠ n in atTop, r (j n)^(2/3:ℝ) ≤ (L n)^(98/100:ℝ))
    (hc : PulseCoefficientLimit e w completedSectors (newtonCubicContact C w) A)
    (hclose : closing c s) {r₀ : Amp} (hr : Canonical.ReturnWave e s r₀) :
    FittedReturn e s b (fun n => toEnergy c (y n)) := by
  obtain ⟨z,v',hy,he,hC⟩ := h.expansion hw hδ ha hs hsmall hm hclose.1
    (BroadFreeExpansion.zero c W L b)
  have hz := broad_free_linear_zero hclose hy.linear he
  rw [hz] at hy hC
  refine fittedReturn_of_closingListCoefficient hc hclose hr hs ?_ ?_
  · exact fun n m => (newton_energy_label c m (hy.entry.input.valid n)
      (hy.entry.input.weighted n (m+1))).1
  · have hErr := hy.error
    simp only [smul_zero,zero_add] at hErr
    apply broad_jet_energy (broad_jet_small hsmall) hErr
    filter_upwards [hC,hs.1.eventually_ge_atTop 1] with n hn hl
    have hZero := broad_free_primitive_zero C w A hl
    have hIn : toEnergy c ((0 : ℕ → Amp) n - broadFreePrimitive C w A (L n) 0) =ᵐ[volume] 0 := by
      filter_upwards [hZero] with k hk
      simp [toEnergy,weightedAmp,hk]
    have hOut : toEnergy c (v' n - broadFreePrimitive C w A (L n) 0) =ᵐ[volume]
        toEnergy c (v' n) := by
      filter_upwards [hZero] with k hk
      simp [toEnergy,weightedAmp,hk]
    have h₀ := flight_congr (duration s) hIn
    rw [freeFlight_zero_amp] at h₀
    exact hOut.symm.trans (hn.trans ((h₀.add EventuallyEq.rfl).trans
      (EventuallyEq.of_eq (zero_add _))))

end QG.Scalar.Dynamics.Radiation
