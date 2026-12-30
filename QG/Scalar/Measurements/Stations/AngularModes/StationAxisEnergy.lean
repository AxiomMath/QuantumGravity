import QG.Scalar.Measurements.Stations.AngularModes.StationAxesTransfer
import QG.Scalar.Measurements.Stations.AngularModes.StationOddShift
import QG.Scalar.Measurements.Stations.Pulses.StationArrayPrefix

/-! The joined unweighted and square-root energy estimates used by
the physical station array and its passive sublist. -/

noncomputable section

open MeasureTheory QG.Boson QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares
open QG.Canonical.Stations QG.Canonical.StationFlags QG.Canonical.StationRows

namespace QG.Scalar.Measurements.Stations

open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {ι : Type} [Fintype ι] {N : ℕ} {b K : ℝ}

/-- The shift, zeroth graph and both energy inequalities, in the
coefficient normalization of the frozen station axes. -/
def stationAxisEnergy (N : ℕ) (b K : ℝ) (f : ι → Bool → Amp) : Prop :=
  Shift (fun i => f i false) (fun i => f i true) ∧
    ∀ a : ι → Bool → ℝ,
      let q := ∑ i, ∑ s, (a i s)^2
      let u := ∑ i, ∑ s, a i s • f i s
      let v := weightedAmp u (fun p => Real.sqrt (b*‖p‖))
      Amplitude u ∧ normAmp u ≤ K * Real.sqrt q ∧
        Amplitude v ∧ (N:ℝ)*q/K ≤ normAmp v^2 ∧ normAmp v^2 ≤ K*N*q

theorem stationAxisEnergy.synthesisBound {f : ι → Bool → Amp} (h : stationAxisEnergy N b K f) :
    stationSynthesisBound (fun a : AxisIndex ι => f a.1 a.2) K := by
  intro a
  simpa only [Fintype.sum_prod_type] using (h.2 fun i s => a (i,s)).2.1

/-- Positive integral graph orders are the remaining part of the
bounded axes test on this very synthesis. -/
theorem stationAxisEnergy.bounded {f : ι → Bool → Amp} (h : stationAxisEnergy N b K f)
    (hg : ∀ (a : ι → Bool → ℝ) (j : ℕ), 0 < j → j ≤ 8 →
      let u := ∑ i, ∑ s, a i s • f i s
      let g := weightedAmp u fun p => (1+b*‖p‖)^j
      Amplitude g ∧ normAmp g ≤ K*(N:ℝ)^j*Real.sqrt (∑ i, ∑ s, (a i s)^2)) :
    stationBoundedAxesOn N b K f := by
  refine ⟨h.1,fun a => ?_⟩
  obtain ⟨hu,hn,hv,hl,hh⟩ := h.2 a
  refine ⟨hv,hl,hh,fun j hj => ?_⟩
  rcases j.eq_zero_or_pos with h0 | hpos
  · subst j
    have hw (u : Amp) : weightedAmp u (fun _ => 1) = u := funext fun p => one_smul ℝ (u p)
    simpa only [pow_zero, mul_one, hw] using And.intro hu hn
  · exact hg a j hpos hj

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {χ : Test} {H : Harmonics} {P : Prior e χ b H} {k : Scale N}

/-- Pull back the selected coefficient vector by the orthogonal layout.
In particular no norm grows with the number of exchanged rows. -/
theorem stationAxisEnergy.selected (S : Slots P k) (θ : P.box)
    (h : stationAxisEnergy N b K (fun i s => (P.right θ.val θ.property).f (S.rowSample θ i s))) :
    stationAxisEnergy N b K (fun i s => (P.right θ.val θ.property).f (S.sample θ i s)) := by
  let f := fun i s => (P.right θ.val θ.property).f (S.rowSample θ i s)
  let g := fun i s => (P.right θ.val θ.property).f (S.sample θ i s)
  have he (i s) : g i s =ᵐ[volume] ∑ j, stationArrayMixMatrix S.layout j i • f j s := by
    rw [stationArrayMixMatrix_selected]
    exact stationEquatorialSelected_ae S θ i s
  refine ⟨stationArrayMix_shift S.layout (f := f) (g := g) h.1 he,fun a => ?_⟩
  have hu := stationArrayMix_synthesis S.layout he a
  have hv : weightedAmp (∑ i, ∑ s, a i s • g i s) (fun p => Real.sqrt (b*‖p‖)) =ᵐ[volume]
      weightedAmp (∑ j, ∑ s, stationArrayMixCoefficients S.layout a j s • f j s)
        (fun p => Real.sqrt (b*‖p‖)) :=
    hu.mono fun _ h => by simp only [weightedAmp,h]
  have hR := h.2 (stationArrayMixCoefficients S.layout a)
  dsimp only at hR
  rw [stationArrayMixCoefficients_sq S.layout a] at hR
  obtain ⟨hU,hN,hV,hL,hH⟩ := hR
  refine ⟨amplitude_of_ae_eq hU hu.symm, (normAmp_ae_eq hu).trans_le hN,
    amplitude_of_ae_eq hV hv.symm,?_,?_⟩
  · exact hL.trans_eq (congrArg (· ^ 2) (normAmp_ae_eq hv).symm)
  · exact (congrArg (· ^ 2) (normAmp_ae_eq hv)).trans_le hH

end QG.Scalar.Measurements.Stations
