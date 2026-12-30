import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLoadEnergy

/-! The load energy estimate on a band with a nearby centre. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition QG.Spectral
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false

private theorem colour_drift_cut {H : Hilbert} (E F : Spectrum H) (U : Unitary H H)
    {I A : Set ℝ} (hI : MeasurableSet I) (hA : MeasurableSet A) (hSub : I ⊆ A)
    {q ε : ℝ} (hEnergy : ∀ {u : H.E}, F.graphBound 16 u q → ‖U u - E.P I (U u)‖ ≤ ε)
    {v : H.E} {R : ℝ} (hR : 0 < R) (hv : F.graphBound 16 v (R * q)) :
    ‖U v - E.P A (U v)‖ ≤ R * ε := by
  let α : ℂ := (R⁻¹ : ℝ)
  have hα : ‖α‖ = R⁻¹ :=
    (Complex.norm_real _).trans (Real.norm_of_nonneg (inv_nonneg.mpr hR.le))
  have hSmall : F.graphBound 16 (α • v) q := by
    obtain ⟨z, hz, hzNorm⟩ := hv
    refine ⟨α • z, graphMem.mpr ((F.power 16).graph.smul_mem α (graphMem.mp hz)), ?_⟩
    rw [norm_smul, hα]
    exact (mul_le_mul_of_nonneg_left hzNorm (inv_nonneg.mpr hR.le)).trans_eq
      (by rw [← mul_assoc, inv_mul_cancel₀ hR.ne', one_mul])
  have hLoad : ‖U (α • v) - E.P I (U (α • v))‖ ≤ ε := hEnergy hSmall
  let w := U v
  have hBandError : ‖w - E.P I w‖ ≤ R * ε := by
    rw [map_smul, map_smul, ← smul_sub, norm_smul, hα] at hLoad
    calc
      ‖w - E.P I w‖ = R * (R⁻¹ * ‖w - E.P I w‖) := by
        rw [← mul_assoc, mul_inv_cancel₀ hR.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hLoad hR.le
  have hRest {J : Set ℝ} (hJ : MeasurableSet J) : w - E.P J w = E.P Jᶜ w := by
    rw [sub_eq_iff_eq_add, add_comm]
    exact (outer_projection_compl E hJ w).symm
  have hProd : E.P Aᶜ = E.P Aᶜ * E.P Iᶜ := by
    rw [← E.inter _ _ hA.compl hI.compl, inter_eq_left.mpr (compl_subset_compl.mpr hSub)]
  calc
    ‖w - E.P A w‖ = ‖E.P Aᶜ (E.P Iᶜ w)‖ :=
      (congrArg norm (hRest hA)).trans (congrArg (fun P : Op H => ‖P w‖) hProd)
    _ ≤ ‖E.P Iᶜ w‖ := (fromSpectral E).toEvents.contract hA.compl _
    _ = ‖w - E.P I w‖ := congrArg norm (hRest hI).symm
    _ ≤ _ := hBandError

set_option maxHeartbeats 1600000 in
/-- The narrow load band lies in the prescribed energy cut after the allowed
centre drift. The error scales linearly with the incident graph bound. -/
theorem newton_colour_drift_energy {c : Constants} {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → b ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      let e := L * normAmp (toEnergy c f)^2
      ∀ {d : ℝ}, |e - d| ≤ d/1000 → ∀ {A : Set ℝ}, MeasurableSet A →
        newtonColourBand d 4 ⊆ A →
        newtonColourBand e 1 ⊆ A ∧ ∀ {v : completedHilbert.E} {R : ℝ}, 1 ≤ R →
          (completedSectors.fock c.hbar).energy.graphBound 16 v (R * L^(1/4 : ℝ)) →
          let w := completedSectors.scaling L (completedSectors.displacement (L • f) v)
          let E : Spectrum completedHilbert := (base c).F.energy
          ‖w - E.P A w‖ ≤ R * (L^8)⁻¹ := by
  filter_upwards [newton_colour_load_energy (c := c) completedSectors hb] with L hEnergy
  intro f hf hfWeights hfEnergy hLower hNorm e d hDrift A hA hWide
  have hd : 0 ≤ d := by linarith only [hDrift, abs_nonneg (e - d)]
  obtain ⟨hLo, hHi⟩ := abs_le.mp hDrift
  let I := newtonColourBand e 1
  have hI : MeasurableSet I := measurableSet_Icc
  have hBand : I ⊆ newtonColourBand d 4 := by
    unfold I newtonColourBand
    exact Icc_subset_Icc (by linarith only [hLo, hd]) (by linarith only [hHi, hd])
  have hSub : I ⊆ A := hBand.trans hWide
  refine ⟨hSub, ?_⟩
  intro v R hR hv w E
  let U : Unitary completedHilbert completedHilbert :=
    (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
  have hIeq : I = Icc (e - e/1000) (e + e/1000) := by
    simp only [I, newtonColourBand, one_mul]
  have hLoad {u : completedHilbert.E}
      (hu : (completedSectors.fock c.hbar).energy.graphBound 16 u (L^(1/4 : ℝ))) :
      ‖U u - E.P I (U u)‖ ≤ (L^8)⁻¹ := by
    rw [hIeq]
    exact hEnergy hf hfWeights hfEnergy hLower hNorm hu
  exact colour_drift_cut E (completedSectors.fock c.hbar).energy U hI hA hSub hLoad
    (zero_lt_one.trans_le hR) hv

end QG.Scalar.Laboratory
