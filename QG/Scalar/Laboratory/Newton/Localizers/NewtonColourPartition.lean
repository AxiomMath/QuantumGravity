import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourWindows
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourInterval
import QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMeshMoments

/-! The restoration partition on the projected Newton colour band. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition QG.Spectral
open QG.Scalar.Integration.RegisteredConversionWindow
open Scattering.RadialRegistration (base)
open private bounded_sum from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMeshMoments
open private boundedSmul from QG.Spectral.Continuous
open private narrowSquare_borel narrowSquare_norm_le_projection wideSupport_measurable
  from QG.Scalar.Integration.LocalTests.RegisteredColourOverlap
open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy
open private radialDyad_pos from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false

private theorem colour_bounded_congr_on_cut {H : Hilbert} (E : Spectrum H) {A : Set ℝ}
    (hA : MeasurableSet A) {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g)
    (hEq : EqOn f g A) (v : H.E) : E.bounded f (E.P A v) = E.bounded g (E.P A v) := by
  have hMul : f * ind A = g * ind A := by
    funext e
    by_cases he : e ∈ A
    · simp [ind, he, hEq he]
    · simp [ind, he]
  rw [← boundedInd E hA, boundedMul E hf (indBB hA), boundedMul E hg (indBB hA), hMul]

set_option maxHeartbeats 1000000 in
/-- The squared narrow windows sum to the identity on band 10. Each wide
window is the identity there whenever its narrow window can contribute. -/
theorem newton_colour_partition (c : Constants) (s : Schedule) (first : ℕ) :
    ∀ᶠ d : ℝ in atTop, ∃ I : Finset ℕ, I.card ≤ 7 ∧
      (∀ j, j ∈ I ↔ d/8 ≤ c.mass * r j ∧ c.mass * r j ≤ 8*d) ∧
      (∀ j ∈ I, first ≤ j) ∧
      let E : Spectrum completedHilbert := (base c).F.energy
      let P := E.P (newtonColourBand d 10)
      let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
      let W (j : ℕ) := E.bounded (wide c j)
      (∀ v : completedHilbert.E, (∑ j ∈ I, N j (P v)) = P v) ∧
      (∀ j ∉ I, ∀ v, N j (P v) = 0 ∧ W j (P v) = 0) ∧
      ∀ j, (∀ v, N j (P v) = 0) ∨ (∀ v, W j (P v) = P v) := by
  filter_upwards [eventually_ge_atTop (0 : ℝ), newton_colour_windows c s first]
    with d hd hWindows
  obtain ⟨I, hCard, hMem, hFirst, hWindows⟩ := hWindows
  refine ⟨I, hCard, hMem, hFirst, ?_⟩
  intro E P N W
  let B := newtonColourBand d 10
  let f (j : ℕ) (e : ℝ) := narrow c s j e * narrow c s j e
  have hf (j : ℕ) : IsBoundedBorel (f j) := narrowSquare_borel c s j
  have hB : MeasurableSet B := measurableSet_Icc
  have hBand : B ⊆ Icc (d/2) (2*d) :=
    Icc_subset_Icc (by linarith only [hd]) (by linarith only [hd])
  have hZero {g : ℝ → ℂ} (hg : IsBoundedBorel g) (h : EqOn g 0 B)
      (v : completedHilbert.E) : E.bounded g (P v) = 0 := by
    refine (colour_bounded_congr_on_cut E hB hg (bbConst 0) h v).trans ?_
    change E.bounded (0 : ℝ → ℂ) (P v) = 0
    simpa only [zero_smul] using boundedSmul E 0 bbOne (P v)
  refine ⟨?_, ?_, ?_⟩
  · intro v
    obtain ⟨hSumBB, hSum⟩ := bounded_sum E I f hf (P v)
    have hSumOn : EqOn (∑ j ∈ I, f j) 1 B := by
      intro e he
      rw [Finset.sum_apply]
      exact (hWindows e (hBand he)).1
    change ∑ j ∈ I, E.bounded (f j) (P v) = P v
    exact hSum.symm.trans ((colour_bounded_congr_on_cut E hB hSumBB bbOne hSumOn v).trans
      (boundedOne E (P v)))
  · intro j hj v
    have hOff (e : ℝ) (he : e ∈ B) := (hWindows e (hBand he)).2 j hj
    exact ⟨hZero (hf j) (fun e he => by simp [f, (hOff e he).1]) v,
      hZero (wide_borel c j) (fun e he => (hOff e he).2) v⟩
  · intro j
    by_cases hActive : ∃ e ∈ B, narrow c s j e ≠ 0
    · obtain ⟨e₀, he₀, hn⟩ := hActive
      have hχ : s.χ j (e₀ / c.mass) ≠ 0 := fun hz => hn (by simp [narrow, hz])
      have hSupport := (s.support j).2.1 (subset_tsupport _ (Function.mem_support.mpr hχ))
      have hLo := (le_div_iff₀ (mass_pos c)).mp hSupport.1
      have hHi := (div_le_iff₀ (mass_pos c)).mp hSupport.2
      have hjPos := mul_pos (mass_pos c) (radialDyad_pos j)
      refine Or.inr fun v => (colour_bounded_congr_on_cut E hB (wide_borel c j) bbOne ?_ v).trans
        (boundedOne E (P v))
      intro e he
      apply wide_plateau
      change d - 10 * (d/1000) ≤ e₀ ∧ e₀ ≤ d + 10 * (d/1000) at he₀
      change d - 10 * (d/1000) ≤ e ∧ e ≤ d + 10 * (d/1000) at he
      exact ⟨(le_div_iff₀ hjPos).mpr (by linarith only [he₀.2, he.1, hLo, hd]),
        (div_le_iff₀ hjPos).mpr (by linarith only [he₀.1, he.2, hHi, hd])⟩
    · refine Or.inl fun v => hZero (hf j) ?_ v
      intro e he
      have hn : narrow c s j e = 0 := by
        by_contra hz
        exact hActive ⟨e, he, hz⟩
      simp [f, hn]

/-- Each squared narrow window contracts the projected vector. -/
theorem newton_colour_narrow_contract (c : Constants) (s : Schedule) (d : ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    let P := E.P (newtonColourBand d 10)
    let N (j : ℕ) := E.bounded (fun e => narrow c s j e * narrow c s j e)
    ∀ j (v : completedHilbert.E), ‖N j (P v)‖ ≤ ‖P v‖ := by
  intro E P N j v
  exact (narrowSquare_norm_le_projection c s j (P v)).trans
    ((fromSpectral E).toEvents.contract (wideSupport_measurable c j) (P v))

end QG.Scalar.Laboratory
