import QG.Scalar.Measurements.Stations.Waves.StationWaveGraph
import QG.Scalar.Measurements.Stations.AngularModes.StationAxisEnergy
import QG.Scalar.Geometry.Normalization.DifferenceCalculus

/-! Return the geometric momentum bounds to the incident station axes. -/

noncomputable section

open MeasureTheory QG.ScalarModel

namespace QG.Scalar.Measurements.Stations

open Geometry.DifferenceProof (mapValid)
open private amplitude_of_ae_eq normAmp_ae_eq from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false

/-- The finite subset of the bounds of `sp:III:frame-geoslices` at time zero used here. The
same constant is required throughout the positive box. -/
structure StationWaveFrame (b R : ℝ) (T : Tangent) : Prop where
  direct : ∀ {u : Amp}, Amplitude u → normAmp (T.direct u) ≤ R * normAmp u
  inverse : ∀ j : ℕ, 0 < j → j ≤ 8 → ∀ {v : Amp}, Amplitude v →
    let w := fun p : Space3 => (1+b*‖p‖)^j
    Amplitude (weightedAmp v w) →
      Amplitude (weightedAmp (T.inverse v) w) ∧
      normAmp (weightedAmp (T.inverse v) w) ≤ R * normAmp (weightedAmp v w)

/-- The same enlarged constant controls both physical energy inequalities
and every frozen graph order for the original real synthesis. -/
theorem stationWaveGraphAxes {A B R : ℝ} (hA : 0 < A) (hB : 0 ≤ B) (hR : 0 < R) :
    ∃ C > (0:ℝ), ∀ {N : ℕ} {b : ℝ}, 0 < N → 0 ≤ b → ∀ {T : Tangent},
      StationWaveFrame b R T → ∀ {ι : Type} [Fintype ι] {f : ι → Bool → Amp},
      stationAxisEnergy N b A f →
      (∀ z : ι → Bool → ℝ, ∀ H : ℝ, (N:ℝ) ≤ H →
        normAmp ({p : Space3 | H ≤ 1+b*‖p‖ ∧ 1+b*‖p‖ < 2*H}.indicator
          (T.direct (∑ i, ∑ s, z i s • f i s)))^2 ≤
            B * ((N:ℝ)/H)^18 * ∑ i, ∑ s, (z i s)^2) →
      stationBoundedAxesOn N b C f := by
  obtain ⟨G, hG, hGraph⟩ := stationWaveGraph (mul_nonneg hR.le hA.le) hB
  let C := max A (R*G)
  have hAC : A ≤ C := le_max_left _ _
  have hGC : R*G ≤ C := le_max_right _ _
  refine ⟨C, hA.trans_le hAC, ?_⟩
  intro N b hN hb T hT ι _ f hEnergy hShell
  have hN' : 1 ≤ (N:ℝ) := by exact_mod_cast Nat.succ_le_of_lt hN
  have hQ (z : ι → Bool → ℝ) : 0 ≤ ∑ i, ∑ s, (z i s)^2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun s _ => sq_nonneg (z i s)
  have hEnergy' : stationAxisEnergy N b C f := by
    refine ⟨hEnergy.1, fun z => ?_⟩
    obtain ⟨hu, hun, hv, hlo, hhi⟩ := hEnergy.2 z
    refine ⟨hu, hun.trans (mul_le_mul_of_nonneg_right hAC (Real.sqrt_nonneg _)), hv, ?_, ?_⟩
    · exact (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg N) (hQ z)) hA hAC).trans hlo
    · exact hhi.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hAC (Nat.cast_nonneg N)) (hQ z))
  apply hEnergy'.bounded
  intro z j hj hj'
  let u := ∑ i, ∑ s, z i s • f i s
  let w := fun p : Space3 => (1+b*‖p‖)^j
  obtain ⟨hu, hun, _, _, _⟩ := hEnergy.2 z
  have hv := mapValid T.continuous.1 hu
  have hn := (hT.direct hu).trans (mul_le_mul_of_nonneg_left hun hR.le)
  rw [← mul_assoc] at hn
  obtain ⟨hg, hgn⟩ := hGraph hN' (hQ z) hb hv hn (hShell z) j hj'
  obtain ⟨ht, ht'⟩ := hT.inverse j hj hj' hv hg
  have he : weightedAmp (T.inverse (T.direct u)) w =ᵐ[volume] weightedAmp u w :=
    (T.onto u hu).2.mono fun p hp => by simp only [weightedAmp,hp]
  refine ⟨amplitude_of_ae_eq ht he, (normAmp_ae_eq he).symm.trans_le ?_⟩
  refine (ht'.trans (mul_le_mul_of_nonneg_left hgn hR.le)).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hGC (pow_nonneg (Nat.cast_nonneg N) _))
    (Real.sqrt_nonneg _)

end QG.Scalar.Measurements.Stations
