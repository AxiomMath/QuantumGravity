import QG.Scalar.Measurements.Stations.Pulses.StationCentralSpan
import QG.Scalar.Measurements.Stations.Pulses.StationMomentFrame
import QG.Scalar.Measurements.Stations.Pulses.StationMomentSkew
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCoordinates

/-! One normalized chart for any finite set of dates, both jets, and arbitrary extra axes. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open private L2Limit_target_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option maxHeartbeats 800000

open Filter MeasureTheory QG.ScalarModel QG.Boson QG.Canonical.StationFlags
open scoped Classical Topology Matrix Matrix.Norms.L2Operator

private def stationMomentChartSynthesis {κ β : Type} [Fintype κ] (f : κ → Amp) :
    Matrix κ β ℝ →ₗ[ℝ] (β → Amp) where
  toFun A j := ∑ i, A i j • f i
  map_add' A B := by
    funext j
    change (∑ i, (A i j + B i j) • f i) = (∑ i, A i j • f i) + ∑ i, B i j • f i
    simp only [add_smul, Finset.sum_add_distrib]
  map_smul' r A := by
    funext j
    change (∑ i, (r * A i j) • f i) = r • ∑ i, A i j • f i
    simp only [Finset.smul_sum, smul_smul]

theorem stationMomentChart {c : Constants} {x : Realized c} (w : Field x) (lab : Apparatus x)
    {ι α : Type} [Fintype ι] [Fintype α] (extra : α → Amp) (hExtra : ∀ i, Amplitude (extra i))
    (G : ℝ → AxisIndex ι → Amp) (u v : AxisIndex ι → Amp)
    (hg : ∀ t, Shift (fun i => G t (i,false)) (fun i => G t (i,true)))
    (hu : ∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (G s j - G 0 j)) (u j))
    (hv : ∀ j, L2Limit (𝓝[≠] (0:ℝ))
        (fun s => (s^2)⁻¹ • (G s j - G 0 j - s • u j)) (v j))
    (J : Finset ℝ) {m ω : ℝ} (hm : 0 ≤ m) (hω : 0 ≤ ω)
    (hZero : stationSynthesisBound (G 0) m)
    (hVelocity : stationSynthesisBound u (m*ω)) (hQuadratic : stationSynthesisBound v (m*ω^2))
    (hDates : ∀ s ∈ J, let ρ := ω * |s|
      stationSynthesisBound (G s) m ∧ stationSynthesisBound (G s-G 0) (m*ρ) ∧
      stationSynthesisBound (G s-G 0-s • u) (m*ρ^2) ∧
      stationSynthesisBound (G s-G 0-(s • u+s^2 • v)) (m*ρ^3)) :
    ∃ (C : Central (w := w) lab G)
      (E : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ι) ℝ)
      (Z : Matrix (AxisIndex (Fin C.modes)) α ℝ),
      let A := C.position
      let D := C.velocity
      let M := Real.sqrt 2 * m
      (∀ i, C.ambient (i,true) = Complex.I • C.ambient (i,false)) ∧
      (∀ b : AxisIndex (Fin C.modes) → ℝ, 2 * normAmp (∑ i, b i • C.ambient i)^2 = ∑ i, (b i)^2) ∧
      (∀ j, u j =ᵐ[volume] ∑ i, D i j • C.ambient i) ∧
      (∀ j, v j =ᵐ[volume] ∑ i, E i j • C.ambient i) ∧
      (∀ j, extra j =ᵐ[volume] ∑ i, Z i j • C.ambient i) ∧
      symplecticAdjoint A * D + symplecticAdjoint D * A = 0 ∧
      symplecticAdjoint A * E + symplecticAdjoint E * A + symplecticAdjoint D * D = 0 ∧
      ‖A‖ ≤ M ∧ ‖D‖ ≤ M*ω ∧ ‖E‖ ≤ M*ω^2 ∧
      ∀ s ∈ J, let ρ := ω * |s|
        ∃ B : Matrix (AxisIndex (Fin C.modes)) (AxisIndex ι) ℝ,
          (∀ j, G s j =ᵐ[volume] ∑ i, B i j • C.ambient i) ∧ ‖B‖ ≤ M ∧
          ‖B-A‖ ≤ M*ρ ∧ ‖B-A-s • D‖ ≤ M*ρ^2 ∧ ‖B-A-(s • D+s^2 • E)‖ ≤ M*ρ^3 := by
  let axes : Fin 3 → AxisIndex ι → Amp := ![G 0, u, v]
  let family : (Fin 3 × AxisIndex ι) ⊕ ((↥J × AxisIndex ι) ⊕ α) → Amp :=
    Sum.elim (fun p => axes p.1 p.2) (Sum.elim (fun p => G p.1.val p.2) extra)
  have hFamily : ∀ j, Amplitude (family j) := by
    rintro (⟨k, j⟩ | ⟨s, j⟩ | j)
    · fin_cases k
      · exact stationAxis_valid (hg 0) j
      · exact (hu j).1
      · exact (hv j).1
    · exact stationAxis_valid (hg s.val) j
    · exact hExtra j
  obtain ⟨n, f, a, hf, hI, hRep, _, hNorm⟩ := stationMomentFrame family hFamily
  let A : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ := fun i j => a i (.inl (0,j))
  let D : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ := fun i j => a i (.inl (1,j))
  let E : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ := fun i j => a i (.inl (2,j))
  let Z : Matrix (AxisIndex (Fin n)) α ℝ := fun i j => a i (.inr (.inr j))
  let synth := stationMomentChartSynthesis (β := AxisIndex ι) f
  have hA (j : AxisIndex ι) : G 0 j =ᵐ[volume] synth A j := hRep (.inl (0,j))
  have hD (j : AxisIndex ι) : u j =ᵐ[volume] synth D j := hRep (.inl (1,j))
  have hE (j : AxisIndex ι) : v j =ᵐ[volume] synth E j := hRep (.inl (2,j))
  have hZ (j : α) : extra j =ᵐ[volume] ∑ i, Z i j • f i := hRep (.inr (.inr j))
  have hBound (g : AxisIndex ι → Amp) (P : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ)
      (hP : ∀ j, g j =ᵐ[volume] synth P j) {r : ℝ} (hr : 0 ≤ r)
      (hS : stationSynthesisBound g (m * r)) : ‖P‖ ≤ Real.sqrt 2 * m * r := by
    rw [mul_assoc]
    exact (stationMomentCoordinates f hNorm g P hP (mul_nonneg hm hr) hS).2
  have hAnorm := (stationMomentCoordinates f hNorm (G 0) A hA hm hZero).2
  obtain ⟨hSkew₁, hSkew₂⟩ := stationMomentSkew_jets G u v (hg 0) (Eventually.of_forall hg) hu hv
  obtain ⟨hJet₁, hJet₂⟩ := stationMomentCoordinates_jets f hf (G 0) u v (hg 0)
    (fun j => (hu j).1) (fun j => (hv j).1) A D E hA hD hE hSkew₁ hSkew₂
  let C := stationCentral w lab G f hf A D hA (fun j => L2Limit_target_congr (hu j) (hD j))
  refine ⟨C, E, Z, hI, hNorm, hD, hE, hZ, hJet₁, hJet₂, hAnorm,
    hBound u D hD hω hVelocity, hBound v E hE (pow_nonneg hω _) hQuadratic, ?_⟩
  intro s hs ρ
  obtain ⟨hDate, hDifference, hFirstResidual, hSecondResidual⟩ := hDates s hs
  let B : Matrix (AxisIndex (Fin n)) (AxisIndex ι) ℝ := fun i j => a i (.inr (.inl (⟨s,hs⟩,j)))
  have hB (j : AxisIndex ι) : G s j =ᵐ[volume] synth B j := hRep (.inr (.inl (⟨s,hs⟩,j)))
  have hΔ (j : AxisIndex ι) : (G s - G 0) j =ᵐ[volume] synth (B - A) j := by
    simpa only [map_sub, Pi.sub_apply] using (hB j).sub (hA j)
  have hΔ₁ (j : AxisIndex ι) : (G s - G 0 - s • u) j =ᵐ[volume] synth (B - A - s • D) j := by
    simpa only [map_sub, map_smul, Pi.sub_apply, Pi.smul_apply] using
      (hΔ j).sub ((hD j).const_smul s)
  have hΔ₂ (j : AxisIndex ι) :
      (G s - G 0 - (s • u + s^2 • v)) j =ᵐ[volume] synth (B - A - (s • D + s^2 • E)) j := by
    simpa only [map_sub, map_add, map_smul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply] using
      (hΔ j).sub (((hD j).const_smul s).add ((hE j).const_smul (s^2)))
  have hρ : 0 ≤ ρ := mul_nonneg hω (abs_nonneg s)
  exact ⟨B, hB, (stationMomentCoordinates f hNorm (G s) B hB hm hDate).2,
    hBound (G s - G 0) (B - A) hΔ hρ hDifference,
    hBound (G s - G 0 - s • u) (B - A - s • D) hΔ₁ (pow_nonneg hρ _) hFirstResidual,
    hBound (G s - G 0 - (s • u + s^2 • v)) (B - A - (s • D + s^2 • E)) hΔ₂
      (pow_nonneg hρ _) hSecondResidual⟩

end QG.Scalar.Measurements.Stations
