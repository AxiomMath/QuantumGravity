import QG.Scalar.Measurements.Stations.Pulses.StationPulseWriter
import QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter
open private l2_tendsto_ampLp from QG.Scalar.Fields.Returns.Laws.ReturnCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

open QG.ScalarModel QG.Boson QG.Canonical.StationFlags MeasureTheory Set
open scoped Classical Matrix Matrix.Norms.L2Operator Topology
variable {α β ι : Type} [Fintype α] [Fintype β] [Fintype ι]
structure StationRowSynthesis (u v : AxisIndex β → Amp) (a b a' b' : AxisIndex α → Amp)
    (g : ℝ → AxisIndex ι → Amp) (y y' : AxisIndex ι → Amp) (m ω δ ν : ℝ) : Prop where
  shiftU : Shift (fun j => u (j,false)) (fun j => u (j,true))
  shiftV : Shift (fun j => v (j,false)) (fun j => v (j,true))
  shiftA : Shift (fun j => a (j,false)) (fun j => a (j,true))
  shiftA' : Shift (fun j => a' (j,false)) (fun j => a' (j,true))
  validB : ∀ j, Amplitude (b j)
  validB' : ∀ j, Amplitude (b' j)
  validY : ∀ j, Amplitude (y j)
  validY' : ∀ j, Amplitude (y' j)
  writer : stationSynthesisBound u m ∧ stationSynthesisBound v m ∧ stationSynthesisBound (u-v) (m*ν)
  reader : stationSynthesisBound a m ∧ stationSynthesisBound b m ∧
    stationSynthesisBound a' m ∧ stationSynthesisBound b' m ∧ stationSynthesisBound (a-a') (m*ν)
  dates : stationSynthesisBound (b-a) δ ∧ stationSynthesisBound (b'-a') δ
  reference : stationSynthesisBound y m ∧ stationSynthesisBound y' (m*ω) ∧
    stationSynthesisBound (g 0-y) (m*ν)
  velocity : ∃ h : AxisIndex ι → Amp,
    (∀ j, L2Limit (𝓝[≠] (0:ℝ)) (fun s => s⁻¹ • (g s j - g 0 j)) (h j)) ∧
    stationSynthesisBound (h-y') (m*ω*ν)

theorem StationRowSynthesis.chart {u v : AxisIndex β → Amp} {a b a' b' : AxisIndex α → Amp}
    {g : ℝ → AxisIndex ι → Amp} {y y' : AxisIndex ι → Amp} {m ω δ ν σ : ℝ}
    (h : StationRowSynthesis u v a b a' b' g y y' m ω δ ν)
    {c : Constants} {x : Realized c} (w : Field x) (lab : Apparatus x)
    (hm : 0 ≤ m) (hω : 0 ≤ ω) (hδ : 0 ≤ δ) (hν : 0 ≤ ν)
    (hT : StationPulseTaylor g σ ω m)
    (J : Finset ℝ) (hJ : (↑J : Set ℝ) ⊆ Icc (-σ) σ) :
    ∃ (Z : Central (w := w) lab g)
      (E : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ι) ℝ)
      (U V : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex β) ℝ)
      (A B A' B' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex α) ℝ)
      (Y Y' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ι) ℝ),
      let M := Real.sqrt 2*m
      let R := Z.position
      let D := Z.velocity
      (∀ j, Z.ambient (j,true) = Complex.I • Z.ambient (j,false)) ∧
      (∀ j, u j =ᵐ[volume] ∑ i, U i j • Z.ambient i) ∧
      (∀ j, v j =ᵐ[volume] ∑ i, V i j • Z.ambient i) ∧
      (∀ j, b j =ᵐ[volume] ∑ i, B i j • Z.ambient i) ∧
      (∀ j, b' j =ᵐ[volume] ∑ i, B' i j • Z.ambient i) ∧
      (∀ j, y j =ᵐ[volume] ∑ i, Y i j • Z.ambient i) ∧
      (∀ j, y' j =ᵐ[volume] ∑ i, Y' i j • Z.ambient i) ∧
      symplecticAdjoint U * U = 1 ∧ symplecticAdjoint V * V = 1 ∧
      symplecticAdjoint A * A = 1 ∧ symplecticAdjoint A' * A' = 1 ∧
      ‖U‖ ≤ M ∧ ‖V‖ ≤ M ∧ ‖A‖ ≤ M ∧ ‖B‖ ≤ M ∧ ‖A'‖ ≤ M ∧ ‖B'‖ ≤ M ∧
      ‖U-V‖ ≤ M*ν ∧ ‖B-A‖ ≤ Real.sqrt 2*δ ∧ ‖B'-A'‖ ≤ Real.sqrt 2*δ ∧ ‖A-A'‖ ≤ M*ν ∧
      ‖R‖ ≤ M ∧ ‖Y‖ ≤ M ∧ ‖R-Y‖ ≤ M*ν ∧
      ‖D‖ ≤ M*ω ∧ ‖Y'‖ ≤ M*ω ∧ ‖D-Y'‖ ≤ M*ω*ν ∧
      symplecticAdjoint R * D + symplecticAdjoint D * R = 0 ∧
      symplecticAdjoint R * E + symplecticAdjoint E * R + symplecticAdjoint D * D = 0 ∧
      ‖E‖ ≤ M*ω^2 ∧
      ∀ s ∈ J, let ρ := ω * |s|
        ∃ X : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ι) ℝ,
          (∀ j, g s j =ᵐ[volume] ∑ i, X i j • Z.ambient i) ∧ ‖X‖ ≤ M ∧
          ‖X-R‖ ≤ M*ρ ∧ ‖X-R-s • D‖ ≤ M*ρ^2 ∧ ‖X-R-(s • D+s^2 • E)‖ ≤ M*ρ^3 := by
  obtain ⟨hg, velocity, quadratic, hVelocity, hQuadratic, h₀, h₁, h₂, hTests⟩ := hT
  let writerAxes : Fin 2 → AxisIndex β → Amp := ![u, v]
  let readerAxes : Fin 4 → AxisIndex α → Amp := ![a, b, a', b']
  let referenceAxes : Fin 2 → AxisIndex ι → Amp := ![y, y']
  let extra : (Fin 2 × AxisIndex β) ⊕ ((Fin 4 × AxisIndex α) ⊕ (Fin 2 × AxisIndex ι)) → Amp :=
    Sum.elim (fun p => writerAxes p.1 p.2)
      (Sum.elim (fun p => readerAxes p.1 p.2) (fun p => referenceAxes p.1 p.2))
  have hExtra : ∀ j, Amplitude (extra j) := by
    rintro (⟨k, j⟩ | ⟨k, j⟩ | ⟨k, j⟩)
    · fin_cases k
      · exact stationAxis_valid h.shiftU j
      · exact stationAxis_valid h.shiftV j
    · fin_cases k
      · exact stationAxis_valid h.shiftA j
      · exact h.validB j
      · exact stationAxis_valid h.shiftA' j
      · exact h.validB' j
    · fin_cases k
      · exact h.validY j
      · exact h.validY' j
  obtain ⟨Z, E, coefficients, hI, hNorm, hVelocityAxes, _, hCoordinates,
      hJet₁, hJet₂, hR, hD, hE, hDates⟩ :=
    stationMomentChart w lab extra hExtra g velocity quadratic hg hVelocity hQuadratic J
      hm hω h₀ h₁ h₂ (fun s hs => hTests s (hJ hs))
  let U : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex β) ℝ :=
    fun i j => coefficients i (.inl (0,j))
  let V : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex β) ℝ :=
    fun i j => coefficients i (.inl (1,j))
  let A : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex α) ℝ :=
    fun i j => coefficients i (.inr (.inl (0,j)))
  let B : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex α) ℝ :=
    fun i j => coefficients i (.inr (.inl (1,j)))
  let A' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex α) ℝ :=
    fun i j => coefficients i (.inr (.inl (2,j)))
  let B' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex α) ℝ :=
    fun i j => coefficients i (.inr (.inl (3,j)))
  let Y : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ι) ℝ :=
    fun i j => coefficients i (.inr (.inr (0,j)))
  let Y' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex ι) ℝ :=
    fun i j => coefficients i (.inr (.inr (1,j)))
  have hU (j : AxisIndex β) : u j =ᵐ[volume] ∑ i, U i j • Z.ambient i :=
    hCoordinates (.inl (0,j))
  have hV (j : AxisIndex β) : v j =ᵐ[volume] ∑ i, V i j • Z.ambient i :=
    hCoordinates (.inl (1,j))
  have hA (j : AxisIndex α) : a j =ᵐ[volume] ∑ i, A i j • Z.ambient i :=
    hCoordinates (.inr (.inl (0,j)))
  have hB (j : AxisIndex α) : b j =ᵐ[volume] ∑ i, B i j • Z.ambient i :=
    hCoordinates (.inr (.inl (1,j)))
  have hA' (j : AxisIndex α) : a' j =ᵐ[volume] ∑ i, A' i j • Z.ambient i :=
    hCoordinates (.inr (.inl (2,j)))
  have hB' (j : AxisIndex α) : b' j =ᵐ[volume] ∑ i, B' i j • Z.ambient i :=
    hCoordinates (.inr (.inl (3,j)))
  have hY (j : AxisIndex ι) : y j =ᵐ[volume] ∑ i, Y i j • Z.ambient i :=
    hCoordinates (.inr (.inr (0,j)))
  have hY' (j : AxisIndex ι) : y' j =ᵐ[volume] ∑ i, Y' i j • Z.ambient i :=
    hCoordinates (.inr (.inr (1,j)))
  have hBound {κ : Type} [Fintype κ] {f : AxisIndex κ → Amp}
      {P : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex κ) ℝ}
      (hP : ∀ j, f j =ᵐ[volume] ∑ i, P i j • Z.ambient i)
      {r : ℝ} (hr : 0 ≤ r) (hf : stationSynthesisBound f r) : ‖P‖ ≤ Real.sqrt 2 * r :=
    (stationMomentCoordinates Z.ambient hNorm f P hP hr hf).2
  have hDifference {κ : Type} [Fintype κ] {f f' : AxisIndex κ → Amp}
      {P P' : Matrix (AxisIndex (Fin Z.modes)) (AxisIndex κ) ℝ}
      (hP : ∀ j, f j =ᵐ[volume] ∑ i, P i j • Z.ambient i)
      (hP' : ∀ j, f' j =ᵐ[volume] ∑ i, P' i j • Z.ambient i)
      {r : ℝ} (hr : 0 ≤ r) (hf : stationSynthesisBound (f-f') r) :
      ‖P-P'‖ ≤ Real.sqrt 2 * r := by
    refine hBound (fun j => ?_) hr hf
    simpa only [Pi.sub_apply, Matrix.sub_apply, sub_smul, Finset.sum_sub_distrib] using
      (hP j).sub (hP' j)
  obtain ⟨otherVelocity, hOtherVelocity, hVelocityDifference⟩ := h.velocity
  have hOtherAxes (j : AxisIndex ι) : otherVelocity j =ᵐ[volume] ∑ i, Z.velocity i j • Z.ambient i := by
    have he := tendsto_nhds_unique (l2_tendsto_ampLp (hOtherVelocity j))
      (l2_tendsto_ampLp (hVelocity j))
    exact (frameRep_ampLp (hOtherVelocity j).1).symm.trans
      ((he ▸ frameRep_ampLp (hVelocity j).1).trans (hVelocityAxes j))
  have hmν := mul_nonneg hm hν
  have hmω := mul_nonneg hm hω
  refine ⟨Z, E, U, V, A, B, A', B', Y, Y', hI, hU, hV, hB, hB', hY, hY',
    (stationSkew_coordinates Z.symplectic h.shiftU U hU).2,
    (stationSkew_coordinates Z.symplectic h.shiftV V hV).2,
    (stationSkew_coordinates Z.symplectic h.shiftA A hA).2,
    (stationSkew_coordinates Z.symplectic h.shiftA' A' hA').2,
    hBound hU hm h.writer.1, hBound hV hm h.writer.2.1,
    hBound hA hm h.reader.1, hBound hB hm h.reader.2.1,
    hBound hA' hm h.reader.2.2.1, hBound hB' hm h.reader.2.2.2.1,
    ?_, hDifference hB hA hδ h.dates.1, hDifference hB' hA' hδ h.dates.2, ?_,
    hR, hBound hY hm h.reference.1, ?_, hD, ?_, ?_, hJet₁, hJet₂, hE, hDates⟩
  · simpa only [← mul_assoc] using hDifference hU hV hmν h.writer.2.2
  · simpa only [← mul_assoc] using hDifference hA hA' hmν h.reader.2.2.2.2
  · simpa only [← mul_assoc] using hDifference Z.central hY hmν h.reference.2.2
  · simpa only [← mul_assoc] using hBound hY' hmω h.reference.2.1
  · simpa only [← mul_assoc] using
      hDifference hOtherAxes hY' (mul_nonneg hmω hν) hVelocityDifference

end QG.Scalar.Measurements.Stations
