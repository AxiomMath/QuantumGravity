import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationHomogeneousSum
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationEnergyTransfer
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicCutoffAssembly

/-! The finite-colour diagonal estimate on the exact bounded spectral compression. -/

noncomputable section
open Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Boson Fields Recognition Canonical.RadialDelay QG.Spectral

private theorem compressed_energy_graph {H : Hilbert} (E : Spectrum H) (N : ℕ) (v : H.E) :
    Graph E.operator (E.P (Ico 0 (N : ℝ)) v)
      (E.bounded (responseCalibrationRowEnergySymbol N) (E.P (Ico 0 (N : ℝ)) v)) := by
  let U := Ico (0 : ℝ) (N : ℝ)
  let f := responseCalibrationRowEnergySymbol N
  have hU : MeasurableSet U := measurableSet_Ico
  have hf := responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)
  have he : Measurable (fun x : ℝ => (x : ℂ)) := Complex.continuous_ofReal.measurable
  have hEq : (fun x : ℝ => (x : ℂ)) * ind U = f * ind U := by
    funext e
    by_cases h : e ∈ U
    · have hm : e ∈ Icc 0 (N : ℝ) := ⟨h.1, h.2.le⟩
      simp [ind, h, f, responseCalibrationRowEnergySymbol, hm]
    · simp [ind, h]
  rw [← boundedInd E hU, boundedMul E hf (indBB hU)]
  apply (graphProduct (indBB hU).1 he (graphBounded E (indBB hU) v)).mpr
  rw [hEq]
  exact graphBounded E (bbMul hf (indBB hU)) v

private theorem compressed_energy_selfAdjoint {H : Hilbert} (E : Spectrum H) (N : ℕ) :
    (E.bounded (responseCalibrationRowEnergySymbol N)).adjoint =
      E.bounded (responseCalibrationRowEnergySymbol N) := by
  rw [boundedAdj _ (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N))]
  congr 1
  funext e
  by_cases he : e ∈ Icc 0 (N : ℝ) <;> simp [responseCalibrationRowEnergySymbol, he]

/-- The diagonal bound holds uniformly over the free cut, colour and
finite prefix, for the exact bounded operators used to propagate the
integer energy graphs. -/
theorem einsteinGenerator_compressedDiagonal (c : Constants) :
    ∃ C : ℝ → ℝ, (∀ cap, 0 ≤ cap → 0 ≤ C cap) ∧
      ∀ (L : ℕ → ℝ) (hL : ∀ j, 0 < L j),
        ∃ r₀ : ℕ → ℝ, (∀ j, 1 ≤ r₀ j) ∧
          ∀ (cap : ℝ), 0 ≤ cap → ∀ (x : Realized c) (W : Windows) (start : ℝ) (first : ℕ),
            (∀ d ≥ first, Late c W d ∧ r₀ (W.stage ((2 : ℝ)^d)) ≤ (2 : ℝ)^d) →
            ∀ (i m N : ℕ) (u : x.H.E),
              let E := x.F.energy
              let Q := E.P (Ico 0 (N : ℝ))
              let D := E.bounded (responseCalibrationRowEnergySymbol N)
              let T := generator (dyad x W start cap first (einsteinTable c L hL)) i m
              let A := Q * T * Q
              ‖⟪u, (D * A - A * D) u⟫_ℂ‖ ≤ C cap * (⟪Q u,D (Q u)⟫_ℂ).re := by
  obtain ⟨C, hC, hSum⟩ := einsteinTable_finiteSubsum_commutator_homogeneous c
  refine ⟨C, hC, fun L hL => ?_⟩
  obtain ⟨r₀, hr₀, hPrice⟩ := hSum L hL
  refine ⟨r₀, hr₀, fun cap hcap x W start first hLate i m N u => ?_⟩
  intro E Q D T A
  have hD : D.adjoint = D := compressed_energy_selfAdjoint E N
  have hQ : Q.adjoint = Q := E.symm _ measurableSet_Ico
  have hCut : Q (D u) = D (Q u) :=
    wickVertexDyadic_event_multiplier E measurableSet_Ico
      (responseCalibration_rowEnergySymbol_borel (Nat.cast_nonneg N)) u
  have hGraph : Graph E.operator (Q u) (D (Q u)) :=
    compressed_energy_graph E N u
  have h := hPrice cap hcap x W start first (dyads i m) (fun d _ => hLate d)
    (Q u) (D (Q u)) hGraph
  change ‖⟪D (Q u),T (Q u)⟫_ℂ - ⟪Q u,T (D (Q u))⟫_ℂ‖ ≤ _ at h
  simp only [A, sub_apply, mul_apply_eq_comp, inner_sub_right]
  rw [← ContinuousLinearMap.adjoint_inner_left D, hD, ← ContinuousLinearMap.adjoint_inner_left Q,
    hQ, ← ContinuousLinearMap.adjoint_inner_left Q, hQ, hCut]
  exact h

end QG.Scalar.Scattering.ParticleCalibration
