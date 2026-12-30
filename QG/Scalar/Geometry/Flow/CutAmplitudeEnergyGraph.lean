import QG.Scalar.Fields.Operators.CutGraph
import QG.Boson.GraphEstimates

/-! Cut-field propagation for weighted amplitudes in the completed Fock space. -/

noncomputable section

namespace QG.Scalar.Geometry

open ScalarModel Boson Boson.Removal Recognition Spectral

set_option maxHeartbeats 1000000 in
/-- The actual cut Weyl preserves all nonnegative free-energy graphs, with
the output order controlled by its next positive integer order. -/
theorem cutAmplitude_energy_graphControl {c : Constants} {H : Hilbert}
    (E : Shear c) (S : Sectors H) (b : WhiteBasis) {f : Amp} (hf : Amplitude f)
    (hweight : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) f)) :
    GraphControl (S.fock c.hbar).energy (E.W S b f) := by
  let A := (S.fock c.hbar).energy
  have hA : PowerScale S c.hbar A := S.energyScale c.quantum
  intro q _
  obtain ⟨j, hj⟩ := exists_nat_ge q
  let m := j + 1
  have hm : 0 < m := Nat.succ_pos j
  have hqm : q ≤ (m : ℝ) := hj.trans (Nat.cast_le.mpr (Nat.le_succ j))
  obtain ⟨s, hs, hw⟩ := hA.inverse
  obtain ⟨C, _, D, _, h⟩ := E.realizes_symbol S hs _ (graphInverse_self hA.nonnegative) hw m
  let B := C * normAmp (weightAmp (labelWeight (m + 1)) f) + D * normAmp (weightAmp (labelWeight 0) f)
  have hStone := (Fields.generators_spec E S b hf).1
  obtain ⟨T, _, Q, _, _, hQ, hg, _, hcomm⟩ :=
    extend_realization c.quantum hA.nonnegative (hA.core zero_le_one)
      (h f hf (hweight (m + 1)) (hweight 0)) (Fields.cut_graph E S b hf hStone)
  refine ⟨m, Real.exp B, Nat.cast_nonneg _, Real.exp_pos _, fun v => ?_⟩
  have hv : Graph (A.power m) (v : H.E) (A.power m v) := ⟨v.property, rfl⟩
  obtain ⟨y, hy, hyNorm⟩ := propagate_inverse hA.nonnegative hStone (Fields.cut_line E S b hf)
    m hm T Q hg hcomm 1 (A.power m v)
  rw [← (graphInverse_iff hA.nonnegative m _ _).mp hv, one_smul] at hy
  obtain ⟨z, hz, hzNorm⟩ := powerMono hA.nonnegative hqm
    ((graphInverse_iff hA.nonnegative m _ _).mpr hy)
  refine ⟨z, hz, hzNorm.trans (hyNorm.trans ?_)⟩
  rw [abs_one, mul_one]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hQ) (norm_nonneg _)

end QG.Scalar.Geometry
