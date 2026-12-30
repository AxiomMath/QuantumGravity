import QG.Scalar.Laboratory.Communication.Controllers.JointLinear
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph

/-! Ordinary Stone insertion on the maximal joint graph with a polynomial
label weight. -/

noncomputable section
open scoped InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition QG.Spectral Removal QG.Scalar.Fields
open private Sectors.inverse_waves from QG.Boson.Scale

variable {H : Hilbert}

/-- The bounded realization and its conjugation on the shifted joint
free-energy and occupation scale. -/
theorem ordinary_linear_joint_graph {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    let E := S.jointEnergy h 1
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (jointLabelWeight (m + 1)) f) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • f)) →
      let B := C * normAmp (weightAmp (jointLabelWeight (m + 1)) f)
      ∃ T U Q : Op H, ‖T‖ ≤ B ∧ ‖U‖ ≤ B ∧ ‖Q‖ ≤ B ∧
        (∀ v, Graph X.operator (graphInverse E 1 v) (T v)) ∧
        (∀ v, T (graphInverse E m v) = graphInverse E m (U v)) ∧
        (∀ v, T (graphInverse E m v) - graphInverse E m (T v) =
          graphInverse E m (Q (graphInverse E 1 v))) := by
  let E := S.jointEnergy h 1
  have hE := S.jointScale hh zero_le_one
  have hw : InverseWaves S (leg h 1) (graphInverse E) := by
    apply Sectors.inverse_waves S hE.nonnegative hh zero_le_one
    intro n v w hg
    exact ((shellEnergy h 1).spectral_graph S (powerMeas n) v w).mp hg
  obtain ⟨C, hC, hRealize⟩ :=
    joint_realizes_linear S hh.le _ (graphInverse_self hE.nonnegative) hw m
  refine ⟨C, hC, fun {f} hf hfw {X} hStone => ?_⟩
  exact extend_realization hh hE.nonnegative (hE.core zero_le_one)
    (hRealize f hf hfw) fun u => by
      obtain ⟨y, hy, hsymbol⟩ := ordinary_graph S hf (config_valid u) hStone
      exact ⟨y, hy, fun z => hsymbol (config_valid z)⟩

/-- One ordinary Stone insertion costs one graph order and the ordinary
polynomial weight of the inserted label. -/
theorem ordinary_linear_joint_insertion {h : ℝ} (S : Sectors H) (hh : 0 < h) (m : ℕ) :
    let E := S.jointEnergy h 1
    ∃ C > (0 : ℝ), ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (jointLabelWeight (m + 1)) f) →
      ∀ {X : Spectrum H}, Stone X (fun t => S.displacement (t • f)) →
      ∀ {v z}, Graph (E.power (m + 1 : ℕ)) v z →
        ∃ y, Graph X.operator v y ∧
          E.graphBound m y (C * normAmp (weightAmp (jointLabelWeight (m + 1)) f) * ‖z‖) := by
  let E := S.jointEnergy h 1
  have hE := S.joint_nonnegative hh zero_le_one
  obtain ⟨C, hC, hPrice⟩ := ordinary_linear_joint_graph S hh m
  refine ⟨C, hC, fun {f} hf hfw {X} hStone {v z} hv => ?_⟩
  obtain ⟨T, U, _, _, hU, _, hT, hTransport, _⟩ := hPrice hf hfw hStone
  have hInput : v = graphInverse E 1 (graphInverse E m z) := by
    rw [← graphInverse_add hE, Nat.add_comm 1 m]
    exact (graphInverse_iff hE (m + 1) _ _).mp hv
  refine ⟨T (graphInverse E m z), ?_, U z, ?_, ?_⟩
  · rw [hInput]
    exact hT _
  · exact (graphInverse_iff hE m _ _).mpr (hTransport z)
  · exact (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right hU (norm_nonneg z))

end QG.Scalar.Measurements.Laboratory
