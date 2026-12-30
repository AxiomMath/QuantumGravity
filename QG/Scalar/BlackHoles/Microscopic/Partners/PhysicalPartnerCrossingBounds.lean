import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContactOutgoingBound
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds

/-! The full crossing frame in the installed augmented walk. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology ComplexConjugate InnerProductSpace Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private Axis crossingFrame crossingFrame_orthogonal crossingFrame_action
  from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorComparison
open StationaryPartnerDesign (physicalTransmission physicalTransmission_bounds)

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (B : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

/-- Forward and inverse comparison on the entire crossed contact frame.
Each axis can carry an arbitrary physical spectator. -/
theorem compareCrossingFrame {m : ℕ} (hc : PartnerPorts.crosses s m)
    (v : Axis (D := D) G A (F := F) m → (walk (x := x) (H := H) G A E decay).slot.rem.E) :
    let u := ∑ j, crossingFrame G A B E decay hc j (v j)
    ‖(transmitted G A B E hmargin decay).map u - (comparison G A B E hmargin decay).map u‖ ≤
      5 * Real.sqrt (1 - P.transmission m) * ‖u‖ ∧
    ‖(transmitted G A B E hmargin decay).map.symm u -
        (comparison G A B E hmargin decay).map.symm u‖ ≤
      5 * Real.sqrt (1 - P.transmission m) * ‖u‖ := by
  let Λ := {a : Option D.Index // PartnerWalk.legal s m a}
  let Q := stationaryLabeledContact Λ (stationaryThinnedOrdinaryReduced G A F m (P.transmission m))
  let M := stationaryLabeledContact Λ (stationaryOrdinaryReduced G A F m)
  have hτ := P.transmissionBounds m hc
  have hpos := partnerExit_transmission_pos x d D P hc
  have ho := partnerCrosses_ordinary B.crossingLow B.crossingHigh hc
  have hf := crossingFrame_action G A B E hmargin decay hc (physicalTransmission P)
    (physicalTransmission_bounds P)
  have hg := crossingFrame_action G A B E hmargin decay hc (fun _ => 1)
    (fun _ => ⟨zero_le_one,le_rfl⟩)
  simp only [physicalTransmission, ite_eq_left hc] at hf
  rw [stationaryThinnedOrdinaryReduced_one] at hg
  have hnorm := stationaryLabeledPartner_contact_norm_le G A F ho ⟨hpos,hτ.2⟩ Λ
  have hnorm' : ‖Qᴴ - Mᴴ‖ ≤ 5 * Real.sqrt (1 - P.transmission m) := by
    rw [← Matrix.conjTranspose_sub, Matrix.l2_opNorm_conjTranspose]
    exact hnorm
  have hf' : ‖(Q - M).submatrix id (Function.Embedding.refl _)‖ ≤ _ := hnorm
  have hg' : ‖(Qᴴ - Mᴴ).submatrix id (Function.Embedding.refl _)‖ ≤ _ := hnorm'
  exact partnerContactFrame_vacuum_bounds _ (crossingFrame_orthogonal G A B E decay hc)
    (Function.Embedding.refl _) v (transmitted G A B E hmargin decay).map
    (comparison G A B E hmargin decay).map Q M
    (stationaryLabeledContact_unitary _ (stationaryThinnedOrdinaryReduced_unitary G A F ho hτ).1
      (stationaryThinnedOrdinaryReduced_unitary G A F ho hτ).2).1
    (stationaryLabeledContact_unitary _ (stationaryOrdinaryReduced_unitary G A F ho).1
      (stationaryOrdinaryReduced_unitary G A F ho).2).1 hf hg hf' hg'

end QG.Scalar.Microscopic.StationaryExterior
