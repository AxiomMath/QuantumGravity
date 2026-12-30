import QG.Scalar.Measurements.Stations.Writing.StationCopyRim
import QG.Scalar.Measurements.Stations.Writing.StationCopyChange

/-! Substitution of the scaled clipped force in the independent pilot word. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness

namespace QG.Scalar.Measurements.Stations

open QG.Scalar.Evaporation.TerminalPhaseGraph (originalSectors)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {K Y : Hilbert}

theorem StationCopy.rim (C : StationCopy x) (w : Field x) (R : Split x.H K Y)
    (D : Canonical.PilotSettings.Design) {d : ℝ} (hd : 1 ≤ d) {f : Amp} (hf : Amplitude f) :
    (C.install R).left.pull (stationRimOp D w R d f) =
      stationRimOp D w R d (stationCopyAmp C.E f) := by
  obtain ⟨V,⟨B⟩⟩ := hasSplit C.K K
  obtain ⟨P,_,hP,_⟩ := Records.reassociateSplit_exists C.J R B
  refine Eq.trans (b := stationRimOp D w P d f) ?_
    (stationCopyRim w P R D hd hf (stationCopyAmp_valid C.E hf).1 (fun t => ?_))
  · rw [stationRimOp,stationRimOp,C.field,hP]
  · rw [hP,← C.field,C.line R hf]

/-- One Fourier constant for all clipped drives, before the choice of
angle or apparatus. The error uses the actual omitted amplitude. -/
theorem stationCopyForce (D : Canonical.PilotSettings.Design) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {c : Constants} {x : Realized c} {K Y : Hilbert}
      (w : Field x) (R : Split x.H K Y) {ι : Type} {V : ι → Submodule ℂ RealFrameAmbient}
      [∀ i, CompleteSpace (V i)] (C : StationCopies x V) (i : ι)
      {d : ℝ}, 1 ≤ d → ∀ {f : Amp}, Amplitude f →
      let A := stationRimOp D w R d f
      StationWeylCost (originalSectors x) R A (2*B*normAmp f) ∧
      StationColumnChange x R ((C.common.install R).left.pull A)
        (((C.own i).install R).left.pull A)
        (B*(1+normAmp f)*(2*‖ampLp f - (V i).starProjection (ampLp f)‖)) := by
  obtain ⟨B,hB,h⟩ := stationRimChange D
  refine ⟨B,hB,?_⟩
  intro c x K Y w R ι V _ C i d hd f hf A
  refine ⟨(h w R hd hf hf).1,?_⟩
  dsimp only [A]
  rw [C.common.rim w R D hd hf,(C.own i).rim w R D hd hf]
  obtain ⟨hg,_,hn⟩ := stationCopyAmp_valid C.common.E hf
  have hδ := (h w R hd hg (stationCopyAmp_valid (C.own i).E hf).1).2
  rw [hn] at hδ
  have hf₀ : 0 ≤ normAmp f := Real.sqrt_nonneg _
  exact hδ.mono (mul_le_mul_of_nonneg_left (C.change i hf) (by positivity))

end QG.Scalar.Measurements.Stations
