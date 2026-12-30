import QG.Scalar.BlackHoles.Barriers.Apertures.IncidentReturnProjection
import QG.Scalar.BlackHoles.Microscopic.Clocks.ClockSpectral

/-! Identify the unprojected common return section with the completed
physical source and isolate the vacuum-corner identity at the actual labels. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Recognition
open QG.ScalarModel.BH hiding LineFibre analyse analysed bandProject blockVector
open QG.Canonical.BH (LineFibre analyse analysed bandProject blockVector)
open QG.Canonical.IncidentCalibration QG.Canonical.IncidentCalibration.TerminalDecoder
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ}
variable {F : Barrier} {B : QG.Canonical.BH.System w f J F} {a : QG.Canonical.BH.Inputs B}

private theorem incidentLineFibre_band (j : ℕ) {v : (B.clock.H j).E}
    {y : ℝ → x.H.E} (hy : LineFibre B.clock j v y) :
    LineFibre B.clock j (QG.Canonical.ClockEntry.originalJoined B.clock j v)
      (fun s => bandProject B.clock.data j (y s)) := by
  let E := bandProject B.clock.data j
  refine ⟨E.comp_memLp' hy.1, ?_⟩
  intro z b
  change ⟪(B.clock.join j).pair z b, (B.clock.join j).left.pull E v⟫_ℂ = _
  rw [← ContinuousLinearMap.adjoint_inner_left, ← QG.Witness.pullAdjoint,
    (B.clock.join j).first, hy.2]
  simp only [ContinuousLinearMap.adjoint_inner_left, E]

private theorem incidentAnalysed_band (j : ℕ) (b z : ℝ) (y : ℝ → x.H.E) (u : ℝ) :
    analysed B.clock B.Y.Z j b z (fun s => bandProject B.clock.data j (y s)) u =
      analysed B.clock B.Y.Z j b z y u := by
  let d := B.clock.data
  let S := Icc (r j / 2) (2 * r j)
  let Q := d.C.P S
  let W := d.C.bounded (forward 1 (-u))
  have hS : MeasurableSet S := measurableSet_Icc
  have hQ : Q * Q = Q := by
    change d.C.P S * d.C.P S = _
    rw [← d.C.inter _ _ hS hS, inter_self]
  have hP : Commute d.P W := QG.Scalar.Microscopic.clockProjection_boundedCommutes d.C
    ⟨d.projected.2.1, d.projected.1⟩ d.form.2.2.1 (forwardBB 1 (-u))
  have hQW : Commute Q W := by
    ext v
    change Q (W v) = W (Q v)
    dsimp only [Q, W]
    rw [← boundedInd d.C hS, boundedMul d.C (indBB hS) (forwardBB _ _),
      boundedMul d.C (forwardBB _ _) (indBB hS), mul_comm]
  have hEW : Commute (bandProject d j) W := hQW.mul_left hP
  have hE : bandProject d j * bandProject d j = bandProject d j := by
    change (Q * d.P) * (Q * d.P) = Q * d.P
    rw [(d.form.2.2.1 S hS).mul_mul_mul_comm Q d.P, hQ, d.projected.2.1]
  have hCut (v : x.H.E) : bandProject d j (W (bandProject d j v)) = bandProject d j (W v) := by
    change ((bandProject d j * W) * bandProject d j) v = _
    rw [hEW.eq, mul_assoc, hE, ← hEW.eq, mul_apply_eq_comp]
  dsimp only [d, W] at hCut
  simp only [analysed, analyse, mul_apply_eq_comp, hCut]

/-- On each admitted release index the common return coefficient is the full
spatial analysis of the same entering vector as the transfer. -/
theorem incidentReturn_originalSection {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure) :
    ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      let l := labelAt t p
      let z := analysed B.clock B.Y.Z l.1 (BH.total l) l.2.2.1 (a.released.line R t v l.1) p.2.1
      C.pre (T.decode R t v) p = a.released.spatial.full l.1 (BH.total l) l.2.2.1 z (p.1,p.2.2) := by
  have hOriginal : ∀ᵐ p ∂sectionMeasure a R, ∀ j (hj : B.clock.s.floor ≤ j),
      (a.released.completed j hj).positive true
          (QG.Canonical.ClockEntry.originalJoined B.clock j (blockVector B.clock j v)) p =
        if p.1.1.1 = j then
          let l := p.1.1
          let z := analysed B.clock B.Y.Z j (BH.total l) l.2.2.1 (a.released.line R t v j) p.2.1
          a.released.spatial.full j (BH.total l) l.2.2.1 z (p.1,p.2.2)
        else 0 := by
    apply ae_all_iff.mpr
    intro j
    by_cases hj : B.clock.s.floor ≤ j
    · have h := (a.released.completed j hj).original (blockVector B.clock j v) _
        (incidentLineFibre_band j (a.released.lineFibre R t v j))
      have hμ : sectionMeasure a R = sectionMeasure a (r j) :=
        congrArg (fun μ : Measure Front.Fine => μ.prod (volume : Measure (ℝ × Space3))) (hMeasure j)
      filter_upwards [h.filter_mono (le_of_eq (congrArg ae hμ))] with p hp hFloor
      simpa only [CompletedInput.positive, ite_true, incidentAnalysed_band] using hp
    · exact ae_of_all _ fun _ hFloor => (hj hFloor).elim
  filter_upwards [C.resolution v, hOriginal] with p hResolution hp hAdmit
  have hFloor : B.clock.s.floor ≤ p.1.1.1 := hAdmit.1.1.1
  have hAge : t - shift (labelAt t p) = p.2.1 := by
    change t - (t - p.2.1) = p.2.1
    ring
  have hDelay : p.2.1 ∈ aboveDelay B.clock.s p.1.1.1 := by
    rw [← hAge]
    exact hAdmit.1.2.1
  rw [hResolution]
  simpa only [hFloor, hDelay, dite_true, ite_true, labelAt, atAge, BH.total] using hp p.1.1.1 hFloor

/-- The remaining corner equality is on the actual admitted product
section, with the mass, fraction and entering vector chosen by that index. -/
theorem incidentReturnAgreement_of_diagonal_vacuumCorner {T : TerminalDecoder a} {R t : ℝ}
    (C : T.ReturnChart R t) (v : x.H.E)
    (hMeasure : ∀ j, (a.released.placement R).labelMeasure = (a.released.placement (r j)).labelMeasure)
    (hCorner : ∀ᵐ p ∂sectionMeasure a R, p ∈ incidentReturnAdmission B t →
      let l := labelAt t p
      let z := analysed B.clock B.Y.Z l.1 (BH.total l) l.2.2.1 (a.released.line R t v l.1) p.2.1
      a.released.spatial.split.right.pull (QG.ScalarModel.outer x.o x.o)
        (a.released.spatial.full l.1 (BH.total l) l.2.2.1 z (p.1,p.2.2)) =
      a.released.spatial.split.pair
        (a.released.spatial.read l.1 (BH.total l) l.2.2.1 (a.read.vac z) (p.1,p.2.2)) x.o) :
    incidentReturnAgreement C v := by
  apply (incidentReturnAgreement_iff C v).2
  filter_upwards [incidentReturn_originalSection C v hMeasure, hCorner] with p hFull hp hAdmit
  have hAge : t - shift (labelAt t p) = p.2.1 := by
    change t - (t - p.2.1) = p.2.1
    ring
  have hDelay : p.2.1 ∈ aboveDelay B.clock.s (labelAt t p).1 := by
    simpa only [hAge] using hAdmit.1.2.1
  rw [hFull hAdmit]
  unfold incidentTransferInput
  rw [ite_eq_left ⟨hAdmit.1.1, hDelay, hAdmit.1.2.2, hAdmit.2⟩,
    a.released.residualCoordinates R]
  exact (hp hAdmit).symm

end QG.Scalar.Barriers
