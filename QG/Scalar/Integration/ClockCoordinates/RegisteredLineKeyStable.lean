import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyPut
import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyRange
import QG.Scalar.Integration.ClockLines.RegisteredLineCharacters

/-! The orthogonal projection to the late coefficient space and its
stability under the physical actions on the original release measure. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open Canonical.SpatialInput (translate)
open QG.Scalar.Binding.MovingAttachmentRotation (restLift)
open RegisteredEmission (RawCopies)
open private momentumSpectral from QG.Scalar.BlackHoles.Microscopic.Clocks.LateMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 400000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {Z : RegisteredClockBlocks} {c : Constants}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}

local notation "release" => μ.prod (volume : Measure (ℝ × Space3))
local notation "X" => (elementaryInputs c).witness
local notation "sgn" => (X).θ.boundary.symmetry.sign

variable {IZ : Iso (elementaryInputs c).witness.H (elementaryInputs c).witness.H}
    {C : ℝ} {N : ℕ} (D : RawCopies (elementaryInputs c).witness IZ C N)
    (Y : LineResolution A g hg b V)

local notation "read[" q "," h "]" => (A (Prod.fst (D.s q)) h).positiveRead g hg b V
local notation "cut[" q "]" => D.keyCut Y.σ (Z.half V.map true) (Prod.fst (D.s q)) q
include Y

/-- The positive read compresses the physical key cut to the orthogonal
projection onto late release coefficients for that key. -/
theorem exists_lineKeyProjection (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1) :
    ∃ K : Lp completedHilbert.E 2 release →L[ℂ] Lp completedHilbert.E 2 release,
      (∀ z, lineKeyInput c Z.s μ (D.s q) (K z)) ∧
      (∀ z, ‖K z‖ ≤ ‖z‖) ∧
      (∀ z, lineKeyInput c Z.s μ (D.s q) z → K z = z) := by
  let F : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 release := read[q,hj]
  let Q : completedHilbert.E →L[ℂ] completedHilbert.E := cut[q]
  let K := F.comp (Q.comp F.adjoint)
  obtain ⟨hp, _⟩ := D.lineKeyCut_laws Y q
  have hRange (z : Lp completedHilbert.E 2 release) : lineKeyInput c Z.s μ (D.s q) (K z) :=
    lineKeyCut_input D Y q hj (Q (F.adjoint z)) (DFunLike.congr_fun hp.2 (F.adjoint z))
  have hFix (z : Lp completedHilbert.E 2 release) (hz : lineKeyInput c Z.s μ (D.s q) z) :
      K z = z := by
    obtain ⟨hCut, hRead, _⟩ := lineKeyCut_inverse D Y q hj z hz
    change Q (F.adjoint z) = F.adjoint z at hCut
    change F (Q (F.adjoint z)) = z
    rw [hCut]
    exact hRead
  have hProject : IsStarProjection K := by
    refine ⟨ContinuousLinearMap.ext (fun z => hFix (K z) (hRange z)), ?_⟩
    have hQ : Q.adjoint = Q := hp.1
    change (F.comp (Q.comp F.adjoint)).adjoint = F.comp (Q.comp F.adjoint)
    simp only [adjoint_comp, adjoint_adjoint, hQ, comp_assoc]
  exact ⟨K, hRange, fun z => by
    simpa only [one_mul] using K.le_of_opNorm_le (IsStarProjection.norm_le K hProject) z,
    hFix⟩

/-- Spatial translation preserves the late coefficient space of a live key. -/
theorem lineKeyInput_shift (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (y : Space3) (z w : Lp completedHilbert.E 2 release)
    (hz : lineKeyInput c Z.s μ (D.s q) z)
    (hw : ∀ᵐ p : ReleaseIndex ∂release, w p = z (p.1,p.2.1,p.2.2 - y)) :
    lineKeyInput c Z.s μ (D.s q) w := by
  let v := read[q,hj].adjoint z
  obtain ⟨hv, hRead, _⟩ := lineKeyCut_inverse D Y q hj z hz
  obtain ⟨hp, hActions⟩ := D.lineKeyCut_laws Y q
  have hCuts (U : Set Space3) (hU : MeasurableSet U) :
      Commute cut[q] ((momentumSpectral X).P U) := by
    change Commute cut[q] (QG.Scalar.Binding.RowMomentum.cut X U)
    exact hActions.momentum _ ((measurable_const_smul (c.length / c.hbar)) hU)
  have hTranslate : Commute cut[q] (translate X y) := by
    rw [← lineCharacters_translate X y]
    exact QG.Scalar.Microscopic.clockProjection_boundedCommutes (momentumSpectral X) ⟨hp.2, hp.1⟩
      hCuts (lineCharacters.bb y)
  have hFixed : cut[q] (translate X y v) = translate X y v :=
    (DFunLike.congr_fun hTranslate.eq v).trans (congrArg (translate X y) hv)
  have hMotion := ((A _ hj).positiveRead_actions g hg b V Y.reversal (Y.shift _ hj)).1 y v
  rw [hRead] at hMotion
  have hEq : w = read[q,hj] (translate X y v) := by
    apply Lp.ext
    filter_upwards [hw, hMotion] with p hpw hpm
    exact hpw.trans hpm.symm
  rw [hEq]
  exact lineKeyCut_input D Y q hj _ hFixed

/-- Scalar sign with front reversal preserves the late coefficient space
of a live key. -/
theorem lineKeyInput_scalar (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (z w : Lp completedHilbert.E 2 release)
    (hz : lineKeyInput c Z.s μ (D.s q) z)
    (hw : ∀ᵐ p : ReleaseIndex ∂release, w p = sgn (z (Front.reverse p.1,p.2))) :
    lineKeyInput c Z.s μ (D.s q) w := by
  let v := read[q,hj].adjoint z
  obtain ⟨hv, hRead, _⟩ := lineKeyCut_inverse D Y q hj z hz
  have hActions := (D.lineKeyCut_laws Y q).2
  have hFixed : cut[q] (sgn v) = sgn v :=
    (hActions.scalar v).trans (congrArg sgn hv)
  have hMotion := ((A _ hj).positiveRead_actions g hg b V Y.reversal (Y.shift _ hj)).2.1 v
  rw [hRead] at hMotion
  have hEq : w = read[q,hj] (sgn v) := by
    apply Lp.ext
    filter_upwards [hw, hMotion] with p hpw hpm
    exact hpw.trans hpm.symm
  rw [hEq]
  exact lineKeyCut_input D Y q hj _ hFixed

/-- Rest rotation preserves the late coefficient space of a live key. -/
theorem lineKeyInput_rotation (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (R : Lorentz) (hR : R.L (1,0) = (1,0))
    (z w : Lp completedHilbert.E 2 release)
    (hz : lineKeyInput c Z.s μ (D.s q) z)
    (hw : ∀ᵐ p : ReleaseIndex ∂release, w p =
      (X).F.boost R (z (p.1,p.2.1,(restLift R hR).momentum.symm p.2.2))) :
    lineKeyInput c Z.s μ (D.s q) w := by
  let v := read[q,hj].adjoint z
  obtain ⟨hv, hRead, _⟩ := lineKeyCut_inverse D Y q hj z hz
  have hActions := (D.lineKeyCut_laws Y q).2
  have hFixed : cut[q] ((X).F.boost R v) = (X).F.boost R v :=
    (hActions.rotation R hR v).trans (congrArg ((X).F.boost R) hv)
  have hMotion := ((A _ hj).positiveRead_actions g hg b V Y.reversal (Y.shift _ hj)).2.2 R hR v
  rw [hRead] at hMotion
  have hEq : w = read[q,hj] ((X).F.boost R v) := by
    apply Lp.ext
    filter_upwards [hw, hMotion] with p hpw hpm
    exact hpw.trans hpm.symm
  rw [hEq]
  exact lineKeyCut_input D Y q hj _ hFixed


end QG.Scalar.Integration.RegisteredClockBlocks
