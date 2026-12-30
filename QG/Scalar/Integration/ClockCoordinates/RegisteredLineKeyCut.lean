import QG.Scalar.Integration.ClockLines.RegisteredLineResolution
import QG.Scalar.Integration.Shapes.RegisteredSliceRead

/-! The original copy key cut and the positive coefficient on its fixed vectors. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.OpeningInactiveStore (inactiveLabel)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeLabel nativeLabel_measurable)
open RegisteredEmission (RawCopies)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
set_option quotPrecheck false

variable {Z : RegisteredClockBlocks} {c : Constants}
    {μ : Measure Front.Fine} [IsFiniteMeasure μ]
    {P : LineFlights (elementaryInputs c).witness Z.s}
    {A : ∀ j, Z.s.floor ≤ j → Z.LineSource P μ j}
    {g : 𝓢(ℝ, ℝ)} {hg : (∫ z : ℝ, (g z)^2) = 1} {b : ℝ}
    {V : FactorMap (elementaryBoundary c)}

local notation "release" => μ.prod (volume : Measure (ℝ × Space3))

variable {IZ : Iso (elementaryInputs c).witness.H (elementaryInputs c).witness.H}
    {C : ℝ} {N : ℕ} (D : RawCopies (elementaryInputs c).witness IZ C N)
    (Y : LineResolution A g hg b V)

/-- On its own live dyad each copy key cut is the corresponding
compressed native mask for all ages. -/
theorem lineKeyCut_eq (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1) :
    D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q =
      lineMaskEvent ((A (D.s q).1 hj).positiveRead g hg b V) ({D.s q} ×ˢ univ)
        ((measurableSet_singleton _).prod MeasurableSet.univ) := by
  let U : Set ClockLabel := {D.s q} ×ˢ univ
  have hU : MeasurableSet U := (measurableSet_singleton _).prod MeasurableSet.univ
  change (Y.σ (D.s q).1).P U * Z.half V.map true (D.s q).1 =
    lineMaskEvent ((A (D.s q).1 hj).positiveRead g hg b V) U hU
  refine Y.positive (D.s q).1 hj U hU ?_
  intro h
  have hk : (inactiveLabel (D.s q).1).1 = D.s q := mem_singleton_iff.mp h.1
  have hMass : (D.s q).2.1 = 0 :=
    (congrArg (fun s : ScalarModel.BH.IdleLaw.Setting => s.2.1) hk).symm
  have hLower : 0 < 0.45 * r (D.s q).1 := by unfold r; positivity
  have hBand := (D.band q).1
  rw [hMass] at hBand
  exact (not_le_of_gt hLower) hBand

/-- Below the floor the positive half is zero, so the key cut is zero. -/
theorem lineKeyCut_zero (q : D.Key) (hj : ¬ Z.s.floor ≤ (D.s q).1) :
    D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q = 0 := by
  have hHalf : Z.half V.map true (D.s q).1 = 0 := by
    unfold RegisteredClockBlocks.half
    exact ite_eq_right hj
  change (Y.σ (D.s q).1).P ({D.s q} ×ˢ univ) * Z.half V.map true (D.s q).1 =
    (0 : Op completedHilbert)
  rw [hHalf, mul_zero]

/-- The same positive read recovers a fixed key vector by its adjoint,
preserves its norm, and vanishes almost everywhere away from its key. -/
theorem lineKeyCut_read (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (v : completedHilbert.E) (hv : D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q v = v) :
    let F := (A (D.s q).1 hj).positiveRead g hg b V
    F.adjoint (F v) = v ∧ ‖F v‖ = ‖v‖ ∧
      ∀ᵐ p : ReleaseIndex ∂release, (nativeLabel p).1 ≠ D.s q → F v p = 0 := by
  let F : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 release :=
    (A (D.s q).1 hj).positiveRead g hg b V
  change F.adjoint (F v) = v ∧ ‖F v‖ = ‖v‖ ∧
    ∀ᵐ p : ReleaseIndex ∂release, (nativeLabel p).1 ≠ D.s q → F v p = 0
  let U : Set ClockLabel := {D.s q} ×ˢ univ
  have hU : MeasurableSet U := (measurableSet_singleton _).prod MeasurableSet.univ
  let w := mask (nativeLabel_measurable hU) (F v)
  have hw : F.adjoint w = v :=
    (DFunLike.congr_fun (lineKeyCut_eq D Y q hj) v).symm.trans hv
  have hRight : F (F.adjoint w) = w :=
    (A (D.s q).1 hj).positiveRead_mask g hg b V (Y.full _ hj) U hU v
  have hMasked : F v = w := (congrArg (fun u => F u) hw).symm.trans hRight
  have hAdj : F.adjoint (F v) = v := (congrArg (fun z => F.adjoint z) hMasked).trans hw
  refine ⟨hAdj, ?_, ?_⟩
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ),
      ← F.adjoint_inner_right, hAdj]
  · filter_upwards [mask_ae (nativeLabel_measurable hU) (F v)] with p hp hk
    have hOff : p ∉ nativeLabel ⁻¹' U := fun h => hk (mem_singleton_iff.mp h.1)
    have hpw : F v p = w p := congrArg (fun z : Lp completedHilbert.E 2 release => z p) hMasked
    exact hpw.trans (hp.trans (indicator_of_notMem hOff _))

end QG.Scalar.Integration.RegisteredClockBlocks
