import QG.Scalar.Integration.ClockCoordinates.RegisteredLineKeyCut

/-! The coefficient space and adjoint inverse on a fixed copy key. -/

noncomputable section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace SchwartzMap

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Witness Boson
open Canonical.ReleasedColumn (ReleaseIndex completedMomentum)
open QG.Scalar.Microscopic.ClockAnalysisDilation (ClockLabel)
open QG.Scalar.Microscopic.PhysicalPolygonRowClosure (mask mask_ae)
open QG.Scalar.Microscopic.ReleasedClockResolution (nativeLabel nativeLabel_measurable)
open RegisteredEmission (RawCopies)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
set_option quotPrecheck false

/-- A coefficient in the completed momentum space that vanishes outside
the positive age cutoff and the selected key. -/
def lineKeyInput (c : Constants) (s : Schedule) (μ : Measure Front.Fine)
    (a : ScalarModel.BH.IdleLaw.Setting)
    (z : Lp completedHilbert.E 2 (μ.prod (volume : Measure (ℝ × Space3)))) : Prop :=
  completedMomentum (x := (elementaryInputs c).witness) μ a.1 z ∧
    (∀ᵐ p : ReleaseIndex ∂μ.prod (volume : Measure (ℝ × Space3)),
      ¬ 3 * Δ s a.1 < clockSpeed s a.1 * p.2.1 → z p = 0) ∧
    ∀ᵐ p : ReleaseIndex ∂μ.prod (volume : Measure (ℝ × Space3)),
      (nativeLabel p).1 ≠ a → z p = 0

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

/-- On a fixed key the positive read belongs to the late coefficient space
supported at that key. -/
theorem lineKeyCut_input (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (v : completedHilbert.E) (hv : D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q v = v) :
    lineKeyInput c Z.s μ (D.s q) ((A (D.s q).1 hj).positiveRead g hg b V v) := by
  refine ⟨(A (D.s q).1 hj).positiveRead_momentum g hg b V (Y.full _ hj) v,
    ?_, (lineKeyCut_read D Y q hj v hv).2.2⟩
  filter_upwards [(A (D.s q).1 hj).positiveRead_ae g hg b V v] with p hp h
  exact hp.trans (ite_eq_right h)

/-- The adjoint sends a coefficient at the selected late key to a fixed
key vector, recovers the coefficient under the read, and preserves its norm. -/
theorem lineKeyCut_inverse (q : D.Key) (hj : Z.s.floor ≤ (D.s q).1)
    (z : Lp completedHilbert.E 2 release) (hz : lineKeyInput c Z.s μ (D.s q) z) :
    let F := (A (D.s q).1 hj).positiveRead g hg b V
    D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q (F.adjoint z) = F.adjoint z ∧
      F (F.adjoint z) = z ∧ ‖F.adjoint z‖ = ‖z‖ := by
  let F : completedHilbert.E →L[ℂ] Lp completedHilbert.E 2 release :=
    (A (D.s q).1 hj).positiveRead g hg b V
  have hRight : F (F.adjoint z) = z :=
    (A (D.s q).1 hj).positiveRead_rightInverse g hg b V (Y.full _ hj) z hz.1 hz.2.1
  let U : Set ClockLabel := {D.s q} ×ˢ univ
  have hU : MeasurableSet U := (measurableSet_singleton _).prod MeasurableSet.univ
  have hMask : mask (nativeLabel_measurable hU) z = z := by
    apply Lp.ext
    filter_upwards [mask_ae (nativeLabel_measurable hU) z, hz.2.2] with p hp hz'
    rw [hp]
    by_cases h : (nativeLabel p).1 = D.s q
    · have hMem : p ∈ nativeLabel ⁻¹' U := ⟨mem_singleton_iff.mpr h, mem_univ _⟩
      exact indicator_of_mem hMem z
    · have hOff : p ∉ nativeLabel ⁻¹' U := fun hMem => h (mem_singleton_iff.mp hMem.1)
      exact (indicator_of_notMem hOff z).trans (hz' h).symm
  refine ⟨?_, hRight, ?_⟩
  · have h := DFunLike.congr_fun (lineKeyCut_eq D Y q hj) (F.adjoint z)
    change D.keyCut Y.σ (Z.half V.map true) (D.s q).1 q (F.adjoint z) =
      F.adjoint (mask (nativeLabel_measurable hU) (F (F.adjoint z))) at h
    have hFixed : mask (nativeLabel_measurable hU) (F (F.adjoint z)) = z :=
      (congrArg (fun w : Lp completedHilbert.E 2 release => mask (nativeLabel_measurable hU) w)
        hRight).trans hMask
    exact h.trans (congrArg (fun w => F.adjoint w) hFixed)
  · apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), norm_sq_eq_re_inner (𝕜 := ℂ)]
    exact congrArg Complex.re ((F.adjoint_inner_right (F.adjoint z) z).trans
      (congrArg (fun w : Lp completedHilbert.E 2 release => ⟪w, z⟫_ℂ) hRight))

end QG.Scalar.Integration.RegisteredClockBlocks
