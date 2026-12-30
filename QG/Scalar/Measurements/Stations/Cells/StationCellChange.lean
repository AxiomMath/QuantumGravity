import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Topology.Algebra.Support

/-! Smooth transport of compactly supported cell profiles through the radial coordinate. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The increasing coordinate transports interior cell profiles to smooth functions supported
between the image endpoints. -/
theorem stationCellChange {X : ℝ → ℝ}
    (hX : ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), ContDiffAt ℝ ∞ X x ∧ 0 < deriv X x) :
    StrictMonoOn X (Icc (-(1/2:ℝ)) (1/2)) ∧
      ∀ f : ℝ → ℝ, ContDiff ℝ ∞ f → tsupport f ⊆ Ioo (-(1/3:ℝ)) (1/3) →
        ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ tsupport g ⊆ Ioo (X (-(1/2))) (X (1/2)) ∧
          ∀ x ∈ Icc (-(1/2:ℝ)) (1/2), g (X x) = f x := by
  let cell := Icc (-(1/2:ℝ)) (1/2)
  have hContinuous : ContinuousOn X cell :=
    fun x hx => (hX x hx).1.continuousAt.continuousWithinAt
  have hMono : StrictMonoOn X cell :=
    strictMonoOn_of_deriv_pos (convex_Icc _ _) hContinuous
      (fun x hx => (hX x (interior_subset hx)).2)
  refine ⟨hMono, ?_⟩
  intro f hf hs
  classical
  let g : ℝ → ℝ := fun y => if y ∈ X '' cell then f (Function.invFunOn X cell y) else 0
  have hInverse := hMono.injOn.leftInvOn_invFunOn
  have hEval (x : ℝ) (hx : x ∈ cell) : g (X x) = f x := by
    simp only [g, ite_eq_left (mem_image_of_mem X hx), hInverse hx]

  let core := Icc (-(1/3:ℝ)) (1/3)
  let K := X '' core
  have hInterior (x : ℝ) (hx : x ∈ core) : x ∈ Ioo (-(1/2:ℝ)) (1/2) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hCoreCell : core ⊆ cell := fun x hx => Ioo_subset_Icc_self (hInterior x hx)
  have hClosed : IsClosed K := (isCompact_Icc.image_of_continuousOn
    (hContinuous.mono hCoreCell)).isClosed
  have hSupport : tsupport g ⊆ K := by
    refine closure_minimal ?_ hClosed
    intro y hy
    by_cases hyImage : y ∈ X '' cell
    · obtain ⟨x, hx, rfl⟩ := hyImage
      have hfx : f x ≠ 0 := fun hz => hy ((hEval x hx).trans hz)
      exact mem_image_of_mem X (Ioo_subset_Icc_self (hs (subset_tsupport f hfx)))
    · exact (hy (ite_eq_right hyImage)).elim
  have hInside : K ⊆ Ioo (X (-(1/2))) (X (1/2)) := by
    rintro _ ⟨x, hx, rfl⟩
    have hEndpoints : -(1/2:ℝ) ≤ 1/2 := by norm_num
    exact ⟨hMono (left_mem_Icc.mpr hEndpoints) (hCoreCell hx) (hInterior x hx).1,
      hMono (hCoreCell hx) (right_mem_Icc.mpr hEndpoints) (hInterior x hx).2⟩

  refine ⟨g, contDiff_iff_contDiffAt.mpr ?_, hSupport.trans hInside, hEval⟩
  intro y
  by_cases hy : y ∈ K
  · obtain ⟨x, hx, rfl⟩ := hy
    have hNear : cell ∈ 𝓝 x :=
      mem_of_superset (isOpen_Ioo.mem_nhds (hInterior x hx)) Ioo_subset_Icc_self
    obtain ⟨hSmooth, hDeriv⟩ := hX x (hCoreCell hx)
    have hn : (∞ : ℕ∞ω) ≠ 0 := by simp
    have hD := (hSmooth.differentiableAt hn).hasDerivAt.hasFDerivAt_equiv hDeriv.ne'
    let Y := hSmooth.localInverse hD hn
    have hY : ContDiffAt ℝ ∞ Y (X x) := hSmooth.to_localInverse hD hn
    have hStrict := hSmooth.hasStrictFDerivAt' hD hn
    have hTendsto : Tendsto Y (𝓝 (X x)) (𝓝 x) := hStrict.localInverse_tendsto
    have hRight : ∀ᶠ z in 𝓝 (X x), X (Y z) = z := hStrict.eventually_right_inverse
    apply (hf.contDiffAt.comp (X x) hY).congr_of_eventuallyEq
    filter_upwards [hTendsto.eventually hNear, hRight] with z hz hInv
    exact (congrArg g hInv.symm).trans (hEval (Y z) hz)
  · exact contDiffAt_const.congr_of_eventuallyEq
      (notMem_tsupport_iff_eventuallyEq.mp (fun h => hy (hSupport h)))

end QG.Scalar.Measurements.Stations
