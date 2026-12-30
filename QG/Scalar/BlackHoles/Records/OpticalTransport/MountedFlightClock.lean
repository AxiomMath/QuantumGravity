import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightPropagation
import QG.Scalar.BlackHoles.Records.Outgoing.ClockProjectionResidual

/-! Comparison of a full-clock flight path with the exact autonomous engine
at an arbitrary reached interval, including the finite-clock spill. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness

variable {c : Constants} {x : Realized c} {d : Mesh} {R : ℝ} {E : Base x d R}

/-- The full-clock comparison residual and the discarded clock band both
enter the exact evolution estimate on a signed-date subinterval. The
coefficient of the discarded band is the actual schedule norm bound. -/
theorem autonomous_projected_residual_between (Y : Engine E)
    {C a b : ℝ} (hab : a ≤ b) (hC : ∀ q, ‖Y.schedule q‖ ≤ C)
    (U : Iso Y.H (ClockL2 E.kit.H))
    (hU : Y.control = sandwich U.toContinuousLinearMap
      (clockMultiply Y.schedule Y.positive.2.1 hC))
    (input : Y.H.E) {φ φ' bare tick residual : ℝ → (ClockL2 E.kit.H).E}
    (hd : ∀ s ∈ Icc a b, HasDerivAt φ (φ' s) s)
    (hb : ∀ s ∈ Icc a b, Graph Y.base.operator (U.toContinuousLinearMap.adjoint (φ s))
      (U.toContinuousLinearMap.adjoint (bare s)))
    (hp : ∀ s ∈ Icc a b, U.toContinuousLinearMap.adjoint (tick s) =
      clockTick Y (U.toContinuousLinearMap.adjoint (φ s)))
    (hr : ∀ s ∈ Icc a b, residual s = Complex.I • φ' s - bare s - tick s -
      clockMultiply Y.schedule Y.positive.2.1 hC (φ s))
    (hi : IntervalIntegrable residual volume a b) :
    let A := U.toContinuousLinearMap.adjoint
    let budget := ‖input - A (φ a)‖ +
      ∫ s in a..b, ‖residual s‖ + C * ‖(1 - projector U) (φ s)‖
    ‖Y.evolution (b - a) input - A (φ b)‖ ≤ budget ∧
      ‖U (Y.evolution (b - a) input) - φ b‖ ≤
        budget + ‖(1 - projector U) (φ b)‖ := by
  let A := U.toContinuousLinearMap.adjoint
  let K := clockMultiply Y.schedule Y.positive.2.1 hC
  let P := 1 - projector U
  let r (s : ℝ) := A (residual s + K (P (φ s)))
  let Hφ (s : ℝ) := Complex.I • A (φ' s) - r s
  have hc : ContinuousOn φ (Icc a b) := fun s hs => (hd s hs).continuousAt.continuousWithinAt
  have hP : ContinuousOn (fun s => P (φ s)) (Icc a b) := P.continuous.comp_continuousOn hc
  have hspill : IntervalIntegrable (fun s => K (P (φ s))) volume a b :=
    (K.continuous.comp_continuousOn hP).intervalIntegrable_of_Icc hab
  have hir : IntervalIntegrable r volume a b :=
    intervalIntegrable_iff.mpr (A.integrable_comp (hi.add hspill).def')
  have hbudget : IntervalIntegrable (fun s => ‖residual s‖ + C * ‖P (φ s)‖) volume a b :=
    hi.norm.add (hP.norm.const_mul C |>.intervalIntegrable_of_Icc hab)
  have hlocal (s : ℝ) (hs : s ∈ Icc a b) :
      HasDerivAt (fun t => A (φ t)) (A (φ' s)) s ∧
        Graph Y.total.operator (A (φ s)) (Hφ s) ∧
        ‖r s‖ ≤ ‖residual s‖ + C * ‖P (φ s)‖ := by
    obtain ⟨u, hdu, hgu, hru, hnu⟩ :=
      autonomous_projected_residual Y hC U hU (hd s hs) (hb s hs) (hp s hs) (hr s hs)
    change r s = Complex.I • A (φ' s) - u at hru
    have he : Hφ s = u := by
      dsimp only [Hφ]
      rw [hru, sub_sub_cancel]
    exact ⟨hdu, he ▸ hgu, hnu⟩
  have hf := autonomous_residual_between Y hab input
    (fun s hs => (hlocal s hs).1) (fun s hs => (hlocal s hs).2.1)
    (fun s _ => (sub_sub_cancel (Complex.I • A (φ' s)) (r s)).symm) hir
  have ht := hf.trans (add_le_add le_rfl
    (intervalIntegral.integral_mono_on hab hir.norm hbudget fun s hs => (hlocal s hs).2.2))
  refine ⟨ht, ?_⟩
  have hsplit : U (Y.evolution (b - a) input) - φ b =
      U (Y.evolution (b - a) input - A (φ b)) - P (φ b) := by
    change _ = U (Y.evolution (b - a) input - A (φ b)) - (φ b - U (A (φ b)))
    rw [map_sub]
    abel
  rw [hsplit]
  exact (norm_sub_le _ _).trans (by rw [U.norm_map]; exact add_le_add ht le_rfl)

end QG.Scalar.Records
