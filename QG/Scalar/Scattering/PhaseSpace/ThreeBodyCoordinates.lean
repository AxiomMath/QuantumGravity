import QG.Scalar.Scattering.PhaseSpace.PairRestMeasure

/-! Adding a separately observed null leg to the two-body total. -/

noncomputable section
open MeasureTheory Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

/-- The soft leg must leave a future timelike remainder for the two hard legs. -/
def threeBodySoftDomain (P : Four) : Set Space3 :=
  {k | ‖(P - nullVec k).2‖ < (P - nullVec k).1}

theorem measurableSet_threeBodySoftDomain (P : Four) : MeasurableSet (threeBodySoftDomain P) := by
  unfold threeBodySoftDomain nullVec
  exact measurableSet_lt (by fun_prop) (by fun_prop)

theorem threeBodySoftDomain_at_rest (m : ℝ) :
    threeBodySoftDomain (m, 0) = Metric.ball 0 (m / 2) := by
  ext k
  change ‖(0 : Space3) - k‖ < m - ‖k‖ ↔ _
  rw [Metric.mem_ball, dist_zero_right, zero_sub, norm_neg]
  constructor <;> intro h <;> linarith

theorem total_boostedRestPair_add_nullVec (P : Four) (k : Space3)
    (hk : k ∈ threeBodySoftDomain P) (n : Angle) :
    total (boostedRestPair (P - nullVec k) n) + nullVec k = P := by
  rw [total_boostedRestPair (P - nullVec k) hk, sub_add_cancel]

/-- Translation from the hard-pair total to the full three-body total and
Tonelli's theorem, with the soft leg integrated inside the total fibre. -/
theorem lintegral_threeBody_total_coordinates {J : Four → Space3 → ℝ≥0∞}
    (hJ : Measurable (Function.uncurry J)) :
    (∫⁻ k : Space3, ∫⁻ v : Space3, ∫⁻ E in Ioi ‖v‖, J (E, v) k) =
      ∫⁻ P : Four, ∫⁻ k in threeBodySoftDomain P, J (P - nullVec k) k := by
  let U : Set Four := {P | ‖P.2‖ < P.1}
  have hU : MeasurableSet U := measurableSet_lt measurable_snd.norm measurable_fst
  let L := fun (P : Four) (k : Space3) => U.indicator (fun Q => J Q k) (P - nullVec k)
  have hL : Measurable (Function.uncurry L) := by
    have hsub : Measurable (fun z : Four × Space3 => z.1 - nullVec z.2) := by
      unfold nullVec
      fun_prop
    exact (hJ.comp (hsub.prodMk measurable_snd)).indicator (hU.preimage hsub)
  calc
    _ = ∫⁻ k : Space3, ∫⁻ P : Four, L P k := by
      refine lintegral_congr fun k => ?_
      have htest : Measurable (fun P : Four => U.indicator (fun Q => J Q k) P) :=
        (hJ.comp (measurable_id.prodMk measurable_const)).indicator hU
      calc
        _ = ∫⁻ P : Four, U.indicator (fun Q => J Q k) P := by
          change _ = ∫⁻ P : Four, U.indicator (fun Q => J Q k) P
            ∂(volume : Measure ℝ).prod (volume : Measure Space3)
          rw [lintegral_prod_symm' _ htest]
          refine lintegral_congr fun v => ?_
          rw [← lintegral_indicator measurableSet_Ioi]
          rfl
        _ = _ := by
          have hshift : Measurable (fun P : Four => P - nullVec k) :=
            measurable_id.sub measurable_const
          have hT : Measurable (fun P : Four => L P k) := htest.comp hshift
          have : (volume : Measure Four).IsAddRightInvariant := by
            change ((volume : Measure ℝ).prod (volume : Measure Space3)).IsAddRightInvariant
            infer_instance
          have h := (measurePreserving_add_right (volume : Measure Four) (nullVec k)).lintegral_comp hT
          simpa only [L, add_sub_cancel_right] using h
    _ = ∫⁻ P : Four, ∫⁻ k : Space3, L P k :=
      (lintegral_lintegral_swap (μ := (volume : Measure Four))
        (ν := (volume : Measure Space3)) (f := L) hL.aemeasurable).symm
    _ = _ := by
      refine lintegral_congr fun P => ?_
      rw [← lintegral_indicator (measurableSet_threeBodySoftDomain P)]
      rfl

end QG.Scalar.Scattering
