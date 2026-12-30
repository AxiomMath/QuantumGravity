import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialShellFourier

/-! Resolve the unlocalized leg at fixed total momentum, preserving
the product Lebesgue measure of the two localized legs. -/

noncomputable section
open MeasureTheory MeasureTheory.Measure Filter
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

/-- Coordinates on the conserving plane with the first leg determined
by the total. The second and third legs retain Cartesian coordinates. -/
def trialLocalTripleChart (P : Space3) (z : Space3 × Space3) : Shell 3 :=
  ![P-z.1-z.2,z.1,z.2]

private def trialLocalTripleFibreChange (P : Space3) : Space3 × Space3 ≃ᵐ Shell 2 where
  toFun z := ![P-z.1-z.2,z.1]
  invFun k := (k 1,P-k 1-k 0)
  left_inv z := by
    apply Prod.ext
    · rfl
    · change P-z.1-(P-z.1-z.2) = z.2
      abel
  right_inv k := by
    funext i
    fin_cases i
    · change P-k 1-(P-k 1-k 0) = k 0
      abel
    · rfl
  measurable_toFun := by
    apply measurable_pi_iff.mpr
    intro i
    fin_cases i
    · exact (measurable_const.sub measurable_fst).sub measurable_snd
    · exact measurable_fst
  measurable_invFun :=
    (measurable_pi_apply 1).prodMk ((measurable_const.sub (measurable_pi_apply 1)).sub
      (measurable_pi_apply 0))

private theorem trialLocalTripleFibreChange_preserving (P : Space3) :
    MeasurePreserving (trialLocalTripleFibreChange P)
      ((volume : Measure Space3).prod volume) volume := by
  let μ : Measure Space3 := volume
  have hs : MeasurePreserving (fun z : Space3 × Space3 => (z.1,P-z.1-z.2))
      (μ.prod μ) (μ.prod μ) :=
    (MeasurePreserving.id μ).skew_product
      (g := fun x y : Space3 => P-x-y)
      ((measurable_const.sub measurable_fst).sub measurable_snd)
      (Eventually.of_forall fun x => (μ.measurePreserving_sub_left (P-x)).map_eq)
  let e := MeasurableEquiv.piFinTwo (fun _ => Space3)
  have he : MeasurePreserving e.symm (μ.prod μ) (volume : Measure (Shell 2)) :=
    (volume_preserving_piFinTwo (fun _ => Space3)).symm e
  have hswap : MeasurePreserving (Prod.swap : Space3 × Space3 → Space3 × Space3)
      (μ.prod μ) (μ.prod μ) := measurePreserving_swap
  exact he.comp (hswap.comp hs)

/-- Resolving leg zero is an exact reparametrization of the original
Cartesian row, which resolves the last leg. -/
private theorem trialLocalTripleChart_eq (P : Space3) (z : Space3 × Space3) :
    trialWaveVectorChart 2 (P,trialLocalTripleFibreChange P z) = trialLocalTripleChart P z := by
  funext i
  fin_cases i
  · rfl
  · rfl
  · change P - (∑ i : Fin 2, trialLocalTripleFibreChange P z i) = z.2
    rw [Fin.sum_univ_two]
    change P - (P-z.1-z.2 + z.1) = z.2
    abel

/-- Exact Lebesgue pairing on the two retained momenta, at every
total including zero. -/
theorem trialLocalTripleChart_integral (P : Space3) (F : Shell 3 → ℂ) :
    (∫ z : Space3 × Space3, F (trialLocalTripleChart P z) ∂
      ((volume : Measure Space3).prod volume)) =
    ∫ k : Shell 2, F (trialWaveVectorChart 2 (P,k)) := by
  simp_rw [← trialLocalTripleChart_eq]
  exact (trialLocalTripleFibreChange_preserving P).integral_comp
    (trialLocalTripleFibreChange P).measurableEmbedding
    (fun k => F (trialWaveVectorChart 2 (P,k)))

/-- The corresponding statement for positive energy densities. -/
theorem trialLocalTripleChart_lintegral (P : Space3) (F : Shell 3 → ℝ≥0∞) :
    (∫⁻ z : Space3 × Space3, F (trialLocalTripleChart P z) ∂
      ((volume : Measure Space3).prod volume)) =
    ∫⁻ k : Shell 2, F (trialWaveVectorChart 2 (P,k)) := by
  simp_rw [← trialLocalTripleChart_eq]
  exact (trialLocalTripleFibreChange_preserving P).lintegral_comp_emb
    (trialLocalTripleFibreChange P).measurableEmbedding
    (fun k => F (trialWaveVectorChart 2 (P,k)))

end QG.Scalar.Scattering
