import QG.Scalar.Scattering.DatedPackets.FieldJoin
import QG.Scalar.Scattering.Products.OrderedAxis
import QG.Scalar.Scattering.Products.OrderedProductPair
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Inverse dilation and count normalization for the split adjoint. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields Recognition
open private config_total from QG.Boson.Removal.Extension
open private orderedSplit_adjoint_count from QG.Scalar.Scattering.DatedPackets.FieldJoin

/-- Inverse dilation acts on both factors of the exact-count Bose join. -/
theorem datedGap_scale {H : Hilbert} (S : Sectors H) {L : ℝ} (hL : 0 < L)
    (r s : ℕ) (u v : H.E) :
    (S.scaling L).symm ((orderedSplit S r s).adjoint (orderedPure u v)) =
      (orderedSplit S r s).adjoint (orderedPure ((S.scaling L).symm u) ((S.scaling L).symm v)) := by
  let U := S.scaling L
  have hFlip (a b : H.E) : ⟪a, U.symm b⟫_ℂ = ⟪U a, b⟫_ℂ := by
    rw [← U.inner_map_map a (U.symm b), U.apply_symm_apply]
  apply eqByTotal (config_total S)
  intro a
  have hExp : U (S.expVec (configuration a)) = S.expVec (configuration (dilationFrame hL a)) :=
    (S.scalingLaw L hL _ (config_valid a)).trans
      (S.expVec_congr (dilate_valid hL (config_valid a)) (config_valid (dilationFrame hL a))
        (dilationFrame_configuration hL a).symm)
  have hPower (n : ℕ) : U (orderedPower S n a) = orderedPower S n (dilationFrame hL a) := by
    have hCount : orderedCount S n (U (S.expVec (configuration a))) =
        U (orderedCount S n (S.expVec (configuration a))) :=
      QG.Scalar.Integration.fock_number_scaling (S.fock 1) hL (measurableSet_singleton (n : ℝ)) _
    exact hCount.symm.trans (congrArg (orderedCount S n) hExp)
  change ⟪S.expVec (configuration a), U.symm ((orderedSplit S r s).adjoint (orderedPure u v))⟫_ℂ =
    ⟪S.expVec (configuration a), (orderedSplit S r s).adjoint (orderedPure (U.symm u) (U.symm v))⟫_ℂ
  rw [hFlip, hExp]
  simp only [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner, hFlip, hPower]

/-- The split adjoint lands at precisely the sum of the two occupations. -/
theorem datedGap_sharp {H : Hilbert} (S : Sectors H) (r s : ℕ) (u v : H.E) :
    orderedCount S (r+s) ((orderedSplit S r s).adjoint (orderedPure u v)) =
      (orderedSplit S r s).adjoint (orderedPure u v) :=
  orderedSplit_adjoint_count S r s (orderedPure u v)

/-- Joining two injected singles gives the factorial-normalized pair packet. -/
theorem datedGap_double {c : Constants} {x : Realized c} (p : Packets x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    (orderedSplit S 1 1).adjoint (orderedPure (p.single f) (p.single g)) =
      (Real.sqrt 2 : ℂ) • p.inject 2 (invariant c (productLabel ![f,g])) := by
  have hfg (i : Fin 2) : Amplitude ((![f,g] : Fin 2 → Amp) i) := by
    fin_cases i
    · exact hf
    · exact hg
  apply eqByTotal (config_total S)
  intro a
  have hPair := ordered_product_pair p S hF hfg a
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), Fin.prod_univ_two] at hPair
  rw [ContinuousLinearMap.adjoint_inner_right, orderedSplit_exp, orderedPure_inner,
    orderedPower_single_pair p S hF a hf, orderedPower_single_pair p S hF a hg]
  exact hPair.symm

end QG.Scalar.Scattering
