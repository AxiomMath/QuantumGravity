import QG.Scalar.Geometry.Radial.Evolution.RadialLinearProfileWords
import QG.Scalar.Geometry.Radial.Evolution.RadialTensorMetricFull
import QG.Scalar.Geometry.Radial.Evolution.RadialPrincipalConjugation

/-! The projected tensor configuration rate determines its exact commuted
row in the unweighted radial principal matrix. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow
open private rawRadialProfileSix from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalNormSix

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

variable {P : ScalarModel.BH.Shape} {δ J C : ℝ} {g : ScalarModel.BH.Geometry P δ}
  {A : Canonical.BH.Continuation g J} {K : Set ℝ}

private theorem tensor_metric_raw_row (t : ℝ) (y : Amp)
    (l : RadialSpatialWordSix) (p q a : Axis) (x : Space3) :
    (∑ k, ∑ j, radialRawPrincipalSix A t k x ((l, tt p q), some a) j *
      partialD (rawRadialProfileSix y j) k x) =
    ∑ b : Option Axis, radialTensorMetricPrincipal A t y (List.ofFn l.2) a b x p q := by
  rw [Fintype.sum_option]
  have h (k : Axis) :
      (∑ j, radialRawPrincipalSix A t k x ((l, tt p q), some a) j *
        partialD (rawRadialProfileSix y j) k x) =
      radialTensorMetricPrincipal A t y (List.ofFn l.2) a (some k) x p q +
        if k = a then radialTensorMetricPrincipal A t y (List.ofFn l.2) a none x p q else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single (l, tt p q)]
    · rw [Fintype.sum_option, Finset.sum_eq_single a]
      · by_cases hk : k = a
        · subst k
          simp [radialRawPrincipalSix, radialTensorMetricPrincipal, radialFreeTensorWord,
            rawRadialProfileSix, tensorEntry, add_comm]
        · simp [radialRawPrincipalSix, radialTensorMetricPrincipal, radialFreeTensorWord,
            rawRadialProfileSix, tensorEntry, hk, Ne.symm hk]
      · intro b _ hb
        simp [radialRawPrincipalSix, Ne.symm hb]
      · simp
    · intro j _ hj
      apply Finset.sum_eq_zero
      intro b _
      simp [radialRawPrincipalSix, Ne.symm hj]
    · simp
  simp_rw [h, Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ a), add_comm]

/-- On compact radial dates, the tensor gradient principal rows have one
physical L² remainder bound per output gradient axis. The hypothesis
identifies only the uncommuted completed-phase derivative with the
physical TT projection of the actual selected generator derivative. -/
theorem radial_linear_tensor_metric_raw_price (hK : IsCompact K) (hC : 0 ≤ C) (a : Axis) :
    ∃ B ≥ (0 : ℝ), ∀ (r : SelectedScalarDirection A K C) (F : Phase),
      (∀ (N : Metric3) (hN : ∀ i j, MemLp (fun x => N x i j) 2 volume),
        (∀ i j x, HasDerivAt (fun s =>
          partialD (fun y => units.kappa⁻¹ * (r.gen s y).metric i j) a x) (N x i j) 0) →
        ∀ p q, radialLinearWord F (tt p q) (some a) [] (by simp) =
          (spatialTT.starProjection (spatialTensorL2 N hN)) (p,q)) →
      ∀ (l : RadialSpatialWordSix) (p q : Axis), ∃ R : RadialLinearL2,
        ‖R‖ ≤ B * r.weight ∧
        ⇑(radialLinearWord F (tt p q) (some a) (List.ofFn l.2)
          (by simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt)) =ᵐ[volume] fun x =>
          R x + ∑ k, ∑ j, radialRawPrincipalSix A r.t k x ((l, tt p q), some a) j *
            partialD (rawRadialProfileSix r.w j) k x := by
  obtain ⟨B, hB, hPrice⟩ := radial_tensor_metric_gradient_full_price (A := A) hK hC a
  refine ⟨B, hB, fun r F hZero l p q => ?_⟩
  obtain ⟨N, hN, U, hRate, hU, hWeak, hRest⟩ := hPrice r
  have hWords := radial_linear_word_eq_of_zero F (tt p q) (some a)
    (fun w hw => U w hw (p,q)) ((hZero N hN hRate p q).trans
      (congrArg (fun y : TensorL2 => y (p,q)) hU).symm) (hWeak p q)
  have hl : (List.ofFn l.2).length ≤ 6 := by
    simpa only [List.length_ofFn] using Nat.le_of_lt_succ l.1.isLt
  obtain ⟨R, hR, hRrow⟩ := hRest (List.ofFn l.2) hl
  refine ⟨R (p,q), hR _, ?_⟩
  rw [hWords]
  exact (hRrow p q).trans (.of_forall fun x => congrArg (R (p,q) x + ·)
    (tensor_metric_raw_row (A := A) r.t r.w l p q a x).symm)

end QG.Scalar.Geometry.Dirichlet
