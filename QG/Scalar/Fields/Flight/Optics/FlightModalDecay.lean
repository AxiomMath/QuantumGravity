import QG.Scalar.Fields.Flight.Optics.FlightAngularJets

/-! Compactness gives uniform radial jet decay for each smooth angular field. -/

noncomputable section

open Metric Set
open scoped BigOperators ContDiff

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null QG.Scalar.Measurements.Stations

set_option autoImplicit false

private theorem sphere_bound {d : ℝ} {f : ℝ × Space3 → ℝ} (hf : FaceAngularSmooth d f) :
    ∃ A ≥ (0:ℝ), ∀ r ∈ Icc 0 d, ∀ n : Angle, |f (r,n.val)| ≤ A := by
  have hc : ContinuousOn f (Icc 0 d ×ˢ sphere (0 : Space3) 1) :=
    fun p hp => (hf p.1 hp.1 ⟨p.2,hp.2⟩ 0).continuousAt.continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_Icc.prod (isCompact_sphere (0 : Space3) 1)).exists_bound_of_continuousOn hc
  refine ⟨max A 0, le_max_right _ _, fun r hr n => ?_⟩
  rw [← Real.norm_eq_abs]
  exact (hA (r,n.val) ⟨hr,n.property⟩).trans (le_max_left _ _)

theorem flight_modal_decay {d : ℝ} (hd : 0 < d) (H : Harmonics)
    {f : ℝ × Space3 → ℝ} (hf : FaceAngularSmooth d f) :
    ∃ K ≥ (0:ℝ), ∀ j r, r ∈ Icc 0 d →
      ContDiffAt ℝ 7 (faceAngularCoefficient H f j) r ∧
      ∀ m : ℕ, m ≤ 7 →
        |iteratedDeriv m (faceAngularCoefficient H f j) r| ≤ K / ((j.degree:ℝ)+1)^9 := by
  let R (h : ℝ × Space3 → ℝ) (p : ℝ × Space3) := fderiv ℝ h p (1,0)
  have hRadial (m : ℕ) : FaceAngularSmooth d (R^[m] f) := by
    induction m with
    | zero => exact hf
    | succ m ih =>
      rw [Function.iterate_succ_apply']
      exact ih.radial
  have hAngular (m q : ℕ) : FaceAngularSmooth d (faceAngularLaplacian^[q] (R^[m] f)) := by
    induction q with
    | zero => exact hRadial m
    | succ q ih =>
      rw [Function.iterate_succ_apply']
      exact ih.laplacian
  choose C hC hCbound using fun m : Fin 8 => sphere_bound (hRadial m)
  choose D hD hDbound using fun m : Fin 8 => sphere_bound (hAngular m 5)
  let A := ∑ m : Fin 8, (C m + D m)
  have hA : 0 ≤ A := Finset.sum_nonneg fun m _ => add_nonneg (hC m) (hD m)
  have hBound (r : ℝ) (hr : r ∈ Icc 0 d) (n : Angle) (m : ℕ) (hm : m ≤ 7) :
      |(R^[m] f) (r,n.val)| ≤ A ∧
        |(faceAngularLaplacian^[5] (R^[m] f)) (r,n.val)| ≤ A := by
    let i : Fin 8 := ⟨m, Nat.lt_succ_of_le hm⟩
    have hi : C i + D i ≤ A :=
      Finset.single_le_sum (f := fun k => C k + D k) (fun k _ => add_nonneg (hC k) (hD k))
        (Finset.mem_univ i)
    exact ⟨(hCbound i r hr n).trans ((le_add_of_nonneg_right (hD i)).trans hi),
      (hDbound i r hr n).trans ((le_add_of_nonneg_left (hC i)).trans hi)⟩
  obtain ⟨K,hK,hJets⟩ := flight_angular_jets hd H 5 7
  refine ⟨K*A, mul_nonneg hK hA, fun j r hr => ?_⟩
  obtain ⟨hSmooth,hDerivative⟩ := hJets hf hA hBound j r hr
  refine ⟨hSmooth, fun m hm => (hDerivative m hm).trans ?_⟩
  exact div_le_div_of_nonneg_left (mul_nonneg hK hA) (by positivity)
    (pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg j.degree)) (by decide : 9 ≤ 2*5))

end QG.Scalar.Fields
