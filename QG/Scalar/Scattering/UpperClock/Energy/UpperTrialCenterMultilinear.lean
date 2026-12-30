import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Integrating a family of multilinear coefficients at fixed tuples.
The required bound is on the integral at each tuple. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Scattering

variable {E α : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace α]
variable {μ : Measure α} {ι : Type*} [Fintype ι]

/-- Build the integrated coefficient using scalar integrals. A common
integrable operator-norm envelope of the coefficient family is unnecessary. -/
def trialCenterIntegrateMultilinear (T : α → ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (hI : ∀ u, Integrable (fun b => T b u) μ)
    (C : ℝ) (hB : ∀ u, |∫ b, T b u ∂μ| ≤ C * ∏ i, ‖u i‖) :
    ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ := by
  classical
  let B : MultilinearMap ℝ (fun _ : ι => E) ℝ :=
    { toFun := fun u => ∫ b, T b u ∂μ
      map_update_add' := fun u i v w => by
        simp only [ContinuousMultilinearMap.map_update_add]
        exact integral_add (hI _) (hI _)
      map_update_smul' := fun u i s v => by
        simp only [ContinuousMultilinearMap.map_update_smul]
        exact integral_const_mul _ _ }
  refine B.mkContinuous C fun u => ?_
  change ‖∫ b, T b u ∂μ‖ ≤ _
  simpa only [Real.norm_eq_abs] using hB u

theorem trialCenterIntegrateMultilinear_apply
    (T : α → ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
    (hI : ∀ u, Integrable (fun b => T b u) μ)
    (C : ℝ) (hB : ∀ u, |∫ b, T b u ∂μ| ≤ C * ∏ i, ‖u i‖) (u : ι → E) :
    trialCenterIntegrateMultilinear T hI C hB u = ∫ b, T b u ∂μ := rfl

variable (T : α → ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ)
variable (hI : ∀ u, Integrable (fun b => T b u) μ)
variable (C : ℝ) (hB : ∀ u, |∫ b, T b u ∂μ| ≤ C * ∏ i, ‖u i‖)

private theorem coefficient_linearDeriv [DecidableEq ι] (u v : ι → E) :
    (trialCenterIntegrateMultilinear T hI C hB).linearDeriv u v =
      ∫ b, (T b).linearDeriv u v ∂μ := by
  simp only [ContinuousMultilinearMap.linearDeriv_apply, trialCenterIntegrateMultilinear_apply]
  rw [integral_finsetSum _ (fun i _ => hI (Function.update u i (v i)))]

private def diagonal (L : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ) (x : E) : ℝ :=
  L (fun _ => x)

private theorem diagonal_deriv [DecidableEq ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ) (x v : E) :
    fderiv ℝ (diagonal L) x v = L.linearDeriv (fun _ => x) (fun _ => v) := by
  let J : E →L[ℝ] (ι → E) := ContinuousLinearMap.pi (fun _ => ContinuousLinearMap.id ℝ E)
  exact congrArg (fun d : E →L[ℝ] ℝ => d v) ((L.hasFDerivAt (J x)).comp x J.hasFDerivAt).fderiv

theorem trialCenterIntegrateMultilinear_fderiv (x v : E) :
    fderiv ℝ (diagonal (trialCenterIntegrateMultilinear T hI C hB)) x v =
      ∫ b, fderiv ℝ (diagonal (T b)) x v ∂μ := by
  classical
  simp only [diagonal_deriv, coefficient_linearDeriv T hI C hB]

private def diagonalExcept [DecidableEq ι] (i : ι) : E →L[ℝ] (ι → E) :=
  ContinuousLinearMap.pi (fun j => if j = i then 0 else ContinuousLinearMap.id ℝ E)

private theorem update_hasFDerivAt [DecidableEq ι] (i : ι) (x w : E) :
    HasFDerivAt (fun z : E => Function.update (fun _ : ι => z) i w) (diagonalExcept i) x := by
  have hf : (fun z : E => Function.update (fun _ : ι => z) i w) =
      fun z => diagonalExcept i z + Function.update (fun _ => 0) i w := by
    funext z j
    by_cases h : j = i <;> simp [diagonalExcept, h]
  rw [hf]
  let L : E →L[ℝ] (ι → E) := diagonalExcept i
  have h : HasFDerivAt (L : E → (ι → E)) L x := L.hasFDerivAt
  exact h.add_const _

include hI in
private theorem diagonal_fderiv_integrable [DecidableEq ι] (x w : E) :
    Integrable (fun b => fderiv ℝ (diagonal (T b)) x w) μ := by
  simp only [diagonal_deriv, ContinuousMultilinearMap.linearDeriv_apply]
  exact integrable_finsetSum _ (fun i _ => hI (Function.update (fun _ => x) i w))

private theorem diagonal_hessian [DecidableEq ι]
    (L : ContinuousMultilinearMap ℝ (fun _ : ι => E) ℝ) (x v w : E) :
    fderiv ℝ (fderiv ℝ (diagonal L)) x v w =
      ∑ i, L.linearDeriv (Function.update (fun _ => x) i w) (diagonalExcept i v) := by
  have hD (z : E) : DifferentiableAt ℝ (fderiv ℝ (diagonal L)) z := by
    apply (show AnalyticAt ℝ (diagonal L) z from L.analyticAt.comp
      ((ContinuousLinearMap.pi (fun _ : ι => ContinuousLinearMap.id ℝ E)).analyticAt z)).fderiv.differentiableAt
  let test := ContinuousLinearMap.apply ℝ ℝ w
  have h := test.hasFDerivAt.comp x (hD x).hasFDerivAt
  have hfun : (fun z => fderiv ℝ (diagonal L) z w) =
      fun z => ∑ i : ι, L (Function.update (fun _ => z) i w) := by
    funext z
    rw [diagonal_deriv, ContinuousMultilinearMap.linearDeriv_apply]
  have hs := HasFDerivAt.fun_sum (u := Finset.univ) (fun i _ =>
    (L.hasFDerivAt (Function.update (fun _ => x) i w)).comp x (update_hasFDerivAt i x w))
  have he := congrArg (fun d : E →L[ℝ] ℝ => d v) h.fderiv
  change fderiv ℝ (fun z => fderiv ℝ (diagonal L) z w) x v =
    fderiv ℝ (fderiv ℝ (diagonal L)) x v w at he
  rw [← he, hfun]
  simp only [Function.comp_def] at hs
  rw [hs.fderiv]
  simp only [sum_apply, ContinuousLinearMap.comp_apply]

theorem trialCenterIntegrateMultilinear_hessian (x v w : E) :
    fderiv ℝ (fderiv ℝ (diagonal (trialCenterIntegrateMultilinear T hI C hB))) x v w =
      ∫ b, fderiv ℝ (fderiv ℝ (diagonal (T b))) x v w ∂μ := by
  classical
  simp only [diagonal_hessian, coefficient_linearDeriv T hI C hB]
  rw [integral_finsetSum]
  intro i _
  simp only [ContinuousMultilinearMap.linearDeriv_apply]
  exact integrable_finsetSum _ (fun j _ =>
    hI (Function.update (Function.update (fun _ => x) i w) j (diagonalExcept i v j)))

theorem trialCenterIntegrateFiniteCoefficients {J : Type*} [Fintype J] (n : J → ℕ)
    (B : ∀ j : J, α → ContinuousMultilinearMap ℝ (fun _ : Fin (n j) => E) ℝ)
    (hBI : ∀ j u, Integrable (fun b => B j b u) μ)
    (cB : J → ℝ) (hBB : ∀ j u, |∫ b, B j b u ∂μ| ≤ cB j * ∏ i, ‖u i‖)
    (x v w : E) :
    let f := fun z : E => ∫ b, ∑ j : J, diagonal (B j b) z ∂μ
    (fderiv ℝ f x v = ∫ b, (fderiv ℝ (fun z : E => ∑ j : J, diagonal (B j b) z) x) v ∂μ) ∧
      (fderiv ℝ (fderiv ℝ f) x v w =
        ∫ b, (fderiv ℝ (fderiv ℝ (fun z : E => ∑ j : J, diagonal (B j b) z)) x v) w ∂μ) := by
  classical
  let P (j : J) := diagonal (trialCenterIntegrateMultilinear (B j) (hBI j) (cB j) (hBB j))
  let Q (b : α) (j : J) := diagonal (B j b)
  have H {m : ℕ} (L : ContinuousMultilinearMap ℝ (fun _ : Fin m => E) ℝ) (z : E) :
      AnalyticAt ℝ (diagonal L) z :=
    L.analyticAt.comp ((ContinuousLinearMap.pi (fun _ : Fin m => ContinuousLinearMap.id ℝ E)).analyticAt z)
  have hf (F : J → E → ℝ) (hF : ∀ j z, AnalyticAt ℝ (F j) z) (z : E) :
      fderiv ℝ (fun s => ∑ j, F j s) z = ∑ j, fderiv ℝ (F j) z :=
    fderiv_fun_sum (fun j _ => (hF j z).differentiableAt)
  have hf₂ (F : J → E → ℝ) (hF : ∀ j z, AnalyticAt ℝ (F j) z) :
      fderiv ℝ (fderiv ℝ (fun s => ∑ j, F j s)) x v w =
        ∑ j, fderiv ℝ (fderiv ℝ (F j)) x v w := by
    have hfun := funext (hf F hF)
    rw [hfun, fderiv_fun_sum (fun j _ => (hF j x).fderiv.differentiableAt)]
    simp only [sum_apply]
  have he : (fun z => ∫ b, ∑ j, Q b j z ∂μ) = fun z => ∑ j, P j z := by
    funext z
    change (∫ b, ∑ j, B j b (fun _ => z) ∂μ) = _
    rw [integral_finsetSum _ (fun j _ => hBI j (fun _ => z))]
    rfl
  change (fderiv ℝ (fun z => ∫ b, ∑ j, Q b j z ∂μ) x v = _) ∧
    fderiv ℝ (fderiv ℝ (fun z => ∫ b, ∑ j, Q b j z ∂μ)) x v w = _
  rw [he]
  constructor
  · rw [hf P (fun j z => H _ z)]
    have hr : (fun b => fderiv ℝ (fun z => ∑ j, diagonal (B j b) z) x v) =
        fun b => ∑ j, fderiv ℝ (Q b j) x v := by
      funext b
      change fderiv ℝ (fun z => ∑ j, Q b j z) x v = _
      rw [hf (Q b) (fun j z => H _ z)]
      simp only [sum_apply]
    rw [hr, sum_apply]
    rw [integral_finsetSum _ (fun j _ => diagonal_fderiv_integrable (B j) (hBI j) x v)]
    exact Finset.sum_congr rfl fun j _ =>
      trialCenterIntegrateMultilinear_fderiv (B j) (hBI j) (cB j) (hBB j) x v
  · rw [hf₂ P (fun j z => H _ z)]
    have hr : (fun b => fderiv ℝ (fderiv ℝ (fun z => ∑ j, diagonal (B j b) z)) x v w) =
        fun b => ∑ j, fderiv ℝ (fderiv ℝ (Q b j)) x v w :=
      funext fun b => hf₂ (Q b) (fun j z => H _ z)
    rw [hr]
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun j _ =>
        trialCenterIntegrateMultilinear_hessian (B j) (hBI j) (cB j) (hBB j) x v w
    · intro j _
      simp only [Q, diagonal_hessian, ContinuousMultilinearMap.linearDeriv_apply]
      exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun k _ =>
        hBI j (Function.update (Function.update (fun _ => x) i w) k (diagonalExcept i v k))))

end QG.Scalar.Scattering
