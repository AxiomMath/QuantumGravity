import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen
import QG.Scalar.Fields.Peierls.WaitBoundarySlice
import QG.Scalar.Fields.Peierls.WaitCanonicalBoundary
import QG.Scalar.Fields.Peierls.WaitEulerLagrange

/-! The original ADM pairing and the transverse areal-face potential. -/

noncomputable section
open Filter MeasureTheory Set Matrix
open scoped ContDiff Topology Interval Matrix.Norms.Frobenius

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null QG.Scalar.Fields QG.Scalar.Geometry.ADM
open QG.Scalar.Geometry.Gauge (matrixD)
open QG.Geometry.Hamiltonian (pairing)
open private massElement_ray from QG.Scalar.Fields.Reconstruction.StressVariation

set_option autoImplicit false
set_option maxHeartbeats 2000000

section OriginalPair

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {b : ℝ} {z : Label} (D : Diamond e b z)

/-- The integrated time current on the original background for the original probe first and
the advanced-minus-retarded field second. -/
theorem faceWard_fullADM_eq_neg_timeCurrent (v : Label) (R A : Source)
    {t : ℝ} (ht : t ∈ D.slab) {K : Set Space3} (hK : IsCompact K)
    (hZ : ∀ y ∉ K, ZeroPerturbationGerm (A - R) (t,y))
    (hg : ContDiffOn ℝ ∞ D.g (Prod.fst ⁻¹' D.slab))
    (hφ : ContDiffOn ℝ ∞ D.field (Prod.fst ⁻¹' D.slab))
    (hu : ContDiffOn ℝ ∞ (faceWardVariation D v).1 (Prod.fst ⁻¹' D.slab))
    (huφ : ContDiffOn ℝ ∞ (faceWardVariation D v).2 (Prod.fst ⁻¹' D.slab))
    (hw : ContDiffOn ℝ ∞ (A - R).1 (Prod.fst ⁻¹' D.slab))
    (hwφ : ContDiffOn ℝ ∞ (A - R).2 (Prod.fst ⁻¹' D.slab))
    (hSym : ∀ p : Four, p.1 ∈ D.slab →
      (D.g p).IsSymm ∧ ((faceWardVariation D v).1 p).IsSymm ∧ ((A - R).1 p).IsSymm)
    (hADM : ∀ p : Four, p.1 ∈ D.slab →
      (spatialBlock (D.g p)).PosDef ∧ 0 < blockLapseSq (D.g p))
    (hDet : ∀ p : Four, p.1 ∈ D.slab → (D.g p).det < 0) :
    fullCanonicalForm
      (fun y => boundaryLegendreDirection c D.g D.field (faceWardVariation D v) (t,y))
      (fun y => boundaryLegendreDirection c D.g D.field (A - R) (t,y)) =
      -(∫ y, einsteinScalarLagrangeCurrent c D.g D.field (faceWardVariation D v) (A - R) 0 (t,y)) := by
  let S : Set Four := Prod.fst ⁻¹' D.slab
  have hS : IsOpen S := D.regular.1.preimage continuous_fst
  have hEntry {g : Metric4} (h : ContDiffOn ℝ ∞ g S) (i j : Index) :
      ContDiffOn ℝ ∞ (fun p => g p i j) S := fun p hp =>
    ((contDiffAt_metric_iff.mp (h.contDiffAt (hS.mem_nhds hp))) i j).contDiffWithinAt
  obtain ⟨hPoint, hShift⟩ := einsteinScalarLagrangeCurrent_time_legendre (c := c)
    hS hg hφ hu huφ hw hwφ hSym hADM
  have hCont := (einsteinScalarLagrangeCurrent_smooth (c := c) hS (hEntry hg)
    hDet hφ (hEntry hu) huφ (hEntry hw) hwφ 0).continuousOn
  have hSlice := hCont.comp (continuous_const.prodMk continuous_id).continuousOn
    (show MapsTo (fun y : Space3 => (t,y)) univ S from fun _ _ => ht)
  have h := integral_einsteinScalarLagrangeCurrent_time_legendre D.regular.1 ht hK hZ
    (fun y => hPoint (t,y) ht) (fun i => (hShift i).of_le (by simp))
    (continuousOn_univ.mp hSlice)
  rw [h, neg_neg]
  rfl

/-- On the common open solution domain the current of these exact two fields is closed by
the pointwise Euler–Lagrange identity. -/
theorem faceWard_current_closed (v : Label) (R A : Source) {S : Set Four} (hS : IsOpen S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => D.g p i j) S)
    (hφ : ContDiffOn ℝ ∞ D.field S) (hDet : ∀ p ∈ S, (D.g p).det < 0)
    (hgSym : ∀ p ∈ S, (D.g p).IsSymm)
    (hu : ∀ i j, ContDiffOn ℝ ∞ (fun p => (faceWardVariation D v).1 p i j) S)
    (huφ : ContDiffOn ℝ ∞ (faceWardVariation D v).2 S)
    (huSym : ∀ p ∈ S, ((faceWardVariation D v).1 p).IsSymm)
    (hw : ∀ i j, ContDiffOn ℝ ∞ (fun p => (A - R).1 p i j) S)
    (hwφ : ContDiffOn ℝ ∞ (A - R).2 S)
    (hwSym : ∀ p ∈ S, ((A - R).1 p).IsSymm)
    (hSol : ∀ p ∈ S, fieldEq c D.g D.field p = 0)
    (hULin : ∀ p ∈ S, HasDerivAt (fun s : ℝ => fieldEq c
      (D.g + s • (faceWardVariation D v).1) (D.field + s • (faceWardVariation D v).2) p) 0 0)
    (hWLin : ∀ p ∈ S, HasDerivAt (fun s : ℝ => fieldEq c
      (D.g + s • (A - R).1) (D.field + s • (A - R).2) p) 0 0) :
    (∀ a, ContDiffOn ℝ ∞ (einsteinScalarLagrangeCurrent c D.g D.field (faceWardVariation D v) (A - R) a) S) ∧
    ∀ p ∈ S, (∑ a, d4 (einsteinScalarLagrangeCurrent c D.g D.field (faceWardVariation D v) (A - R) a) a p) = 0 := by
  refine ⟨einsteinScalarLagrangeCurrent_smooth hS hg hDet hφ hu huφ hw hwφ, ?_⟩
  intro p hp
  have hz (U W : Source) (hLin : HasDerivAt (fun s : ℝ => fieldEq c
      (D.g + s • U.1) (D.field + s • U.2) p) 0 0) :
      reciprocityPairDensity D.g (covariantEulerVariation c D.g D.field U) W p = 0 := by
    have hM : (covariantEulerVariation c D.g D.field U).1 p = 0 := congrArg Prod.fst hLin.deriv
    have hΦ : (covariantEulerVariation c D.g D.field U).2 p = 0 := congrArg Prod.snd hLin.deriv
    simp [reciprocityPairDensity, contract, hM, hΦ]
  have h := einsteinScalar_euler_lagrange_at_solution hS hg hgSym hDet hφ hu huφ huSym hw hwφ hwSym hp (hSol p hp)
  rw [hz _ _ (hULin p hp), hz _ _ (hWLin p hp), sub_self] at h
  exact h.symm

/-- The transverse null vector of the actual upper spherical chart. Its
radial component keeps the original areal coefficient `V/r`. -/
theorem faceWard_futureTransverseFrame {a : QuotientPoint} (ha : a ∈ D.patch)
    {n : Space3} (hn : ‖n‖ = 1) :
    let p := radialMap D.q a n
    let X := polarFrame D.q a n
    let l := X (0,1) 0
    let N := X ((D.k a)⁻¹, -(D.V a/a.2) / (2 * D.k a)) 0
    metricPair (D.g p) N l = -1 ∧
      metricPair (D.g p) N N = 0 ∧
      metricPair (D.g p) l l = 0 ∧
      ∀ w, metricPair (D.g p) N (X 0 w) = 0 := by
  obtain ⟨hk, _, _, _, hGeom⟩ := D.chart.2.2.2 a ha
  obtain ⟨_, hMetric⟩ := hGeom n hn
  dsimp only
  unfold QG.Canonical.Null.Diamond.g
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hMetric]
    simp [hk.ne']
  · rw [hMetric]
    simp only [inner_zero_right, mul_zero, sub_zero, add_zero]
    field_simp [hk.ne']
    ring
  · rw [hMetric]
    simp
  · intro w
    rw [hMetric]
    simp

/-- The normalized frame on the physical outgoing lower ray. `s` is the
positive original ADM date derivative with respect to areal radius. -/
theorem faceWard_pastTransverseFrame {p : Four} {n : Space3} {α ψ β s : ℝ}
    (hα : 0 < α) (hψ : 0 < ψ) (hs : 0 < s)
    (hRadial : ∀ t r t' r', metricPair (D.g p) (t,r • n) (t',r' • n) =
      -α^2*t*t' + ψ^4*(r + β*t)*(r' + β*t')) :
    let a := α/ψ^2
    let l : Four := (s, (s*(a - β)) • n)
    let N : Four := ((2*α^2*s)⁻¹, ((2*α^2*s)⁻¹*(-a - β)) • n)
    metricPair (D.g p) N l = -1 ∧ metricPair (D.g p) N N = 0 ∧ metricPair (D.g p) l l = 0 := by
  dsimp only
  constructor
  · rw [hRadial]
    field_simp [hα.ne', hψ.ne', hs.ne']
    ring
  · constructor <;> rw [hRadial] <;> field_simp [hα.ne', hψ.ne', hs.ne'] <;> ring

/-- The compact Ward wave can be placed first during the gauge comparison
by skewing the current of the original two fields. -/
theorem faceWard_current_swap (v : Label) (R A : Source) (i : Index) (p : Four) :
    einsteinScalarLagrangeCurrent c D.g D.field (faceWardVariation D v) (A - R) i p =
      -einsteinScalarLagrangeCurrent c D.g D.field (A - R) (faceWardVariation D v) i p := by
  unfold einsteinScalarLagrangeCurrent
  ring

end OriginalPair

abbrev FaceScreen := Matrix (Fin 2) (Fin 2) ℝ

/-- Matrix of a screen tensor extended by zero to transverse and areal slots. -/
def faceScreenBlock (q : FaceScreen) : Tensor :=
  !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, q 0 0, q 0 1; 0, 0, q 1 0, q 1 1]

/-- Inverse of the normalized metric with `g(n,r)=-1` and inverse screen `q`. -/
def faceTransverseInverse (q : FaceScreen) : Tensor :=
  !![0, -1, 0, 0; -1, 0, 0, 0; 0, 0, q 0 0, q 0 1; 0, 0, q 1 0, q 1 1]

/-- The unit transverse pairing leaves exactly the area density of the
angular coordinate chart in the pulled-back spacetime volume. -/
theorem faceWard_transverseArealDensity (q : FaceScreen) (r : ℝ) :
    massElement (faceTransverseInverse (r^2 • q)) = r^2 * Real.sqrt q.det := by
  have hdet (Q : FaceScreen) : (faceTransverseInverse Q).det = -Q.det := by
    rw [Matrix.det_succ_row_zero]
    norm_num [Fin.sum_univ_four, faceTransverseInverse, Matrix.det_fin_three, Matrix.det_fin_two,
      Matrix.submatrix, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]
    change -(Q 0 0 * Q 1 1) + Q 0 1 * Q 1 0 = Q 0 1 * Q 1 0 - Q 0 0 * Q 1 1
    ring
  rw [massElement, hdet, neg_neg, Matrix.det_smul]
  norm_num only [Fintype.card_fin]
  rw [Real.sqrt_mul (sq_nonneg (r^2)), Real.sqrt_sq (sq_nonneg r)]

/-- The field potential in normalized transverse coordinates. The last nonangular variation
is the normal derivative of `g_rr`; the scalar contribution uses the same areal derivative
as the screen contribution. -/
theorem faceWard_transversePotential_full {c : Constants} {g : Metric4} {φ : Function4}
    {u : Source} {p : Four} (q W dQ dH : FaceScreen)
    (hInv : (g p)⁻¹ = faceTransverseInverse q)
    (hRaise : raise (g p) (u.1 p) = faceScreenBlock W)
    (hG : matrixD g 1 p = faceScreenBlock dQ)
    (hU : matrixD u.1 1 p = faceScreenBlock dH)
    (hGTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD g a p i j = 0)
    (hUTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD u.1 a p i j = 0)
    (hQ : q.IsSymm) (hW : W.IsSymm) :
    einsteinScalarBoundaryFlux c g φ u 0 p = massElement (g p) *
      (u.2 p * d4 φ 1 p + c.gamma⁻¹ *
        (matrixD u.1 0 p 1 1 + (∑ i, ∑ j, q i j * dH i j) -
          (∑ i, ∑ j, W i j * dQ i j) / 2)) := by
  unfold einsteinScalarBoundaryFlux connectionVariation connectionNumerator
  apply congrArg (fun a : ℝ => massElement (g p) * a)
  simp (disch := decide) [hInv, hRaise, hG, hU, hGTang, hUTang, Fin.sum_univ_four,
    Fin.sum_univ_two, faceTransverseInverse, faceScreenBlock, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, -QG.Scalar.Geometry.Gauge.matrixD_apply]
  rw [hQ.apply 0 1, hW.apply 0 1]
  ring

private def faceAngularIndex (i : Fin 2) : Index := i.succ.succ

private theorem faceScreenBlock_apply_angular (U : FaceScreen) (i j : Fin 2) :
    faceScreenBlock U (faceAngularIndex i) (faceAngularIndex j) = U i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem faceTransverseInverse_apply_angular (Q : FaceScreen) (i j : Fin 2) :
    faceTransverseInverse Q (faceAngularIndex i) (faceAngularIndex j) = Q i j := by
  fin_cases i <;> fin_cases j <;> rfl

private theorem faceTransverse_inverse (Q : FaceScreen) (hQ : IsUnit Q.det) :
    (faceTransverseInverse Q)⁻¹ = faceTransverseInverse Q⁻¹ := by
  apply Matrix.inv_eq_right_inv
  have h (i j : Fin 2) := congrArg (fun M : FaceScreen => M i j) (Matrix.mul_nonsing_inv Q hQ)
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp (disch := decide) [Matrix.mul_apply, Fin.sum_univ_four, faceTransverseInverse,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail, h]

private theorem faceTransverse_raise (q U : FaceScreen) :
    faceTransverseInverse q * faceScreenBlock U * faceTransverseInverse q =
      faceScreenBlock (q * U * q) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two, faceTransverseInverse,
      faceScreenBlock, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem faceTransverse_affine (Q U : FaceScreen) (s : ℝ) :
    faceTransverseInverse Q + s • faceScreenBlock U = faceTransverseInverse (Q + s • U) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [faceTransverseInverse, faceScreenBlock,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem faceScreenBlock_affine (Q U : FaceScreen) (s : ℝ) :
    faceScreenBlock Q + s • faceScreenBlock U = faceScreenBlock (Q + s • U) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [faceScreenBlock, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem faceScreenBlock_symm {U : FaceScreen} (hU : U.IsSymm) :
    (faceScreenBlock U).IsSymm := by
  apply Matrix.IsSymm.ext
  intro i j
  fin_cases i <;> fin_cases j <;> first | rfl | exact hU.apply _ _

private theorem faceScreenContract (q U : FaceScreen) :
    contract (faceScreenBlock U) (faceTransverseInverse q) = ∑ i, ∑ j, U i j * q i j := by
  simp [contract, Fin.sum_univ_four, Fin.sum_univ_two, faceScreenBlock, faceTransverseInverse,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

private theorem faceMatrixD_affine {g u : Metric4} {p : Four}
    (hg : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) p)
    (hu : ∀ i j, DifferentiableAt ℝ (fun p => u p i j) p) (a : Index) (s : ℝ) :
    matrixD (affineMetric g u s) a p = matrixD g a p + s • matrixD u a p := by
  ext i j
  exact d4_affine (hg i j) (hu i j) s a

private def faceContract (q U : FaceScreen) : ℝ := ∑ i, ∑ j, q i j * U i j

private theorem faceContract_hasDerivAt {F G : ℝ → FaceScreen} {dF dG : FaceScreen}
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (dF i j) 0)
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (dG i j) 0) :
    HasDerivAt (fun s => faceContract (F s) (G s))
      (faceContract dF (G 0) + faceContract (F 0) dG) 0 := by
  simp only [faceContract, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => (hF i j).mul (hG i j)

private theorem faceMatrixMul_hasDerivAt {F G : ℝ → FaceScreen} {dF dG : FaceScreen}
    (hF : ∀ i j, HasDerivAt (fun s => F s i j) (dF i j) 0)
    (hG : ∀ i j, HasDerivAt (fun s => G s i j) (dG i j) 0) (i j : Fin 2) :
    HasDerivAt (fun s => (F s * G s) i j) ((dF * G 0 + F 0 * dG) i j) 0 := by
  simp only [Matrix.mul_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact HasDerivAt.fun_sum fun k _ => (hF i k).mul (hG k j)

private theorem faceContract_affineRay {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four} (Q U V P Ur Vr : FaceScreen)
    (hQ : Q.IsSymm) (hU : U.IsSymm) (hV : V.IsSymm) (hQunit : IsUnit Q.det)
    (hg : g p = faceTransverseInverse Q) (hDet : (g p).det < 0)
    (hu : u.1 p = faceScreenBlock U) (hv : v.1 p = faceScreenBlock V)
    (hgD : matrixD g 1 p = faceScreenBlock P)
    (huD : matrixD u.1 1 p = faceScreenBlock Ur)
    (hvD : matrixD v.1 1 p = faceScreenBlock Vr)
    (hgTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD g a p i j = 0)
    (huTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD u.1 a p i j = 0)
    (hvTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD v.1 a p i j = 0)
    (hgDiff : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) p)
    (huDiff : ∀ i j, DifferentiableAt ℝ (fun p => u.1 p i j) p)
    (hφ : DifferentiableAt ℝ φ p) (huφ : DifferentiableAt ℝ u.2 p)
    (hTr : faceContract U Q⁻¹ = 0) :
    let q := Q⁻¹
    let uUp := q * U * q
    let vUp := q * V * q
    HasDerivAt (fun s : ℝ => einsteinScalarBoundaryFlux c (affineMetric g u.1 s)
      (affineScalar φ u.2 s) v 0 p)
      (massElement (g p) * (v.2 p * d4 u.2 1 p + c.gamma⁻¹ *
        (-faceContract uUp Vr -
          (faceContract (-(uUp * V * q) - q * V * uUp) P + faceContract vUp Ur) / 2))) 0 := by
  dsimp only
  let B (s : ℝ) := affineMetric g u.1 s
  let q (s : ℝ) := (Q + s • U)⁻¹
  let κ := matrixD v.1 0 p 1 1
  have hB (s : ℝ) : B s p = faceTransverseInverse (Q + s • U) := by
    change g p + s • u.1 p = _
    rw [hg, hu, faceTransverse_affine]
  have hQnear : ∀ᶠ s : ℝ in 𝓝 0, IsUnit (Q + s • U).det := by
    have hEntry (i j : Fin 2) : Continuous (fun s : ℝ => (Q + s • U) i j) := by
      change Continuous (fun s : ℝ => Q i j + s * U i j)
      exact continuous_const.add (continuous_id.mul continuous_const)
    have hcont : ContinuousAt (fun s : ℝ => (Q + s • U).det) 0 := by
      simp only [Matrix.det_fin_two]
      exact (((hEntry 0 0).mul (hEntry 1 1)).sub
        ((hEntry 0 1).mul (hEntry 1 0))).continuousAt
    exact (hcont.eventually_ne (by simpa using (isUnit_iff_ne_zero.mp hQunit))).mono
      fun _ hs => isUnit_iff_ne_zero.mpr hs
  have hInv (s : ℝ) (hs : IsUnit (Q + s • U).det) :
      (B s p)⁻¹ = faceTransverseInverse (q s) := by
    rw [hB, faceTransverse_inverse _ hs]
  have hq0 : q 0 = Q⁻¹ := by simp [q]
  have hRaise (s : ℝ) (hs : IsUnit (Q + s • U).det) :
      raise (B s p) (v.1 p) = faceScreenBlock (q s * V * q s) := by
    rw [raise, hInv s hs, hv, faceTransverse_raise]
  have hq (i j : Fin 2) :
      HasDerivAt (fun s => q s i j) (-(Q⁻¹ * U * Q⁻¹) i j) 0 := by
    have h := hasDerivAt_inverseMetric_entry (g p) (u.1 p)
      (isUnit_iff_ne_zero.mpr hDet.ne) (faceAngularIndex i) (faceAngularIndex j)
    have hUp : raise (g p) (u.1 p) = faceScreenBlock (Q⁻¹ * U * Q⁻¹) := by
      rw [raise, hg, hu, faceTransverse_inverse _ hQunit, faceTransverse_raise]
    rw [hUp, Matrix.neg_apply, faceScreenBlock_apply_angular] at h
    refine h.congr_of_eventuallyEq (hQnear.mono fun s hs => ?_)
    change _ = (B s p)⁻¹ (faceAngularIndex i) (faceAngularIndex j)
    rw [hInv s hs, faceTransverseInverse_apply_angular]
  have hq' (i j : Fin 2) :
      HasDerivAt (fun s => q s i j) ((-(Q⁻¹ * U * Q⁻¹)) i j) 0 := hq i j
  have hV' (i j : Fin 2) :
      HasDerivAt (fun _ : ℝ => V i j) ((0 : FaceScreen) i j) 0 :=
    hasDerivAt_const (0 : ℝ) (V i j)
  have hqV (i j : Fin 2) := faceMatrixMul_hasDerivAt hq' hV' i j
  have hRaised (i j : Fin 2) :
      HasDerivAt (fun s => (q s * V * q s) i j)
        ((-(Q⁻¹ * U * Q⁻¹ * V * Q⁻¹) - Q⁻¹ * V * (Q⁻¹ * U * Q⁻¹)) i j) 0 := by
    simpa only [hq0, Matrix.zero_mul, Matrix.mul_zero, add_zero, Matrix.neg_mul, Matrix.mul_neg,
      sub_eq_add_neg] using faceMatrixMul_hasDerivAt hqV hq' i j
  have hP (i j : Fin 2) : HasDerivAt (fun s : ℝ => (P + s • Ur) i j) (Ur i j) 0 :=
    hasDerivAt_affine_value (P i j) (Ur i j)
  have hScalar : HasDerivAt (fun s => d4 (affineScalar φ u.2 s) 1 p) (d4 u.2 1 p) 0 := by
    simp only [d4_affine hφ huφ]
    exact hasDerivAt_affine_value ..
  have hMass := massElement_ray (g p) (u.1 p) (hu.symm ▸ faceScreenBlock_symm hU) hDet
  rw [hg, hu, faceTransverse_inverse _ hQunit, faceScreenContract] at hMass
  change faceContract U Q⁻¹ = 0 at hTr
  rw [show (∑ i, ∑ j, U i j * Q⁻¹ i j) = faceContract U Q⁻¹ from rfl, hTr, zero_div, mul_zero] at hMass
  rw [← hg, ← hu] at hMass
  have hOne := faceContract_hasDerivAt hq (fun i j => hasDerivAt_const (0:ℝ) (Vr i j))
  have hTwo := faceContract_hasDerivAt hRaised hP
  have hOut := hMass.mul ((hScalar.const_mul (v.2 p)).add
    ((((hOne.const_add κ).sub (hTwo.div_const 2))).const_mul c.gamma⁻¹))
  have hDOut : HasDerivAt (fun s : ℝ => massElement (g p + s • u.1 p) *
      (v.2 p * d4 (affineScalar φ u.2 s) 1 p + c.gamma⁻¹ *
        (κ + faceContract (q s) Vr - faceContract (q s * V * q s) (P + s • Ur) / 2)))
      (massElement (g p) * (v.2 p * d4 u.2 1 p + c.gamma⁻¹ *
        (-faceContract (Q⁻¹ * U * Q⁻¹) Vr -
          (faceContract (-(Q⁻¹ * U * Q⁻¹ * V * Q⁻¹) - Q⁻¹ * V * (Q⁻¹ * U * Q⁻¹)) P +
            faceContract (Q⁻¹ * V * Q⁻¹) Ur) / 2))) 0 := by
    convert hOut using 1
    simp only [hq0, zero_smul, add_zero, mul_zero, zero_mul, faceContract,
      neg_mul, Finset.sum_neg_distrib, Finset.sum_const_zero, zero_add]
  refine hDOut.congr_of_eventuallyEq (hQnear.mono fun s hs => ?_)
  have hBD : matrixD (B s) 1 p = faceScreenBlock (P + s • Ur) := by
    change matrixD (affineMetric g u.1 s) 1 p = _
    rw [faceMatrixD_affine hgDiff huDiff, hgD, huD, faceScreenBlock_affine]
  have hBTang (a i j : Index) (ha : a ≠ 0) (hij : i = 1 ∨ j = 1) :
      matrixD (B s) a p i j = 0 := by
    change matrixD (affineMetric g u.1 s) a p i j = 0
    rw [faceMatrixD_affine hgDiff huDiff, Matrix.add_apply, Matrix.smul_apply,
      hgTang a i j ha hij, huTang a i j ha hij]
    simp
  have hqSym : (q s).IsSymm := (hQ.add (hU.smul s)).inv
  have hUpSym : (q s * V * q s).IsSymm := by
    simp [Matrix.IsSymm, Matrix.transpose_mul, hqSym.eq, hV.eq, Matrix.mul_assoc]
  exact faceWard_transversePotential_full (c := c) (φ := affineScalar φ u.2 s)
    (q s) (q s * V * q s) (P + s • Ur) Vr
    (hInv s hs) (hRaise s hs) hBD hvD hBTang hvTang hqSym hUpSym

/-- The literal antisymmetrized field current on a normalized transverse cut. The
trace-free conditions are the linearized fixed-area conditions at the cut. Both null gauges
retain the generator derivative in increasing areal radius. -/
theorem faceWard_transverseCurrent {c : Constants} {g : Metric4} {φ : Function4}
    {u v : Source} {p : Four} (Q U V P Ur Vr : FaceScreen)
    (hQ : Q.IsSymm) (hU : U.IsSymm) (hV : V.IsSymm) (hQunit : IsUnit Q.det)
    (hg : g p = faceTransverseInverse Q) (hDet : (g p).det < 0)
    (hu : u.1 p = faceScreenBlock U) (hv : v.1 p = faceScreenBlock V)
    (hgD : matrixD g 1 p = faceScreenBlock P)
    (huD : matrixD u.1 1 p = faceScreenBlock Ur)
    (hvD : matrixD v.1 1 p = faceScreenBlock Vr)
    (hgTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD g a p i j = 0)
    (huTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD u.1 a p i j = 0)
    (hvTang : ∀ a i j : Index, a ≠ 0 → i = 1 ∨ j = 1 → matrixD v.1 a p i j = 0)
    (hgDiff : ∀ i j, DifferentiableAt ℝ (fun p => g p i j) p)
    (huDiff : ∀ i j, DifferentiableAt ℝ (fun p => u.1 p i j) p)
    (hvDiff : ∀ i j, DifferentiableAt ℝ (fun p => v.1 p i j) p)
    (hφ : DifferentiableAt ℝ φ p) (huφ : DifferentiableAt ℝ u.2 p)
    (hvφ : DifferentiableAt ℝ v.2 p)
    (hTrU : (∑ i, ∑ j, U i j * Q⁻¹ i j) = 0)
    (hTrV : (∑ i, ∑ j, V i j * Q⁻¹ i j) = 0) :
    einsteinScalarLagrangeCurrent c g φ u v 0 p =
      -(massElement (g p) * (u.2 p * d4 v.2 1 p - d4 u.2 1 p * v.2 p +
        (∑ i, ∑ j, ((Q⁻¹ * U * Q⁻¹) i j * Vr i j -
          (Q⁻¹ * V * Q⁻¹) i j * Ur i j)) / (2*c.gamma))) := by
  have huv := faceContract_affineRay (c := c) (φ := φ) Q U V P Ur Vr
    hQ hU hV hQunit hg hDet hu hv hgD huD hvD hgTang huTang hvTang hgDiff huDiff hφ huφ hTrU
  have hvu := faceContract_affineRay (c := c) (φ := φ) Q V U P Vr Ur
    hQ hV hU hQunit hg hDet hv hu hgD hvD huD hgTang hvTang huTang hgDiff hvDiff hφ hvφ hTrV
  have hSymm (q X Y : FaceScreen) :
      -(q * X * q * Y * q) - q * Y * (q * X * q) =
       -(q * Y * q * X * q) - q * X * (q * Y * q) := by
    simp only [Matrix.mul_assoc, sub_eq_add_neg]
    exact add_comm _ _
  unfold einsteinScalarLagrangeCurrent
  rw [huv.deriv, hvu.deriv]
  simp only [hSymm Q⁻¹ U V, Finset.sum_sub_distrib, faceContract]
  ring

/-- The generator's areal factor in a scalar channel cancels its own
product-rule term in the skew current. -/
theorem faceWard_arealScalarSkew (r u ur v vr : ℝ) :
    (r*u) * (v + r*vr) - (u + r*ur) * (r*v) = r^2 * (u*vr - ur*v) := by ring

/-- The angular normalization in Volume IV converts the measured
`2x Y_AB` shape coefficient to the original raw `polarA * r * x` slot. -/
theorem faceWard_arealPolarSkew {c : Constants} {a r u ur v vr : ℝ}
    (hA : 0 ≤ a*(a-2)/c.gamma) :
    (polarA c a*r*u) * (polarA c a*(v+r*vr)) -
      (polarA c a*(u+r*ur)) * (polarA c a*r*v) = r^2 * (a*(a-2)/c.gamma) * (u*vr - ur*v) := by
  have h := Real.sq_sqrt hA
  unfold polarA
  linear_combination r^2 * (u*vr-ur*v) * h

/-- On the original solid-angle screen a single physical polar harmonic
reads back the literal action-unit slots of `rawEven`. -/
theorem faceWard_originalRawEven_mode {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {b : ℝ} {z : Label} (D : Diamond e b z)
    (H : Harmonics) (j : ModeIndex) (h : Source) {r : ℝ} (hr : 0 < r)
    {u ψ : ℝ} (ha : angular j * (angular j - 2) ≠ 0)
    (hTensor : ∀ n : Angle, tangentBlock D h.1 (0,r) n.val =
      (2*r^2*u) • sphereHess (H.atMode j) n.val)
    (hScalar : ∀ n : Angle, h.2 (radialMap D.q (0,r) n.val) = ψ * H.atMode j n.val)
    (hNorm : (∫ n : Angle, dot3 (sphereHess (H.atMode j) n.val)
      (sphereHess (H.atMode j) n.val) ∂solid) = angular j * (angular j - 2) / 2) :
    rawEven D H h j r = ![polarA c (angular j)*r*u, r*ψ] := by
  have hS : (∫ n : Angle, H.atMode j n.val * H.atMode j n.val ∂solid) = 1 := by
    simpa [Harmonics.atMode] using H.orthogonal j.degree j.degree j.component j.component
  have hScalarRead : readScalar H j (fun n => h.2 (radialMap D.q (0,r) n)) = ψ := by
    unfold readScalar
    calc
      _ = ∫ n : Angle, ψ * (H.atMode j n.val * H.atMode j n.val) ∂solid := by
        apply integral_congr_ae
        exact .of_forall fun n => by dsimp only; rw [hScalar n]; ring
      _ = _ := by rw [integral_const_mul, hS, mul_one]
  have hTensorRead : (∫ n : Angle, dot3 (tangentBlock D h.1 (0,r) n.val)
      (sphereHess (H.atMode j) n.val) ∂solid) = (2*r^2*u) * (angular j * (angular j - 2) / 2) := by
    rw [← hNorm, ← integral_const_mul]
    apply integral_congr_ae
    exact .of_forall fun n => by
      dsimp only
      rw [hTensor n]
      simp only [dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]
  have hRead : (2*r^2*u) * (angular j * (angular j - 2) / 2) /
      (r^2 * angular j * (angular j - 2)) = u := by
    have ha₁ : angular j ≠ 0 := left_ne_zero_of_mul ha
    have ha₂ : angular j - 2 ≠ 0 := right_ne_zero_of_mul ha
    field_simp [hr.ne', ha₁, ha₂]
  unfold QG.Canonical.Null.rawEven
  dsimp only
  rw [hScalarRead, hTensorRead, hRead]

/-- A normal first jet with zero vector value and zero tangential jet
preserves the measured scalar and the tangential metric restriction. -/
theorem faceWard_fixingCut_preservesMeasured {g : Metric4} {φ : Function4} (h : Source)
    {ξ : Four → Four} {p : Four} (hξ : ξ p = 0)
    (hTang : ∀ i k : Index, i ≠ 0 → d4 (fun z => at4 (ξ z) k) i p = 0) :
    (QG.ScalarModel.Null.movePoints g φ h ξ).2 p = h.2 p ∧
    ∀ i j : Index, i ≠ 0 → j ≠ 0 → (QG.ScalarModel.Null.movePoints g φ h ξ).1 p i j = h.1 p i j := by
  have hAt (k : Index) : at4 (0 : Four) k = 0 := by fin_cases k <;> rfl
  refine ⟨by simp [QG.ScalarModel.Null.movePoints, hξ], ?_⟩
  intro i j hi hj
  simp [QG.ScalarModel.Null.movePoints, QG.ScalarModel.Null.lie, hξ, hAt, hTang i _ hi, hTang j _ hj]

/-- Solve the transverse metric rows by a displacement linear in the
normal coordinate. Its tangential jet on the cut is zero. -/
theorem faceWard_transverseGaugeJet (g : Metric4) (φ : Function4) (h : Source) (p : Four)
    (hDet : IsUnit (g p).det) (hSym : (g p).IsSymm) :
    ∃ ξ : Four → Four, ξ p = 0 ∧
      (∀ i k : Index, i ≠ 0 → d4 (fun z => at4 (ξ z) k) i p = 0) ∧
      (∀ j, (QG.ScalarModel.Null.movePoints g φ h ξ).1 p 0 j = 0) := by
  let b (j : Index) := if j = 0 then -(h.1 p 0 0) / 2 else -(h.1 p 0 j)
  let V := (g p)⁻¹ *ᵥ b
  let Z : Four := (V 0, WithLp.toLp 2 fun i => V i.succ)
  let ξ (w : Four) := (w.1 - p.1) • Z
  have h0 : ξ p = 0 := by simp [ξ]
  have hAt (k : Index) : at4 Z k = V k := by fin_cases k <;> rfl
  have hEval (k : Index) : (fun z => at4 (ξ z) k) = fun z => (z.1-p.1) * V k := by
    funext z
    rw [← hAt]
    fin_cases k <;> rfl
  have hD (i k : Index) : d4 (fun z => at4 (ξ z) k) i p = if i = 0 then V k else 0 := by
    rw [hEval, d4]
    have hF := ((hasFDerivAt_fst (𝕜 := ℝ) (p := p)).sub
      (hasFDerivAt_const (c := p.1) p)).mul_const (V k)
    have hF' : HasFDerivAt (fun z : Four => (z.1 - p.1) * V k)
        (V k • (ContinuousLinearMap.fst ℝ ℝ Space3 - 0)) p := hF
    rw [hF'.fderiv]
    have hUnit (i : Index) : (unit4 i).1 = if i = 0 then 1 else 0 := by
      fin_cases i <;> rfl
    simp [hUnit]
  have hZ (i : Index) : (∑ k, g p i k * V k) = b i := by
    change (g p *ᵥ ((g p)⁻¹ *ᵥ b)) i = b i
    rw [mulVec_mulVec, mul_nonsing_inv _ hDet, one_mulVec]
  have hAt0 (i : Index) : at4 (0 : Four) i = 0 := by fin_cases i <;> rfl
  refine ⟨ξ, h0, fun i k hi => by rw [hD, ite_eq_right hi], ?_⟩
  intro j
  have hLeft : (∑ k, g p k j * V k) = b j := by
    simpa only [← hSym.apply j] using hZ j
  by_cases hj : j = 0
  · subst j
    simp only [QG.ScalarModel.Null.movePoints, QG.ScalarModel.Null.lie, Pi.add_apply, Matrix.add_apply,
      Matrix.of_apply, h0, hAt0, zero_mul, zero_add, hD, ite_true, Finset.sum_add_distrib,
      hLeft, hZ, b]
    ring
  · simp only [QG.ScalarModel.Null.movePoints, QG.ScalarModel.Null.lie, Pi.add_apply, Matrix.add_apply,
      Matrix.of_apply, h0, hAt0, zero_mul, zero_add, hD, ite_true, hj, ite_false, mul_zero,
      add_zero, hLeft, b, add_neg_cancel]


section Corner

/-- Gauge-charge bound on an areal sphere, after taking fixed-frame suprema
over its angular variables and absorbing the solid angle into the constant. -/
def faceWard_cornerBound (r X DX h Dh ψ : ℝ) : ℝ := r^2 * (X * (Dh + ψ + h) + DX * h)

/-- The rim-anchored jet against the original smooth probe and the
vertex-regular jet against the transformed field both cost `O(r)`. -/
theorem faceWard_corner_powerBounds {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) :
    faceWard_cornerBound r C (C/r) C C C ≤ 4*C^2*r ∧
    faceWard_cornerBound r (C*r) C (C/r) (C/r^2) (C/r) ≤ 4*C^2*r := by
  unfold faceWard_cornerBound
  constructor
  · calc
      r^2 * (C * (C + C + C) + C / r * C) = 3*C^2*r^2 + C^2*r := by
        field_simp [hr.ne']
        ring
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sq_nonneg C) (mul_nonneg hr.le (sub_nonneg.mpr hr1))]
  · calc
      r^2 * (C * r * (C / r^2 + C / r + C / r) + C * (C / r)) =
          2*C^2*r + 2*C^2*r^2 := by
        field_simp [hr.ne']
        ring
      _ ≤ _ := by
        nlinarith only [mul_nonneg (sq_nonneg C) (mul_nonneg hr.le (sub_nonneg.mpr hr1))]

/-- A uniform regular-frame cut estimate at shrinking radius forces the
charge to vanish, for either of the two powers paid above. -/
theorem faceWard_corner_tendsto {F : ℝ → ℝ} {C : ℝ}
    (hF : ∀ᶠ r in 𝓝[>] (0 : ℝ), |F r| ≤ 4*C^2*r) :
    Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  apply squeeze_zero_norm' (by simpa only [Real.norm_eq_abs] using hF)
  have h : Tendsto (fun r : ℝ => r) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    continuousAt_id.continuousWithinAt
  simpa only [mul_zero] using h.const_mul (4*C^2)

end Corner

section GraphStokes

/-- The divergence theorem for a graph over an ADM slice, in the original
coordinate volume. Both time orientations use the same graph density.
`hLeibniz` is the partial derivative of the integrated spatial density. -/
theorem faceWard_graphFlux_eq_time (j : Index → Function4) (f : Function3) (t₀ : ℝ)
    (hTime : Integrable (fun y => j 0 (t₀,y)))
    (hDiv : ∀ y s, s ∈ uIcc t₀ (f y) → (∑ i, d4 (j i) i (s,y)) = 0)
    (hDt : ∀ y, ∀ s ∈ uIcc t₀ (f y), HasDerivAt (fun t => j 0 (t,y)) (d4 (j 0) 0 (s,y)) s)
    (hInt : ∀ y i, IntervalIntegrable (fun s => d4 (j i) i (s,y)) volume t₀ (f y))
    (hSmooth : ∀ i : Axis, ContDiff ℝ 1 (fun y => ∫ t in t₀..f y, j i.succ (t,y)))
    (hCompact : ∀ i : Axis, HasCompactSupport (fun y => ∫ t in t₀..f y, j i.succ (t,y)))
    (hLeibniz : ∀ (i : Axis) y,
      partialD (fun y => ∫ t in t₀..f y, j i.succ (t,y)) i y =
        (∫ t in t₀..f y, d4 (j i.succ) i.succ (t,y)) + partialD f i y * j i.succ (f y,y)) :
    (∫ y, j 0 (f y,y) - ∑ i : Axis, partialD f i y * j i.succ (f y,y)) =
      ∫ y, j 0 (t₀,y) := by
  let F (i : Axis) (y : Space3) := ∫ t in t₀..f y, j i.succ (t,y)
  apply integral_timeBoundaryDensity_of_compactDivergence (J := fun i y => -F i y) hTime
    (fun i => (hSmooth i).neg) (fun i => (hCompact i).neg)
  intro y
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (hDt y) (hInt y 0)
  have hDivInt : (∫ t in t₀..f y, ∑ i : Axis, d4 (j i.succ) i.succ (t,y)) =
      -(∫ t in t₀..f y, d4 (j 0) 0 (t,y)) := by
    rw [← intervalIntegral.integral_neg]
    apply intervalIntegral.integral_congr
    intro s hs
    have h := hDiv y s hs
    rw [Fin.sum_univ_succ] at h
    linarith only [h]
  rw [intervalIntegral.integral_finsetSum (fun i _ => hInt y i.succ), hFTC] at hDivInt
  have hPart (i : Axis) : partialD (fun w => -F i w) i y = -partialD (F i) i y := by
    change fderiv ℝ (-(F i)) y (axis i) = -fderiv ℝ (F i) y (axis i)
    rw [fderiv_neg]
    rfl
  simp only [hPart, F, hLeibniz]
  rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
  linarith only [hDivInt]

/-- The transverse coordinate density uses the absolute Jacobian. Its
normal contraction with the ADM graph carries the determinant sign. -/
theorem faceWard_graphDensity_orientation {Jt Jr tN rN tR rR : ℝ}
    (hΔ : tN*rR - rN*tR ≠ 0) :
    let Δ := tN*rR - rN*tR
    |Δ| * ((rR*Jt - tR*Jr)/Δ) = SignType.sign Δ * (rR*Jt - tR*Jr) := by
  dsimp only
  rcases lt_or_gt_of_ne hΔ with h | h
  · rw [abs_of_neg h, sign_neg h]
    norm_num
    field_simp [hΔ]
    ring
  · rw [abs_of_pos h, sign_pos h]
    norm_num
    field_simp [hΔ]

/-- For increasing areal radius the past and future normalized
transverse frames have opposite orientation in ADM coordinates.
Here s is the nonzero date derivative of the null generator. -/
theorem faceWard_transverseDeterminant (future : Bool) {α ψ β s : ℝ}
    (hα : 0 < α) (hψ : 0 < ψ) (hs : s ≠ 0) :
    let a := α / ψ^2
    let d := if future then -a else a
    let tN := (2*α^2*s)⁻¹
    let rN := tN*(-d-β)
    let rR := s*(d-β)
    tN*rR - rN*s = (if future then -1 else 1) / (α * ψ^2) := by
  cases future <;> simp only [Bool.false_eq_true, ↓reduceIte] <;>
    field_simp [hα.ne', hψ.ne', hs] <;> ring

/-- Exhaust the physical face by shrinking its inner areal cut.
The hypothesis uses Lebesgue measure in areal radius after angular integration. -/
theorem faceWard_rawIntegral_tendsto {raw : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hraw : IntervalIntegrable raw volume 0 R) :
    Tendsto (fun δ => ∫ r in δ..R, raw r) (𝓝[>] (0 : ℝ)) (𝓝 (∫ r in 0..R, raw r)) := by
  have hI : IntegrableOn raw (uIcc 0 R) := by
    rw [uIcc_of_le hR.le, integrableOn_Icc_iff_integrableOn_Ioc]
    simpa only [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le] using hraw
  have hc := intervalIntegral.continuousOn_primitive_interval_left hI
  refine (hc 0 left_mem_uIcc).mono_left (le_inf inf_le_left ?_)
  apply le_principal_iff.mpr
  have hLower : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioi (0 : ℝ) := self_mem_nhdsWithin
  have hUpper : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Iio R :=
    nhdsWithin_le_nhds (Iio_mem_nhds hR)
  filter_upwards [hLower, hUpper] with δ hδ hδR
  rw [uIcc_of_le hR.le]
  exact ⟨le_of_lt hδ, le_of_lt hδR⟩

/-- A single oriented face comparison with both shrinking cut terms. The
future cap uses the negative raw density and the past cap the positive one. -/
theorem faceWard_orientedFlux_limit (future : Bool) {K : ℝ} {raw cut₁ cut₂ cap : ℝ → ℝ}
    (hRaw : Tendsto raw (𝓝[>] (0 : ℝ)) (𝓝 K))
    (hCut₁ : Tendsto cut₁ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hCut₂ : Tendsto cut₂ (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hCap : Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 0))
    {Ω : ℝ} (hFlux : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Ω = (if future then -raw δ else raw δ) + cut₁ δ + cut₂ δ + cap δ) :
    Ω = if future then -K else K := by
  have hR : Tendsto (fun δ => if future then -raw δ else raw δ) (𝓝[>] (0 : ℝ))
      (𝓝 (if future then -K else K)) := by
    cases future
    · simpa using hRaw
    · simpa using hRaw.neg
  have h : Tendsto (fun _ : ℝ => Ω) (𝓝[>] (0 : ℝ)) (𝓝 (if future then -K else K)) := by
    simpa only [add_zero] using (((hR.add hCut₁).add hCut₂).add hCap).congr' (hFlux.mono fun _ h => h.symm)
  exact tendsto_nhds_unique tendsto_const_nhds h

/-- Assemble the signed ADM-to-raw comparison on one face. The graph fluxes
use the ADM graph orientation. The cut charges are for moving the compact
second argument first and the smooth first argument second. -/
theorem faceWard_ADM_eq_raw_of_punctured (future : Bool)
    {Ω timeFlux R : ℝ} (hR : 0 < R)
    (raw original gauged compactCharge smoothCharge cap : ℝ → ℝ)
    (hADM : Ω = -timeFlux)
    (hRaw : IntervalIntegrable raw volume 0 R)
    (hStokes : ∀ᶠ δ in 𝓝[>] (0 : ℝ), timeFlux = original δ + cap δ)
    (hGauge : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      gauged δ = original δ + compactCharge δ - smoothCharge δ)
    (hRead : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      gauged δ = if future then (∫ r in δ..R, raw r) else -(∫ r in δ..R, raw r))
    {C₁ C₂ : ℝ}
    (hCompact : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |compactCharge δ| ≤ 4*C₁^2*δ)
    (hSmooth : ∀ᶠ δ in 𝓝[>] (0 : ℝ), |smoothCharge δ| ≤ 4*C₂^2*δ)
    (hCap : Tendsto cap (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Ω = if future then -(∫ r in 0..R, raw r) else (∫ r in 0..R, raw r) := by
  have hC₁ := faceWard_corner_tendsto hCompact
  have hC₂ : Tendsto (fun δ => -smoothCharge δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using (faceWard_corner_tendsto hSmooth).neg
  have hCap' : Tendsto (fun δ => -cap δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [neg_zero] using hCap.neg
  refine faceWard_orientedFlux_limit future (faceWard_rawIntegral_tendsto hR hRaw)
    hC₁ hC₂ hCap' ?_
  filter_upwards [hStokes, hGauge, hRead] with δ hs hg hr
  rw [hADM, hs]
  cases future <;> simp only [Bool.false_eq_true, ↓reduceIte] at hr ⊢ <;>
    linarith only [hg, hr]

/-- On the future face, the signed raw comparison supplies the right-hand
side of the equatorial Green consumer after the physical mode regrouping. -/
theorem faceWard_futureRaw_regroup {κ : Type*} {Ω R : ℝ}
    {raw : ℝ → ℝ} (block : κ → ℝ → ℝ)
    (hFlux : Ω = -(∫ r in 0..R, raw r))
    (hBlocks : (∫ r in 0..R, raw r) = ∑' k, ∫ r in 0..R, block k r) :
    Ω = ∑' k, -(∫ r in 0..R, block k r) := by
  rw [hFlux, hBlocks, tsum_neg]

end GraphStokes

end QG.Scalar.Laboratory
