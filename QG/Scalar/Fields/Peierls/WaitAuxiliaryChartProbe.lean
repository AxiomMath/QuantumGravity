import QG.Scalar.Fields.Peierls.WaitAuxiliaryFramedPair
import QG.Scalar.Fields.Slices.SliceChartVariation
import QG.Scalar.Geometry.Dirichlet.CandidateRay

/-! The compact auxiliary chart probe in a lapse-scaled normal frame. -/

noncomputable section

open Filter Matrix
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow
open QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.ADM QG.Scalar.Geometry.Dirichlet

open private shiftFrame_mulVec shiftFrame_col_zero shiftFrame_col_space from QG.Scalar.Geometry.Spacetime.ADMFrame
open private assembledSlice_apply from QG.Scalar.Fields.Slices.PhysicalSliceDual

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1500000

private theorem shiftFrame_transpose_mulVec (V : Axis → ℝ) (w : Form4) :
    (shiftFrame V)ᵀ *ᵥ w = Fin.cases (w 0 - ∑ i : Axis, V i * w i.succ) (fun i => w i.succ) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · change (fun a => shiftFrame V a 0) ⬝ᵥ w = _
    rw [shiftFrame_col_zero, dotProduct, Fin.sum_univ_succ]
    simp only [normalMultiple, Fin.cases_zero, Fin.cases_succ, one_mul, Pi.neg_apply, neg_mul,
      Finset.sum_neg_distrib, sub_eq_add_neg]
  · change (fun a => shiftFrame V a j.succ) ⬝ᵥ w = _
    rw [shiftFrame_col_space]
    simp [dotProduct, Pi.single_apply, ite_mul]

private theorem shiftFrame_assemble_shift (h : Mat3) (N : ℝ) (V A : Axis → ℝ)
    (hh : h.IsSymm) : (shiftFrame V)ᵀ * assemble h N A * shiftFrame V = assemble h N (A - V) := by
  have he (w : Form4) : ((shiftFrame V)ᵀ * assemble h N A * shiftFrame V) *ᵥ w =
      assemble h N (A - V) *ᵥ w := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, shiftFrame_mulVec, assemble_mulVec h N A hh,
      shiftFrame_transpose_mulVec, assemble_mulVec h N (A - V) hh]
    have hX : (fun i : Axis => (Fin.cases (w 0) (fun i => -V i * w 0 + w i.succ) : Form4) i.succ +
        A i * (Fin.cases (w 0) (fun i => -V i * w 0 + w i.succ) : Form4) 0) =
        fun i => w i.succ + (A - V) i * w 0 := by
      funext i
      simp only [Fin.cases_zero, Fin.cases_succ, Pi.sub_apply]
      ring
    simp only [Fin.cases_zero, Fin.cases_succ] at hX ⊢
    rw [hX]
    funext j
    refine Fin.cases ?_ (fun _ => ?_) j
    · simp only [Fin.cases_zero, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
      ring
    · rfl
  ext i j
  have h := congrFun (he (Pi.single j 1)) i
  simpa only [Matrix.mulVec_single_one, Matrix.col_apply] using h

/-- The auxiliary metric test has lapse, shift and conformal slots in
the background normal frame. The longitudinal potential contributes only
to the canonical momentum test. -/
theorem sliceChartAuxiliaryProbe_frame (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (a : Auxiliary 2) (b : TestAux) (r : Space3) :
    let h := spatialMetric c y (realizeAux a) r
    let N := 1 + (realizeAux a).2.1 r
    let V := fun i => (realizeAux a).2.2 i r
    let Q := shiftFrame V
    let v := testAux b
    let dV := fun i => v.2.2 i r
    let dN := v.2.1 r
    let dH : Mat3 := v.1.1 r • 1
    Qᵀ * sliceChartMetricTangent c (coordinates 2 y,a) (0,includeAux 2 b) r * Q =
      Matrix.of (Fin.cases (Fin.cases (-2 * N * dN) (h *ᵥ dV))
        fun i => Fin.cases ((h *ᵥ dV) i) (dH i)) := by
  intro h N V Q v dV dN dH
  let P : FieldInput := (coordinates 2 y,a)
  let Z : FieldInput := (0,includeAux 2 b)
  let m := sliceChartMetricTangent c P Z r
  let A (s : ℝ) := liftMetric c y (realizeAux a + s • v) r
  have hline : HasDerivAt (fun s : ℝ => P + s • Z) Z 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const Z).const_add P
  have hRead (s : ℝ) (i j : Index) : assembledSlice c (P + s • Z) i j r = A s i j := by
    have hPZ : P + s • Z = ((coordinates 2 y,a + s • includeAux 2 b) : FieldInput) := by
      simp only [P, Z, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero]
    rw [assembledSlice_apply, hPZ]
    change assemble ((fieldValues c ((coordinates 2 y,a + s • includeAux 2 b) : FieldInput) r).metric)
      (1 + (fieldValues c ((coordinates 2 y,a + s • includeAux 2 b) : FieldInput) r).lapseCorrection)
      ((fieldValues c ((coordinates 2 y,a + s • includeAux 2 b) : FieldInput) r).shift) i j = _
    rw [fieldValues_eq_baseDensityValues c hy, realizeAux_affine, realizeAux_test]
    rfl
  have hM (i j : Index) : HasDerivAt (fun s => A s i j) (m i j) 0 := by
    have hd := (sliceChartMetric_hasFDerivAt c P r i j).comp_hasDerivAt_of_eq 0 hline (by simp)
    exact hd.congr_of_eventuallyEq (.of_forall fun s => (hRead s i j).symm)
  have hF (i j : Index) : HasDerivAt (fun s => (Qᵀ * A s * Q) i j) ((Qᵀ * m * Q) i j) 0 := by
    simp only [Matrix.mul_apply]
    exact HasDerivAt.fun_sum fun k _ => (HasDerivAt.fun_sum fun l _ =>
      (hM l k).const_mul (Qᵀ i l)).mul_const (Q k j)
  let H (s : ℝ) := h + s • dH
  have hH (s : ℝ) : spatialMetric c y (realizeAux a + s • v) r = H s := by
    ext i j
    simp only [spatialMetric, Matrix.of_apply, Prod.fst_add, Prod.smul_fst, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, H, h, dH, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, kr]
    ring
  have hSymm (s : ℝ) : (H s).IsSymm := by
    rw [← hH]
    apply Matrix.IsSymm.ext
    intro i j
    simp only [spatialMetric, Matrix.of_apply]
    rw [(Energy.tensor_fields_symm hy i j).1, show kr i j = kr j i by simp [kr, eq_comm]]
  have hCentered (s : ℝ) : Qᵀ * A s * Q = assemble (H s) (N+s*dN) (s • dV) := by
    have he : A s = assemble (H s) (N+s*dN) (V + s • dV) := by
      change assemble (spatialMetric c y (realizeAux a + s • v) r)
        (1 + (realizeAux a + s • v).2.1 r) (fun i => (realizeAux a + s • v).2.2 i r) = _
      rw [hH]
      congr 1
      change 1 + ((realizeAux a).2.1 r + s * dN) = N + s * dN
      dsimp only [N]
      ring
    rw [he, shiftFrame_assemble_shift _ _ _ _ (hSymm s), add_sub_cancel_left]
  have hH' (i j : Axis) : HasDerivAt (fun s => H s i j) (dH i j) 0 := by
    simpa only [H, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' (0 : ℝ)).mul_const (dH i j)).const_add (h i j)
  have hN' : HasDerivAt (fun s => N+s*dN) dN 0 := by
    simpa only [one_mul] using ((hasDerivAt_id' (0 : ℝ)).mul_const dN).const_add N
  have hShift' (i : Axis) : HasDerivAt (fun s : ℝ => s * dV i) (dV i) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (dV i)
  have hV' (i : Axis) : HasDerivAt (fun s => (H s *ᵥ (s • dV)) i) ((h *ᵥ dV) i) 0 := by
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
    exact HasDerivAt.fun_sum fun j _ => by
      simpa only [zero_mul, zero_smul, H, mul_zero, add_zero, zero_add] using
        (hH' i j).fun_mul (hShift' j)
  have hCross' : HasDerivAt (fun s : ℝ => ∑ i : Axis, (H s *ᵥ (s • dV)) i * (s * dV i)) 0 0 := by
    have hTerm (i : Axis) :
        HasDerivAt (fun s : ℝ => (H s *ᵥ (s • dV)) i * (s * dV i)) 0 0 := by
      simpa only [zero_mul, zero_smul, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, add_zero] using
        (hV' i).fun_mul (hShift' i)
    simpa only [Finset.sum_const_zero] using (HasDerivAt.fun_sum fun i _ => hTerm i)
  ext i j
  have hF' := (hF i j).congr_of_eventuallyEq (.of_forall fun s =>
    congrArg (fun M : Tensor => M i j) (hCentered s).symm)
  apply hF'.unique
  refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
  · change HasDerivAt (fun s : ℝ => -(N+s*dN)^2 +
        ∑ i : Axis, (H s *ᵥ (s • dV)) i * (s * dV i)) (-2*N*dN) 0
    convert (hN'.pow 2).neg.fun_add hCross' using 1
    simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, zero_mul, add_zero]
    ring
  · exact hV' j
  · exact hV' i
  · exact hH' i j

/-- The auxiliary probe has no scalar component. -/
@[simp] theorem sliceChartScalarTangent_auxiliary (b : TestAux) :
    sliceChartScalarTangent (0,includeAux 2 b) = 0 := by
  change (⇑(strongReadingScalar 0) : Space3 → ℝ) = 0
  rw [map_zero]
  rfl

/-- The chart metric probe vanishes where its auxiliary slots vanish. -/
theorem sliceChartAuxiliaryProbe_zero (c : Constants) {y : Amp} (hy : SmoothEnergy y)
    (a : Auxiliary 2) (b : TestAux) (r : Space3) (hOff : ∀ f ∈ auxFields (testAux b), f r = 0) :
    sliceChartMetricTangent c (coordinates 2 y,a) (0,includeAux 2 b) r = 0 := by
  let V := fun i => (realizeAux a).2.2 i r
  let Q := shiftFrame V
  let M := sliceChartMetricTangent c (coordinates 2 y,a) (0,includeAux 2 b) r
  have hU : (testAux b).1.1 r = 0 := hOff _ (auxiliarySlot_mem _ (false,none))
  have hN : (testAux b).2.1 r = 0 := hOff _ (auxiliarySlot_mem _ (true,none))
  have hV (i : Axis) : (testAux b).2.2 i r = 0 := hOff _ (auxiliarySlot_mem _ (true,some i))
  have hf := sliceChartAuxiliaryProbe_frame c hy a b r
  dsimp only at hf
  have hz : Qᵀ * M * Q = 0 := by
    change (shiftFrame V)ᵀ * M * shiftFrame V = _
    rw [hf]
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp only [Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.zero_apply, hU, hN, hV,
        mul_zero, zero_smul, Matrix.mulVec, dotProduct, Finset.sum_const_zero]
  have hu : IsUnit Q.det := shiftFrame_isUnit_det V
  have hut := Matrix.isUnit_det_transpose Q hu
  have he := congrArg (fun A : Tensor => (Qᵀ)⁻¹ * A * Q⁻¹) hz
  simpa only [← Matrix.mul_assoc (Qᵀ)⁻¹ (Qᵀ * M) Q, ← Matrix.mul_assoc (Qᵀ)⁻¹ Qᵀ M,
    Matrix.nonsing_inv_mul _ hut, Matrix.one_mul, Matrix.mul_assoc M Q Q⁻¹,
    Matrix.mul_nonsing_inv _ hu, Matrix.mul_one, Matrix.mul_zero, Matrix.zero_mul] using he

end QG.Scalar.Fields
