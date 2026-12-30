import QG.Scalar.Measurements.Survey.Launches.PilotGrazingGaussianOperator
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialFlow

/-! Uniqueness for the homogeneous scalar polynomial on the full time slab. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Set MvPolynomial QG.Scalar.Laboratory
open scoped Matrix
open private FlowCoordinates flowEncode flowDecode flowDecode_encode
  flowOperator flowOperator_apply from QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPolynomialFlow

set_option autoImplicit false
set_option maxHeartbeats 800000

/-- The leading scalar polynomial remains zero on both sides of its zero initial datum. -/
theorem pilotGrazingScalarZero {b : ℝ} (hb : 0 < b) (n : ℕ)
    (A B C Z : ℝ → Matrix (Fin 3) (Fin 3) ℂ) (d : ℝ → ℂ)
    (u : ℝ → MvPolynomial (Fin 3) ℂ)
    (hM : ∀ i j, ContinuousOn (fun t => B t i j) (Icc (-b) b) ∧
      ContinuousOn (fun t => C t i j) (Icc (-b) b) ∧ ContinuousOn (fun t => Z t i j) (Icc (-b) b))
    (hd : ContinuousOn d (Icc (-b) b))
    (hs : ∀ t ∈ Icc (-b) b, (C t)ᵀ = C t ∧ (Z t)ᵀ = Z t)
    (hdeg : ∀ t, (u t).totalDegree ≤ n) (hu : u 0 = 0)
    (hD : ∀ t ∈ Icc (-b) b, ∀ h,
      HasDerivAt (fun s => AddMonoidAlgebra.coeff (u s) h) (AddMonoidAlgebra.coeff
        ((-Complex.I) • (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (u t) +
          pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (u t) +
          d t • u t)) h) t) :
    ∀ t ∈ Icc (-b) b, u t = 0 := by
  classical
  let P (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ := (Complex.I / 2) • C t
  let M (t : ℝ) := B t + Z t * C t
  let Q (t : ℝ) := -M t
  let δ (t : ℝ) := -(M t).trace / 2 + (-Complex.I) * d t
  let E := FlowCoordinates (Fin 3) Unit n
  let v (t : ℝ) : E := flowEncode (fun _ : Unit => u t)
  let G (t : ℝ) : E →L[ℂ] E := flowOperator (P t) (Q t) (fun _ _ : Unit => δ t)
  have hMcont (i j : Fin 3) : ContinuousOn (fun t => M t i j) (Icc (-b) b) := by
    simp only [M, Matrix.add_apply, Matrix.mul_apply]
    exact (hM i j).1.add (continuousOn_finsetSum _ fun k _ =>
      (hM i k).2.2.mul (hM k j).2.1)
  have hPcont (i j : Fin 3) : ContinuousOn (fun t => P t i j) (Icc (-b) b) := by
    change ContinuousOn (fun t => (Complex.I / 2) • C t i j) (Icc (-b) b)
    exact (hM i j).2.1.const_smul (Complex.I / 2)
  have hQcont (i j : Fin 3) : ContinuousOn (fun t => Q t i j) (Icc (-b) b) :=
    (hMcont i j).neg
  have hδcont : ContinuousOn δ (Icc (-b) b) := by
    change ContinuousOn (fun t => -(∑ i, M t i i) / 2 + (-Complex.I) * d t) (Icc (-b) b)
    exact ((continuousOn_finsetSum _ fun i _ => hMcont i i).neg.div_const _).add (hd.const_mul _)
  have hGcont : ContinuousOn G (Icc (-b) b) := by
    unfold G flowOperator
    exact ((continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (hPcont i j).smul continuousOn_const).add
      (continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
        (hQcont i j).smul continuousOn_const)).add
      (continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun _ _ =>
        hδcont.smul continuousOn_const)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hGcont
  have hDecode (t : ℝ) : flowDecode (v t) = fun _ : Unit => u t :=
    flowDecode_encode _ (fun _ => hdeg t)
  have hWeyl (t : ℝ) (ht : t ∈ Icc (-b) b) :
      (-Complex.I) • (pilotGrazingH₂ (A t) (B t) (C t) (Z t) (u t) +
        pilotGrazingQuadratic (grazingGaussianRate (A t) (B t) (C t) (Z t)) (u t) +
        d t • u t) = grazingPolynomialTransport (P t) (Q t) 0 (u t) + δ t • u t := by
    have hOp := pilotGrazingGaussianOperator (A t) (B t) (C t) (Z t)
      (hs t ht).1 (hs t ht).2 (u t)
    change _ + _ = Complex.I • grazingPolynomialTransport (P t) (Q t)
      (-(M t).trace / 2) (u t) at hOp
    have hI : (-Complex.I) * Complex.I = 1 := by simp [Complex.I_mul_I]
    rw [hOp, smul_add, smul_smul, hI, one_smul, smul_smul]
    simp only [δ, add_smul, grazingPolynomialTransport, zero_smul, add_zero, add_assoc]
  have hDeriv (t : ℝ) (ht : t ∈ Icc (-b) b) : HasDerivAt v (G t (v t)) t := by
    apply hasDerivAt_pi.mpr
    intro a
    apply hasDerivAt_pi.mpr
    intro h
    have hOp : G t (v t) a h =
        AddMonoidAlgebra.coeff (grazingPolynomialTransport (P t) (Q t) 0 (u t) +
          δ t • u t) h.val := by
      simpa only [G, hDecode, Fintype.sum_unique] using
        flowOperator_apply (P t) (Q t) (fun _ _ : Unit => δ t) (v t) a h
    rw [hOp, ← hWeyl t ht]
    exact hD t ht h.val
  have hv : v 0 = 0 := by
    funext a h
    change AddMonoidAlgebra.coeff (u 0) h.val = 0
    rw [hu, AddMonoidAlgebra.coeff_zero]
    rfl
  intro t ht
  have h0mem : (0 : ℝ) ∈ Icc (-b) b := ⟨neg_nonpos.mpr hb.le, hb.le⟩
  have hMem (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Icc (-b) b := by
    simpa only [smul_eq_mul, mul_zero, zero_add] using
      (convex_Icc (-b) b) h0mem ht (sub_nonneg.mpr h.2) h.1 (sub_add_cancel 1 s)
  let w (s : ℝ) := v (s * t)
  let w' (s : ℝ) := t • G (s * t) (v (s * t))
  have hw (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) : HasDerivAt w (w' s) s := by
    have hTime : HasDerivAt (fun r : ℝ => r * t) t s := by
      simpa only [id_eq, one_mul] using (hasDerivAt_id' s).mul_const t
    exact (hDeriv (s * t) (hMem s h)).scomp s hTime
  have hBound (s : ℝ) (h : s ∈ Ico (0 : ℝ) 1) : ‖w' s‖ ≤ (|t| * K) * ‖w s‖ := by
    change ‖t • G (s * t) (v (s * t))‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (((G (s * t)).le_opNorm (v (s * t))).trans
      (mul_le_mul_of_nonneg_right (hK _ (hMem s (Ico_subset_Icc_self h))) (norm_nonneg _)))
      (abs_nonneg t)
  have hw0 : w 0 = 0 := by simpa only [w, zero_mul] using hv
  have hEnd : w 1 = 0 := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right
    (fun s h => (hw s h).continuousAt.continuousWithinAt)
    (fun s h => (hw s (Ico_subset_Icc_self h)).hasDerivWithinAt)
    hw0 hBound 1 ⟨zero_le_one, le_rfl⟩
  have hvt : v t = 0 := by simpa only [w, one_mul] using hEnd
  rw [← congrFun (hDecode t) (), hvt]
  exact Finset.sum_eq_zero fun m _ => (monomial m.val).map_zero

end QG.Scalar.Measurements.Stations
