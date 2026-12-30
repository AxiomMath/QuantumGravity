import QG.Scalar.Fields.Peierls.WaitLegendreMomentum
import QG.Scalar.Geometry.Spacetime.HarmonicADM

/-! The two geometric momentum densities preserve equality of the first
parameter tangent of the spacetime fields. -/

noncomputable section

open Filter Matrix Set
open scoped Classical ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Scalar.Geometry.ADM
open private const add sub mul div_const inv sum det inv_entry coordinate
  from QG.Scalar.Fields.Peierls.WaitEulerParameterJets

private abbrev Param := ℝ × ScalarModel.Four

namespace SameParameterTangent

private theorem sqrt {O : Set Param} {F G : Param → ℝ}
    (h : SameParameterTangent O F G) (hF : ∀ z ∈ O, 0 < F z) (hG : ∀ z ∈ O, 0 < G z) :
    SameParameterTangent O (fun z => Real.sqrt (F z)) (fun z => Real.sqrt (G z)) := by
  refine ⟨h.left.sqrt (fun z hz => (hF z hz).ne'), h.right.sqrt (fun z hz => (hG z hz).ne'),
    fun q hq => congrArg Real.sqrt (h.base q hq), ?_⟩
  intro q hq
  obtain ⟨d,hf,hg⟩ := h.rate q hq
  have hA := hf.sqrt (hF (0,q) hq).ne'
  have hB := hg.sqrt (hG (0,q) hq).ne'
  rw [← h.base q hq] at hB
  exact ⟨_,hA,hB⟩

private theorem invSpatialEntry {O : Set Param} {A B : Param → Mat3}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hA : ∀ z ∈ O, 0 < (A z).det) (hB : ∀ z ∈ O, 0 < (B z).det) (i j : Axis) :
    SameParameterTangent O (fun z => (A z)⁻¹ i j) (fun z => (B z)⁻¹ i j) := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_fin_succ_eq_det_submatrix]
  exact mul (inv (det h) (fun z hz => (hA z hz).ne') (fun z hz => (hB z hz).ne'))
    (mul (const _) (det fun a b => h (j.succAbove a) (i.succAbove b)))

/-- The tensor and scalar momenta are local smooth functions of the common
first parameter jet and its differentiated spatial and time entries. -/
theorem momenta {c : Constants} {O : Set Param} (hO : IsOpen O)
    {A B : Param → Tensor} {F G : Param → ℝ}
    (h : ∀ i j, SameParameterTangent O (fun z => A z i j) (fun z => B z i j))
    (hFG : SameParameterTangent O F G)
    (hA : ∀ z ∈ O, 0 < (spatialBlock (A z)).det ∧ (A z).det < 0)
    (hB : ∀ z ∈ O, 0 < (spatialBlock (B z)).det ∧ (B z).det < 0) :
    (∀ i j, SameParameterTangent O
      (fun z => densitized c (fun q => A (z.1,q)) z.2 i j)
      (fun z => densitized c (fun q => B (z.1,q)) z.2 i j)) ∧
      SameParameterTangent O (fun z => scalarPi (fun q => A (z.1,q), fun q => F (z.1,q)) z.2)
        (fun z => scalarPi (fun q => B (z.1,q), fun q => G (z.1,q)) z.2) := by
  let P := fun z => spatialBlock (A z)
  let Q := fun z => spatialBlock (B z)
  have hP (i j : Axis) : SameParameterTangent O (fun z => P z i j) (fun z => Q z i j) := h i.succ j.succ
  have hPpos (z : Param) (hz : z ∈ O) := (hA z hz).1
  have hQpos (z : Param) (hz : z ∈ O) := (hB z hz).1
  have hInv := invSpatialEntry hP hPpos hQpos
  have hVol := (det hP).sqrt hPpos hQpos
  have hAunit (z : Param) (hz : z ∈ O) := (hA z hz).2.ne
  have hBunit (z : Param) (hz : z ∈ O) := (hB z hz).2.ne
  have hMinor (D : Tensor) :
      D⁻¹ 0 0 = (spatialBlock D).det / D.det := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
      Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp [Fin.succAbove_zero, spatialBlock, div_eq_mul_inv, mul_comm]
  have hAI (z : Param) (hz : z ∈ O) : (A z)⁻¹ 0 0 < 0 := by
    rw [hMinor _]
    exact div_neg_of_pos_of_neg (hA z hz).1 (hA z hz).2
  have hBI (z : Param) (hz : z ∈ O) : (B z)⁻¹ 0 0 < 0 := by
    rw [hMinor _]
    exact div_neg_of_pos_of_neg (hB z hz).1 (hB z hz).2
  have hNegA (z : Param) (hz : z ∈ O) : 0 < -(((A z)⁻¹ 0 0)⁻¹) :=
    neg_pos.mpr (inv_lt_zero.mpr (hAI z hz))
  have hNegB (z : Param) (hz : z ∈ O) : 0 < -(((B z)⁻¹ 0 0)⁻¹) :=
    neg_pos.mpr (inv_lt_zero.mpr (hBI z hz))
  have hN : SameParameterTangent O (fun z => lapseOf (A z)) (fun z => lapseOf (B z)) := by
    unfold lapseOf
    simpa only [zero_sub] using
      (sub (const 0) (inv (inv_entry h hAunit hBunit 0 0)
        (fun z hz => (hAI z hz).ne) (fun z hz => (hBI z hz).ne))).sqrt
          (by simpa only [zero_sub] using hNegA) (by simpa only [zero_sub] using hNegB)
  have hNzA (z : Param) (hz : z ∈ O) : lapseOf (A z) ≠ 0 := (Real.sqrt_pos.mpr (hNegA z hz)).ne'
  have hNzB (z : Param) (hz : z ∈ O) : lapseOf (B z) ≠ 0 := (Real.sqrt_pos.mpr (hNegB z hz)).ne'
  have hNi := inv hN hNzA hNzB
  have hV (i : Axis) : SameParameterTangent O (fun z => shiftOf (A z) i)
      (fun z => shiftOf (B z) i) := sum fun j _ => mul (hInv i j) (h 0 j.succ)
  have hK (i j : Axis) : SameParameterTangent O
      (fun z => Kslice (fun q => A (z.1,q)) z.2 i j)
      (fun z => Kslice (fun q => B (z.1,q)) z.2 i j) := by
    simp only [Kslice,Matrix.of_apply,div_eq_mul_inv,_root_.mul_inv_rev]
    exact mul (sub (coordinate hO (hP i j) 0) (sum fun k _ =>
      add (add (mul (hV k) (coordinate hO (hP i j) k.succ))
        (mul (hP k j) (coordinate hO (hV k) i.succ)))
        (mul (hP i k) (coordinate hO (hV k) j.succ))))
          (mul hNi (const (2 : ℝ)⁻¹))
  constructor
  · intro i j
    simp only [densitized,Matrix.smul_apply,smul_eq_mul,Matrix.sub_apply,Matrix.mul_apply,dot3]
    exact mul (div_const hVol c.gamma)
      (sub (sum fun k _ => mul (sum fun l _ => mul (hInv i l) (hK l k)) (hInv k j))
        (mul (sum fun k _ => sum fun l _ => mul (hInv k l) (hK k l)) (hInv i j)))
  · simp only [scalarPi,div_eq_mul_inv]
    exact mul (mul hVol hNi) (sub (coordinate hO hFG 0)
      (sum fun i _ => mul (hV i) (coordinate hO hFG i.succ)))

end SameParameterTangent

end QG.Scalar.Fields
