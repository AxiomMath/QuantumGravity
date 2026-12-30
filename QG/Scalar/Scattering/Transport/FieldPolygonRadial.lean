import QG.Scalar.Scattering.Transport.FieldAffineChart
import QG.Canonical.BlackHoles.PolygonView

/-! Energy as a Lipschitz coordinate on the positive dilation orbit of the
sixteen TT legs of a polygon row. -/

noncomputable section

open MeasureTheory Set
open scoped NNReal

namespace QG.Scalar.Scattering

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw QG.Canonical.PolygonView

set_option autoImplicit false

variable {s : ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3} {shape : Shape41 → Order} {n : ℕ}

/-- Polygon coordinates held fixed while the energy coordinate varies. -/
abbrev FieldPolygonBase (n : ℕ) := Mat3 × Space3 × Shape41 × Space3 × Shell n

def fieldPolygonRow (x : FieldPolygonBase n) (ζ : ℝ) : Row :=
  (x.1, x.2.1, ζ, x.2.2.1, x.2.2.2.1)

def fieldPolygonMap (A : QG.Canonical.PolygonView.Chart s μ shape) (c : Constants) (odd : Bool) :
    FieldPolygonBase n × ℝ → Shell (16 + scalarCount odd + n) :=
  fun p => insertMomenta c odd (A.momenta (fieldPolygonRow p.1 p.2)) p.1.2.2.2.2

def fieldPolygonDomain (A : QG.Canonical.PolygonView.Chart s μ shape) (odd : Bool) : Set (FieldPolygonBase n × ℝ) :=
  {p | fieldPolygonRow p.1 p.2 ∈ A.domain odd}

def fieldPolygonTTIndex (odd : Bool) (n : ℕ) : Fin 16 ↪ Fin (16 + scalarCount odd + n) :=
  (Fin.castAddEmb (scalarCount odd)).trans (Fin.castAddEmb n)

def fieldPolygonBlock (odd : Bool) (n : ℕ) : Finset (Fin (16 + scalarCount odd + n)) :=
  Finset.univ.map (fieldPolygonTTIndex odd n)

@[simp] theorem fieldPolygonBlock_card (odd : Bool) (n : ℕ) :
    (fieldPolygonBlock odd n).card = 16 := by
  simp [fieldPolygonBlock]

private theorem fieldPolygonBlock_mem {odd : Bool} {n : ℕ}
    {i : Fin (16 + scalarCount odd + n)} : i ∈ fieldPolygonBlock odd n ↔ i.val < 16 := by
  simp only [fieldPolygonBlock, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro hi
    exact ⟨⟨i.val, hi⟩, Fin.ext rfl⟩

private theorem fieldPolygonTT_insert (c : Constants) (odd : Bool) (p : CarrierMomenta)
    (k : Shell n) (j : Fin 16) :
    insertMomenta c odd p k (fieldPolygonTTIndex odd n j) = c.length⁻¹ • p.1 j := by
  simp only [fieldPolygonTTIndex, Function.Embedding.trans_apply, Fin.coe_castAddEmb,
    insertMomenta, Fin.addCases_left]

/-- On each polygon energy fibre the TT block follows its centred dilation
orbit, while the scalar leg and the residual occupation stay fixed. -/
theorem fieldPolygonRadialChart (A : QG.Canonical.PolygonView.Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ) :
    FieldRadialChart (fieldPolygonMap (n := n) A c odd) (fieldPolygonDomain A odd)
      (fieldPolygonBlock odd n) := by
  classical
  intro x ζ₀ hζ₀
  let a₀ := fieldPolygonRow x ζ₀
  have ha₀ : a₀ ∈ A.domain odd := hζ₀
  have hScale₀ : 0 < A.scale a₀ := (A.regular odd a₀ ha₀).2.2.2.2.2.2.2.2.1
  let M : Space3 := (16 : ℝ)⁻¹ • (a₀.momentum - a₀.scalar)
  let V (j : Fin 16) : Space3 := A.scale a₀ • rotate a₀.frame (shape a₀.shape j)
  let f (z : ℝ) := (∑ j, ‖M + z • V j‖) + ‖a₀.scalar‖
  have hLip : ∃ L : ℝ≥0, LipschitzWith L f := by
    refine ⟨∑ j, ‖V j‖₊, LipschitzWith.of_le_add_mul _ ?_⟩
    intro z z'
    have hBound (j : Fin 16) : ‖M + z • V j‖ ≤ ‖M + z' • V j‖ + ‖V j‖ * dist z z' := by
      have hAdd : M + z • V j = (M + z' • V j) + (z-z') • V j := by
        rw [add_assoc, ← add_smul, show z' + (z - z') = z by ring]
      calc
        ‖M + z • V j‖ = ‖(M + z' • V j) + (z-z') • V j‖ := congrArg norm hAdd
        _ ≤ ‖M + z' • V j‖ + ‖(z-z') • V j‖ := norm_add_le _ _
        _ = ‖M + z' • V j‖ + ‖V j‖ * dist z z' := by
          simp only [norm_smul, Real.norm_eq_abs, Real.dist_eq, mul_comm]
    have hSum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hBound j
    rw [Finset.sum_add_distrib, ← Finset.sum_mul] at hSum
    simp only [f, NNReal.coe_sum, coe_nnnorm]
    linarith
  let p₀ := fieldPolygonMap A c odd (x,ζ₀)
  have hSumTT : (∑ j, (A.momenta a₀).1 j) = a₀.momentum - a₀.scalar :=
    eq_sub_of_add_eq (A.momentum ha₀)
  have hCentre : ((fieldPolygonBlock odd n).card : ℝ)⁻¹ •
      (∑ i ∈ fieldPolygonBlock odd n, p₀ i) = c.length⁻¹ • M := by
    rw [fieldPolygonBlock_card, fieldPolygonBlock, Finset.sum_map]
    simp only [p₀, fieldPolygonMap, fieldPolygonTT_insert]
    rw [← Finset.smul_sum, hSumTT]
    exact smul_comm (16 : ℝ)⁻¹ c.length⁻¹ (a₀.momentum - a₀.scalar)
  refine ⟨f, hLip, ?_⟩
  intro ζ hζ
  let a := fieldPolygonRow x ζ
  have ha : a ∈ A.domain odd := hζ
  have hScale : 0 < A.scale a := (A.regular odd a ha).2.2.2.2.2.2.2.2.1
  let z := A.scale a / A.scale a₀
  have hz : 0 < z := div_pos hScale hScale₀
  have hScaleEq : z * A.scale a₀ = A.scale a := div_mul_cancel₀ _ hScale₀.ne'
  have hLeg (j : Fin 16) : (A.momenta a).1 j = M + z • V j := by
    change M + A.scale a • rotate a₀.frame (shape a₀.shape j) =
      M + z • (A.scale a₀ • rotate a₀.frame (shape a₀.shape j))
    rw [smul_smul, hScaleEq]
  refine ⟨z, hz, ?_, ?_⟩
  · change (∑ j, ‖M + z • V j‖) + ‖a₀.scalar‖ = ζ
    simpa only [hLeg, show (A.momenta a).2 = a₀.scalar from rfl,
      show a.energy = ζ from rfl] using A.charge ha
  · funext i
    refine Fin.addCases (fun l => ?_) (fun j => ?_) i
    · refine Fin.addCases (fun j => ?_) (fun j => ?_) l
      · change insertMomenta c odd (A.momenta a) x.2.2.2.2 (fieldPolygonTTIndex odd n j) =
          fieldCentredDilation (fieldPolygonBlock odd n) p₀ z (fieldPolygonTTIndex odd n j)
        have hj : fieldPolygonTTIndex odd n j ∈ fieldPolygonBlock odd n :=
          fieldPolygonBlock_mem.mpr j.isLt
        have hp₀ : p₀ (fieldPolygonTTIndex odd n j) = c.length⁻¹ • (M + V j) :=
          fieldPolygonTT_insert c odd (A.momenta a₀) x.2.2.2.2 j
        rw [fieldCentredDilation_apply, ite_eq_left hj, hCentre, fieldPolygonTT_insert, hLeg, hp₀,
          ← smul_sub, add_sub_cancel_left]
        simp only [smul_add, smul_smul, mul_comm]
      · have hj : Fin.castAdd n (Fin.natAdd 16 j) ∉ fieldPolygonBlock odd n := by
          intro h
          have hlt := fieldPolygonBlock_mem.mp h
          simp only [Fin.val_castAdd, Fin.val_natAdd] at hlt
          omega
        rw [fieldCentredDilation_apply, ite_eq_right hj]
        simp only [fieldPolygonMap, insertMomenta, Fin.addCases_left, Fin.addCases_right]
        rfl
    · have hj : Fin.natAdd (16 + scalarCount odd) j ∉ fieldPolygonBlock odd n := by
        intro h
        have hlt := fieldPolygonBlock_mem.mp h
        simp only [Fin.val_natAdd] at hlt
        omega
      rw [fieldCentredDilation_apply, ite_eq_right hj]
      simp only [fieldPolygonMap, insertMomenta, Fin.addCases_right]

end QG.Scalar.Scattering
