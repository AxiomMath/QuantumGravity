import QG.Approximation.GramKernels.BandGram

/-! The finite occupation bands are real under conjugation. Orthogonal subtraction respects the frozen scalar character of the line being changed. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator

variable {H : Hilbert} {n r : ℕ} {b : HilbertBasis (Occupation n) ℂ H.E}
    {σ : Fin n → ℂ} {s t a : ℂ} {x y : H.E}

theorem BandSupport.mul (hx : BandSupport b r x) (a : ℂ) : BandSupport b r (a • x) := by
  intro i hi
  rw [map_smul,lp.coeFn_smul,Pi.smul_apply,hx i hi,smul_zero]

theorem BandSupport.sub (hx : BandSupport b r x) (hy : BandSupport b r y) :
    BandSupport b r (x-y) := by
  intro i hi
  rw [map_sub,lp.coeFn_sub,Pi.sub_apply,hx i hi,hy i hi,sub_self]

theorem SignedLine.mul (hx : SignedLine b σ s x) (hr : conj a = a)
    (ha : a * s = t * a) : SignedLine b σ t (a • x) := by
  constructor <;> intro i <;> rw [map_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul]
  · rw [map_mul,hr,hx.real]
  rw [mul_left_comm,hx.sign,← mul_assoc,ha,mul_assoc]

theorem SignedLine.sub (hx : SignedLine b σ s x) (hy : SignedLine b σ s y) :
    SignedLine b σ s (x-y) := by
  constructor <;> intro i <;> rw [map_sub,lp.coeFn_sub,Pi.sub_apply]
  · rw [map_sub,hx.real,hy.real]
  rw [mul_sub,hx.sign,hy.sign,mul_sub]

theorem SignedLine.pair (hx : SignedLine b σ s x) (hy : SignedLine b σ t y)
    (hb : BandSupport b r x) :
    conj ⟪x,y⟫_ℂ = ⟪x,y⟫_ℂ ∧ ⟪x,y⟫_ℂ * s = t * ⟪x,y⟫_ℂ := by
  have he : ⟪x,y⟫_ℂ = ∑ m ∈ lowBand n r, b.repr x m * b.repr y m := by
    calc
      _ = ⟪bandVector b r (b.repr x),y⟫_ℂ := by rw [hb.eq_sum]
      _ = _ := by
        rw [bandVector,sum_inner]
        apply Finset.sum_congr rfl
        intro m _
        rw [inner_smul_left,hx.real,HilbertBasis.repr_apply_apply b y]
  rw [he,map_sum,Finset.sum_mul,Finset.mul_sum]
  constructor
  · exact Finset.sum_congr rfl fun i _ => by rw [map_mul,hx.real,hy.real]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = (s * b.repr x i) * b.repr y i := by ring
    _ = b.repr x i * (t * b.repr y i) := by rw [← hx.sign,← hy.sign]; ring
    _ = _ := by ring

end QG.Approximation
