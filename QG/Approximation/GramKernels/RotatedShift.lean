import QG.Approximation.GramKernels.WeakShift

/-! Rotate the generator on the oscillator vacuum. The two displacement identities then remove the unknown matrix elements on the right. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

def phaseTurn (z : Label) : Label := (-z.2,z.1)

theorem site_antisymm (h : ℝ) (B : Resolution g s) (a z : Label) :
    2 * (siteForm h B a z - siteForm h B z a) =
      -(Complex.I * (B.skew a z : ℂ) / h) := by
  rw [siteForm,qForm_eq,qForm_eq,real_inner_comm (projector B a.1) (projector B z.1),
    real_inner_comm (projector B a.2) (projector B z.2),
    real_inner_comm (projector B a.1) (projector B z.2),
    real_inner_comm (projector B a.2) (projector B z.1)]
  change _ = -(Complex.I * (↑(⟪projector B a.1,projector B z.2⟫_ℝ -
    ⟪projector B a.2,projector B z.1⟫_ℝ)) / h)
  unfold temp
  push_cast
  ring

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

theorem site_shift (hx : Graph ((finiteCut hh B U).X a) x u)
    (hy : Graph ((finiteCut hh B U).X a) y v) (z : Label) :
    (h:ℂ) * ⟪u,disp hh B U z y⟫_ℂ =
      (h:ℂ) * ⟪x,disp hh B U z v⟫_ℂ - (B.skew a z : ℂ) * ⟪x,disp hh B U z y⟫_ℂ := by
  have he := (site_law hh B U).weak_shift hx hy z
  rw [site_antisymm] at he
  apply mul_left_cancel₀ Complex.I_ne_zero
  change Complex.I * ((h:ℂ) * ⟪u,(finiteCut hh B U).W z y⟫_ℂ) =
    Complex.I * ((h:ℂ) * ⟪x,(finiteCut hh B U).W z v⟫_ℂ -
      (B.skew a z : ℂ) * ⟪x,(finiteCut hh B U).W z y⟫_ℂ)
  rw [mul_left_comm,he]
  have hn : (h:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hh.ne'
  field_simp
  ring

theorem rotate_shift {r : H.E} (hx : Graph ((finiteCut hh B U).X a) x u)
    (hx' : Graph ((finiteCut hh B U).X (phaseTurn a)) x v)
    (hy : Graph ((finiteCut hh B U).X a) y r)
    (hy' : Graph ((finiteCut hh B U).X (phaseTurn a)) y (Complex.I • r))
    (z : Label) : (h:ℂ) * (⟪u,disp hh B U z y⟫_ℂ + Complex.I * ⟪v,disp hh B U z y⟫_ℂ) =
      -(↑(B.skew a z) + Complex.I * ↑(B.skew (phaseTurn a) z)) * ⟪x,disp hh B U z y⟫_ℂ := by
  rw [mul_add,mul_left_comm (h:ℂ) Complex.I,site_shift hh B U hx hy,
    site_shift hh B U hx' hy',map_smul,inner_smul_right]
  generalize ⟪x,disp hh B U z r⟫_ℂ = w
  linear_combination (h:ℂ) * w * Complex.I_sq

theorem poly_vacuum_rotate {n : ℕ} {U : H.E ≃ₗᵢ[ℂ] Osc n} (q p : Coord n) :
    fieldPoly h (-p) q (unitPoly hh U 0) =
      Complex.I • fieldPoly h q p (unitPoly hh U 0) := by
  simp only [fieldPoly,LinearMap.sum_apply,LinearMap.sub_apply,LinearMap.smul_apply,
    q_ladders hh,p_ladders hh,unitPoly_annihilate,Pi.zero_apply,Nat.cast_zero,Real.sqrt_zero,
    Complex.ofReal_zero,zero_smul,zero_add,sub_zero,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [PiLp.neg_apply,neg_div,Complex.ofReal_neg,smul_sub,
    smul_comm Complex.I (↑(q i / h) : ℂ),smul_smul Complex.I Complex.I,Complex.I_mul_I,
    neg_one_smul]
  module

theorem vacuum_graph (a : Label) :
    ∃ r : H.E, Graph ((finiteCut hh B U).X a) (occupationBasis hh U 0) r ∧
      Graph ((finiteCut hh B U).X (phaseTurn a)) (occupationBasis hh U 0) (Complex.I • r) := by
  rw [occupationBasis_apply]
  refine ⟨_,field_core hh B U a _,?_⟩
  have he := field_core hh B U (phaseTurn a) (unitPoly hh U 0)
  simp only [phaseTurn,project_neg,poly_vacuum_rotate hh,map_smul] at he
  exact he

end QG.Approximation
