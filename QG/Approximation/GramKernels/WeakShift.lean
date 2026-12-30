import QG.Approximation.GramKernels.EqualTimeLaws

/-! Differentiate the Weyl relation between two true field-graph inputs. This computes the displacement of the generator weakly on the original Hilbert space. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

namespace WeylLaw

variable (law : WeylLaw A G)
include law

theorem null (x : H.E) : A.W 0 x = x := by
  have he := law.product 0 (-0) x
  rw [law.inverse] at he
  simpa [twist] using he.symm

theorem shift_left (a : Label) (x y : H.E) : ⟪A.W (-a) x,y⟫_ℂ = ⟪x,A.W a y⟫_ℂ := by
  rw [law.undo,neg_neg]

theorem exchange (a z : Label) (x y : H.E) (t : ℝ) :
    ⟪A.W (-(t • a)) x,A.W z y⟫_ℂ =
      Complex.exp ((t:ℂ) * (2*(G a z - G z a))) * ⟪A.W (-z) x,A.W (t • a) y⟫_ℂ := by
  rw [law.shift_left,law.shift_left,law.product,law.product,inner_smul_right,inner_smul_right,
    add_comm z,← mul_assoc,twist,twist,← Complex.exp_add]
  congr 2
  simp only [map_smul,LinearMap.smul_apply,Complex.real_smul]
  ring

theorem left_derivative (hx : Graph (A.X a) x u) (y : H.E) :
    HasDerivAt (fun t : ℝ => ⟪A.W (-(t • a)) x,y⟫_ℂ) (Complex.I * ⟪u,y⟫_ℂ) 0 := by
  have ht := (law.field a x u hx).scomp_of_eq (0:ℝ) ((hasDerivAt_id (0:ℝ)).neg) (by simp)
  have hn (s : ℝ) : (-s) • a = -(s • a) := neg_smul s a
  simpa only [Function.comp_def,Pi.neg_apply,id_eq,hn,neg_smul,one_smul,inner_zero_right,
    zero_add,inner_neg_left,inner_smul_left,Complex.conj_I,neg_mul,neg_neg] using
    ht.inner ℂ (hasDerivAt_const 0 y)

theorem weak_shift (hx : Graph (A.X a) x u) (hy : Graph (A.X a) y v) (z : Label) :
    Complex.I * ⟪u,A.W z y⟫_ℂ =
      2 * (G a z - G z a) * ⟪x,A.W z y⟫_ℂ + Complex.I * ⟪x,A.W z v⟫_ℂ := by
  have ht : HasDerivAt (fun t : ℝ => Complex.exp ((t:ℂ) * (2*(G a z - G z a))))
      (2*(G a z - G z a)) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).ofReal_comp.mul_const (2*(G a z - G z a))).cexp
  have hd := (hasDerivAt_const (0:ℝ) (A.W (-z) x)).inner ℂ (law.field a _ _ hy)
  have hl := law.left_derivative hx (A.W z y)
  simp_rw [law.exchange] at hl
  simpa only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,inner_zero_left,add_zero,
    zero_smul,law.null,inner_smul_right,law.shift_left,map_smul] using hl.unique (ht.mul hd)

theorem along (hy : Graph (A.X a) y v) (x : H.E) (t : ℝ) :
    HasDerivAt (fun s : ℝ => ⟪x,A.W (s • a) y⟫_ℂ)
      (Complex.I * ⟪x,A.W (t • a) v⟫_ℂ) t := by
  have he (s : ℝ) : ⟪A.W (-(t • a)) x,A.W (s • a) y⟫_ℂ =
      ⟪x,A.W ((t+s) • a) y⟫_ℂ := by
    rw [law.shift_left,law.product,twist,add_smul]
    simp only [map_smul,LinearMap.smul_apply]
    rw [smul_comm,sub_self,Complex.exp_zero,one_smul]
  have hd := (hasDerivAt_const (0:ℝ) (A.W (-(t • a)) x)).inner ℂ (law.field a _ _ hy)
  simp only [he,inner_zero_left,add_zero,inner_smul_right,law.shift_left,map_smul] at hd
  rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
  simpa only [zero_add,add_zero] using hd

end WeylLaw
end QG.Approximation
