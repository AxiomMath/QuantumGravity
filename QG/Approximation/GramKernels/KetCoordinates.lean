import QG.Approximation.GramKernels.SiteVacuum
import QG.Approximation.GramKernels.AxisCreation

/-! Recursion for every occupation coefficient of a translated vacuum, directly from the full oscillator relations. -/

noncomputable section
open Set Filter
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator


variable {H : Hilbert} {h : ℝ} {g s n : ℕ} {A : Snapshot H} {G : FormPair}
    {x y u v : H.E} {a b z : Label}

variable (hh : 0 < h) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))

def ket (z : Label) := disp hh B U z (occupationBasis hh U 0)

def projectionCoeff (z : Label) (m : Occupation (g+s)) :=
  (occupationBasis hh U).repr (ket hh B U z) m

def waveSlot (B : Resolution g s) (z : Label) (i : Fin (g+s)) :=
  (B.project z.1 i : ℂ) + Complex.I * ↑(B.project z.2 i)

def normalization (h : ℝ) (m : Occupation n) (i : Fin n) :=
  2 * (scale h:ℂ) * ↑(Real.sqrt (m i+1))

include hh in
theorem normalization_ne (m : Occupation n) (i : Fin n) :
    normalization h m i ≠ 0 := by
  unfold normalization
  exact mul_ne_zero (mul_ne_zero two_ne_zero (scale_ne hh))
    (Complex.ofReal_ne_zero.mpr (by positivity))

theorem normalization_conj (m : Occupation n) (i : Fin n) :
    conj (normalization h m i) = normalization h m i := by simp [normalization,map_ofNat]

theorem projection_zero (z : Label) :
    projectionCoeff hh B U z 0 = Complex.exp (siteForm h B z z) := by
  rw [projectionCoeff,ket,HilbertBasis.repr_apply_apply]
  have he := site_vacuum hh B U z
  rw [inner_self_eq_norm_sq_to_K,(occupationBasis hh U).orthonormal.1] at he
  simpa only [finiteCut,one_pow,RCLike.ofReal_one,mul_one] using he

theorem projection_step (z : Label) (m : Occupation (g+s)) (i : Fin (g+s)) :
    normalization h m i * projectionCoeff hh B U z (m+step i) =
      waveSlot B z i * projectionCoeff hh B U z m := by
  obtain ⟨x,y,hx,hy,he⟩ := raise_graph hh B U m i
  obtain ⟨r,hr,hr'⟩ := vacuum_graph hh B U (axisKick B i)
  have hs := rotate_shift hh B U hx hy hr hr' z
  have he' := congrArg (fun p => ⟪p,ket hh B U z⟫_ℂ) he
  change ⟪(h:ℂ) • (x - Complex.I • y),_⟫_ℂ =
    ⟪normalization h m i • occupationBasis hh U (m+step i),_⟫_ℂ at he'
  rw [inner_smul_left,Complex.conj_ofReal,inner_sub_left,inner_smul_left,Complex.conj_I,
    neg_mul,sub_neg_eq_add,inner_smul_left,normalization_conj] at he'
  rw [(axis_skew B i z).1,(axis_skew B i z).2,Complex.ofReal_neg,Complex.ofReal_neg,
    mul_neg,← neg_add,neg_neg] at hs
  rw [projectionCoeff,projectionCoeff,HilbertBasis.repr_apply_apply,HilbertBasis.repr_apply_apply,
    ← he']
  exact hs

end QG.Approximation
