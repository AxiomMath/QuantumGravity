import QG.Scalar.Fields.Transfers.MovingDistinguishedFactor
import QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy

/-! The bounded translated contraction between the two physical
product Hilbert spaces. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel
open private movingDistinguished_toLp_normSq from QG.Scalar.Fields.Transfers.MovingDistinguishedEnergy

variable {A B X : Type*} [MeasurableSpace A] [MeasurableSpace B] [MeasurableSpace X]

theorem movingDistinguishedTransfer_add (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ} {u v : B × (Space3 × X) → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod ((volume : Measure Space3).prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν))
    (hu : MemLp u 2 (ν.prod ((volume : Measure Space3).prod ρ))) (hv : MemLp v 2 (ν.prod ((volume : Measure Space3).prod ρ)))
    (hMajor : ∀ᵐ p ∂(μ.prod ((volume : Measure Space3).prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    movingDistinguishedTransfer ν q K (u+v) =ᵐ[μ.prod ((volume : Measure Space3).prod ρ)]
      movingDistinguishedTransfer ν q K u + movingDistinguishedTransfer ν q K v := by
  filter_upwards [movingDistinguished_transfer_integrable μ ν ρ hq hK hD hu hMajor,
    movingDistinguished_transfer_integrable μ ν ρ hq hK hD hv hMajor] with p hp hq'
  simp only [movingDistinguishedTransfer,Pi.add_apply,mul_add,integral_add hp hq']

omit [MeasurableSpace A] [MeasurableSpace X] in
theorem movingDistinguishedTransfer_smul (ν : Measure B)
    (q : A × B → Space3) (K : (A × (Space3 × X)) × B → ℂ)
    (c : ℂ) (v : B × (Space3 × X) → ℂ) :
    movingDistinguishedTransfer ν q K (c • v) = c • movingDistinguishedTransfer ν q K v := by
  funext p
  simp only [movingDistinguishedTransfer,Pi.smul_apply,smul_eq_mul,mul_left_comm (K (p,_)) c,
    integral_const_mul]

set_option maxHeartbeats 1000000 in
/-- Realize the midpoint transfer as an actual bounded operator between
the two labelled Cartesian spaces. On vectors it agrees a.e. with the
original integral kernel including the exact hard shift. -/
theorem movingDistinguished_transfer_operator (μ : Measure A) (ν : Measure B) (ρ : Measure X)
    [SigmaFinite μ] [SigmaFinite ν] [SigmaFinite ρ]
    {q : A × B → Space3} (hq : Measurable q)
    {K : (A × (Space3 × X)) × B → ℂ} {D : A × B → ℂ}
    (hK : AEStronglyMeasurable K ((μ.prod ((volume : Measure Space3).prod ρ)).prod ν))
    (hD : MemLp D 2 (μ.prod ν))
    (hMajor : ∀ᵐ p ∂(μ.prod ((volume : Measure Space3).prod ρ)).prod ν, ‖K p‖ ≤ ‖D (p.1.1,p.2)‖) :
    ∃ T : Lp ℂ 2 (ν.prod ((volume : Measure Space3).prod ρ)) →L[ℂ] Lp ℂ 2 (μ.prod ((volume : Measure Space3).prod ρ)),
      ‖T‖ ≤ Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν) ∧
      ∀ v, (T v : A × (Space3 × X) → ℂ) =ᵐ[μ.prod ((volume : Measure Space3).prod ρ)]
        movingDistinguishedTransfer ν q K v := by
  let E := Lp ℂ 2 (ν.prod ((volume : Measure Space3).prod ρ))
  let F := Lp ℂ 2 (μ.prod ((volume : Measure Space3).prod ρ))
  let C := Real.sqrt (∫ p, ‖D p‖^2 ∂μ.prod ν)
  let f (v : E) := movingDistinguishedTransfer ν q K v
  let h (v : E) : MemLp (f v) 2 (μ.prod ((volume : Measure Space3).prod ρ)) :=
    (movingDistinguished_transfer_bound μ ν ρ hq hK hD (Lp.memLp v) hMajor).1
  let T (v : E) : F := (h v).toLp (f v)
  have hT (v : E) : (T v : A × (Space3 × X) → ℂ) =ᵐ[μ.prod ((volume : Measure Space3).prod ρ)] f v :=
    (h v).coeFn_toLp
  have hNorm (v : E) : ‖T v‖ ≤ C * ‖v‖ := by
    have h₀ := (movingDistinguished_transfer_bound μ ν ρ hq hK hD (Lp.memLp v) hMajor).2
    have h₁ : (∫ p, ‖v p‖^2 ∂ν.prod ((volume : Measure Space3).prod ρ)) = ‖v‖^2 := by
      rw [← movingDistinguished_toLp_normSq (Lp.memLp v),Lp.toLp_coeFn]
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [movingDistinguished_toLp_normSq (h v),mul_pow,Real.sq_sqrt
      (integral_nonneg fun _ => sq_nonneg _),← h₁]
    exact h₀
  let A₀ : E →ₗ[ℂ] F :=
    { toFun := T
      map_add' := by
        intro u v
        apply Lp.ext
        have hV := movingDistinguishedTransfer_congr μ ν ρ hq K (Lp.coeFn_add u v)
        have hAdd := movingDistinguishedTransfer_add μ ν ρ hq hK hD (Lp.memLp u) (Lp.memLp v) hMajor
        filter_upwards [hT (u+v),hT u,hT v,hV,hAdd,Lp.coeFn_add (T u) (T v)] with p h₁ h₂ h₃ h₄ h₅ h₆
        exact h₁.trans (h₄.trans (h₅.trans ((congrArg₂ (·+·) h₂ h₃).symm.trans h₆.symm)))
      map_smul' := by
        intro c v
        apply Lp.ext
        have hV := movingDistinguishedTransfer_congr μ ν ρ hq K (Lp.coeFn_smul c v)
        filter_upwards [hT (c • v),hT v,hV,Lp.coeFn_smul c (T v)] with p h₁ h₂ h₃ h₄
        simp only [RingHom.id_apply]
        exact h₁.trans (h₃.trans (by
          rw [movingDistinguishedTransfer_smul,Pi.smul_apply,h₄,Pi.smul_apply,h₂])) }
  let B₀ := A₀.mkContinuous C hNorm
  exact ⟨B₀,B₀.opNorm_le_bound (Real.sqrt_nonneg _) hNorm,hT⟩

end QG.Scalar.Fields
