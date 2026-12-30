import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Prod

/-! Adjointness on the same measured fibre, with the base coordinates
left fixed. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

variable {B X Y : Type*} [MeasurableSpace B] [MeasurableSpace X] [MeasurableSpace Y]
variable {σ : Measure B} {μ : Measure X} {ν : Measure Y} [SFinite σ] [SFinite μ] [SFinite ν]

private theorem trialMemLp_section {A : Type*} [MeasurableSpace A]
    {ρ : Measure A} [SFinite ρ] {u : B × A → ℂ} (hu : MemLp u 2 (σ.prod ρ)) :
    ∀ᵐ b ∂σ, MemLp (fun x => u (b,x)) 2 ρ := by
  have hi := (memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu
  filter_upwards [hu.aestronglyMeasurable.prodMk_left, hi.prod_right_ae] with b hm hb
  exact (memLp_two_iff_integrable_sq_norm hm).mpr hb

omit [SFinite ν] in
private theorem trialFibrePair_integrable {u : X → ℂ} {v : Y → ℂ} {K : Y × X → ℂ}
    (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) (hK : MemLp K 2 (ν.prod μ)) :
    Integrable (fun z => conj (v z.1) * K z * u z.2) (ν.prod μ) := by
  have ha := (Complex.continuous_conj.comp_aestronglyMeasurable
    hv.aestronglyMeasurable.comp_fst).mul hu.aestronglyMeasurable.comp_snd
  have hp : MemLp (fun z : Y × X => conj (v z.1) * u z.2) 2 (ν.prod μ) := by
    apply (memLp_two_iff_integrable_sq_norm ha).mpr
    simpa only [Pi.mul_apply, norm_mul, Complex.norm_conj, mul_pow] using
      ((memLp_two_iff_integrable_sq_norm hv.aestronglyMeasurable).mp hv).mul_prod
        ((memLp_two_iff_integrable_sq_norm hu.aestronglyMeasurable).mp hu)
  apply (hK.integrable_mul hp).congr
  exact Eventually.of_forall fun z => by
    change K z * (conj (v z.1) * u z.2) = conj (v z.1) * K z * u z.2
    rw [← mul_assoc, mul_comm (K z)]

private theorem trialFibre_inner_aux
    (u u' : X → ℂ) (v v' : Y → ℂ) (K : Y × X → ℂ)
    (hu : MemLp u 2 μ) (hv : MemLp v 2 ν) (hK : MemLp K 2 (ν.prod μ))
    (ht : v' =ᵐ[ν] fun y => ∫ x, K (y,x) * u x ∂μ)
    (hs : u' =ᵐ[μ] fun x => ∫ y, conj (K (y,x)) * v y ∂ν) :
    (∫ x, ⟪u' x,u x⟫_ℂ ∂μ) = ∫ y, ⟪v y,v' y⟫_ℂ ∂ν := by
  let F (z : Y × X) := conj (v z.1) * K z * u z.2
  have hF : Integrable F (ν.prod μ) := trialFibrePair_integrable hu hv hK
  have hleft : (∫ x, ⟪u' x,u x⟫_ℂ ∂μ) = ∫ x, ∫ y, F (y,x) ∂ν ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    rw [RCLike.inner_apply', hx, ← integral_conj, ← integral_mul_const]
    apply integral_congr_ae
    exact Eventually.of_forall fun y => by
      simp only [F, map_mul, Complex.conj_conj, mul_comm (K (y,x))]
  have hright : (∫ y, ⟪v y,v' y⟫_ℂ ∂ν) = ∫ y, ∫ x, F (y,x) ∂μ ∂ν := by
    apply integral_congr_ae
    filter_upwards [ht] with y hy
    rw [RCLike.inner_apply', hy, ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x => (mul_assoc _ _ _).symm)
  exact hleft.trans ((integral_integral_swap hF).symm.trans hright.symm)

set_option maxHeartbeats 700000 in
/-- Inner products of a measured row and the row with its conjugate
transpose. Square integrability is needed on each fibre with respect to
the two Cartesian measures. -/
theorem trialFibre_inner {K : B → Y × X → ℂ}
    {u u' : Lp ℂ 2 (σ.prod μ)} {v v' : Lp ℂ 2 (σ.prod ν)}
    (hK : ∀ᵐ b ∂σ, MemLp (K b) 2 (ν.prod μ))
    (hv' : (v' : B × Y → ℂ) =ᵐ[σ.prod ν]
      fun z => ∫ x, K z.1 (z.2,x) * u (z.1,x) ∂μ)
    (hu' : (u' : B × X → ℂ) =ᵐ[σ.prod μ]
      fun z => ∫ y, conj (K z.1 (y,z.2)) * v (z.1,y) ∂ν) :
    ⟪u',u⟫_ℂ = ⟪v,v'⟫_ℂ := by
  change (∫ z : B × X, ⟪u' z,u z⟫_ℂ ∂σ.prod μ) =
    ∫ z : B × Y, ⟪v z,v' z⟫_ℂ ∂σ.prod ν
  have hi := integral_prod (fun z : B × X => ⟪u' z,u z⟫_ℂ)
    (L2.integrable_inner (𝕜 := ℂ) u' u)
  have hj := integral_prod (fun z : B × Y => ⟪v z,v' z⟫_ℂ)
    (L2.integrable_inner (𝕜 := ℂ) v v')
  refine hi.trans (Eq.trans ?_ hj.symm)
  apply integral_congr_ae
  have hu := trialMemLp_section (σ := σ) (ρ := μ) (Lp.memLp u)
  have hv := trialMemLp_section (σ := σ) (ρ := ν) (Lp.memLp v)
  have ht := ae_ae_of_ae_prod hv'
  have hs := ae_ae_of_ae_prod hu'
  filter_upwards [hu, hv, hK, ht, hs] with b hu hv hb ht hs
  exact trialFibre_inner_aux (fun x => u (b,x)) (fun x => u' (b,x))
    (fun y => v (b,y)) (fun y => v' (b,y)) (K b) hu hv hb ht hs

end QG.Scalar.Scattering
