import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingGerm
import Mathlib.Analysis.SpecificLimits.Basic

/-! A decaying field with zero Cartesian Hessian vanishes along an exterior half-ray. -/

noncomputable section

open Filter Set QG.ScalarModel
open QG.Scalar.Geometry.ADM (d4_smooth_at)
open QG.Scalar.Geometry.Gauge (linear_expansion d4_sum d4_mul)
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1300000

private theorem seedKillingVacuum_affine_ray_zero {a : ℝ} {f G : ℝ → ℝ}
    (hF : ∀ r > a, HasDerivAt f (G r) r) (hG : ∀ r > a, HasDerivAt G 0 r)
    (hDecay : Tendsto f atTop (𝓝 0)) : ∀ r > a, f r = 0 := by
  obtain ⟨m,hm⟩ := (isOpen_Ioi (a := a)).exists_is_const_of_deriv_eq_zero
    (convex_Ioi a).isPreconnected
    (fun r hr => (hG r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hG r hr).deriv)
  obtain ⟨b,hb⟩ := (isOpen_Ioi (a := a)).exists_eq_add_of_deriv_eq
    (convex_Ioi a).isPreconnected (f := f) (g := fun r => m*r)
    (fun r hr => (hF r hr).differentiableAt.differentiableWithinAt)
    (fun r _ => ((hasDerivAt_id' r).const_mul m).differentiableAt.differentiableWithinAt)
    (fun r hr => by rw [(hF r hr).deriv, ((hasDerivAt_id' r).const_mul m).deriv, mul_one, hm r hr])
  have hDiv := hDecay.mul (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹) atTop (𝓝 0))
  have hbDiv : Tendsto (fun r : ℝ => m + b*r⁻¹) atTop (𝓝 m) := by
    simpa only [mul_zero,add_zero] using
      (tendsto_const_nhds (x := m)).add ((tendsto_inv_atTop_zero : Tendsto (fun r : ℝ => r⁻¹)
        atTop (𝓝 0)).const_mul b)
  have hEq : (fun r : ℝ => f r * r⁻¹) =ᶠ[atTop] fun r => m+b*r⁻¹ := by
    filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (0:ℝ)] with r hr hr₀
    rw [hb hr, add_mul, mul_assoc, mul_inv_cancel₀ hr₀.ne', mul_one]
  have hm₀ : m = 0 := tendsto_nhds_unique hbDiv (by simpa only [zero_mul] using hDiv.congr' hEq)
  have hb₀ : b = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := b))
    (hDecay.congr' ((eventually_gt_atTop a).mono fun r hr => by simpa only [hm₀,zero_mul,zero_add] using hb hr))
  intro r hr
  simpa only [hm₀,hb₀,zero_mul,zero_add] using hb (show r ∈ Ioi a from hr)

private theorem seedKillingVacuum_ray_deriv {f : Function4} {n : Space3} {r : ℝ}
    (hF : DifferentiableAt ℝ f (0,r • n)) :
    HasDerivAt (fun t : ℝ => f (0,t • n))
      (∑ i, at4 ((0,n) : Four) i * d4 f i (0,r • n)) r := by
  have hLine : HasDerivAt (fun t : ℝ => ((0,t • n) : Four)) (0,n) r := by
    simpa only [one_smul] using (hasDerivAt_const r (0:ℝ)).prodMk
      ((hasDerivAt_id' r).smul_const n)
  have h := hF.hasFDerivAt.comp_hasDerivAt r hLine
  rw [linear_expansion] at h
  simpa only [Function.comp_def, smul_eq_mul, d4] using h

theorem seedKillingVacuum_scalar_ray_zero {a : ℝ} {f : Function4} {n : Space3}
    (hF : ∀ r > a, ContDiffAt ℝ 2 f (0,r • n))
    (hD : ∀ r > a, ∀ i j, d4 (d4 f i) j (0,r • n) = 0)
    (hDecay : Tendsto (fun r : ℝ => f (0,r • n)) atTop (𝓝 0)) :
    ∀ r > a, f (0,r • n) = 0 := by
  let L (i : Index) := at4 ((0,n) : Four) i
  let F₁ (p : Four) := ∑ i, L i * d4 f i p
  apply seedKillingVacuum_affine_ray_zero (G := fun r => F₁ (0,r • n)) ?_ ?_ hDecay
  · intro r hr
    exact seedKillingVacuum_ray_deriv ((hF r hr).differentiableAt (by norm_num))
  · intro r hr
    have h1 (i : Index) := (d4_smooth_at (hF r hr) i).differentiableAt_one
    have hSmooth : ContDiffAt ℝ 1 F₁ (0,r • n) :=
      ContDiffAt.sum fun i _ => contDiffAt_const.mul (d4_smooth_at (hF r hr) i)
    have hSecond (k : Index) : d4 F₁ k (0,r • n) = 0 := by
      unfold F₁
      rw [d4_sum Finset.univ (f := fun i q => L i * d4 f i q) (fun i _ => (h1 i).const_mul (L i))]
      have hTerm (i : Index) : d4 (fun q => L i * d4 f i q) k (0,r • n) = 0 := by
        rw [d4_mul (differentiableAt_const _) (h1 i), hD r hr i k]
        simp [d4]
      simp only [hTerm,Finset.sum_const_zero]
    simpa only [hSecond,mul_zero,Finset.sum_const_zero] using
      seedKillingVacuum_ray_deriv hSmooth.differentiableAt_one

end QG.Scalar.Measurements.Stations
