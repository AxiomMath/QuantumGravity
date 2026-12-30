import QG.Geometry.Constraints.Tangent

/-! Normalized Taylor coefficients of real scalar germs at zero. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Geometry

def rayCoeff (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  iteratedDeriv n f 0 / (n.factorial : ℝ)

theorem rayCoeff_zero (f : ℝ → ℝ) : rayCoeff 0 f = f 0 := by
  simp [rayCoeff]

theorem rayCoeff_one (f : ℝ → ℝ) : rayCoeff 1 f = deriv f 0 := by
  simp [rayCoeff]

variable {f g : ℝ → ℝ}

theorem rayCoeff_add (n : ℕ) (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff n (fun t => f t + g t) = rayCoeff n f + rayCoeff n g := by
  simp only [rayCoeff, iteratedDeriv_fun_add ha.contDiffAt hb.contDiffAt, add_div]

theorem rayCoeff_sub (n : ℕ) (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff n (fun t => f t - g t) = rayCoeff n f - rayCoeff n g := by
  simp only [rayCoeff, iteratedDeriv_fun_sub ha.contDiffAt hb.contDiffAt, sub_div]

theorem rayCoeff_mul (n : ℕ) (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff n (fun t => f t * g t) =
      ∑ i ∈ Finset.range (n + 1), rayCoeff i f * rayCoeff (n - i) g := by
  unfold rayCoeff
  rw [iteratedDeriv_fun_mul ha.contDiffAt hb.contDiffAt, Finset.sum_div]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hn : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast n.factorial_ne_zero
  have h₁ : (i.factorial : ℝ) ≠ 0 := by exact_mod_cast i.factorial_ne_zero
  have h₂ : ((n - i).factorial : ℝ) ≠ 0 := by exact_mod_cast (n - i).factorial_ne_zero
  have hchoose : (n.choose i : ℝ) = n.factorial / ((i.factorial : ℝ) * (n - i).factorial) := by
    apply (eq_div_iff (mul_ne_zero h₁ h₂)).2
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  rw [hchoose]
  field_simp [hn, h₁, h₂]

theorem rayCoeff_sum {ι : Type*} {F : ι → ℝ → ℝ} (n : ℕ) (s : Finset ι)
    (h : ∀ i ∈ s, AnalyticAt ℝ (F i) 0) :
    rayCoeff n (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, rayCoeff n (F i) := by
  unfold rayCoeff
  rw [iteratedDeriv_fun_sum (fun i hi => (h i hi).contDiffAt), Finset.sum_div]

theorem rayCoeff_scale (n : ℕ) (r : ℝ) (f : ℝ → ℝ) :
    rayCoeff n (fun t => r * f t) = r * rayCoeff n f := by
  simp only [rayCoeff, iteratedDeriv_const_mul_field, mul_div_assoc]

theorem rayCoeff_div (n : ℕ) (f : ℝ → ℝ) (r : ℝ) :
    rayCoeff n (fun t => f t / r) = rayCoeff n f / r := by
  unfold rayCoeff
  rw [iteratedDeriv_div_const]
  ring

theorem rayCoeff_const (n : ℕ) (r : ℝ) :
    rayCoeff n (fun _ => r) = if n = 0 then r else 0 := by
  cases n <;> simp [rayCoeff, iteratedDeriv_const]

theorem rayCoeff_id (n : ℕ) : rayCoeff n (fun t => t) = if n = 1 then 1 else 0 := by
  unfold rayCoeff
  rw [iteratedDeriv_fun_id_zero]
  split <;> simp_all

theorem rayCoeff_congr (n : ℕ) (h : f =ᶠ[𝓝 0] g) : rayCoeff n f = rayCoeff n g := by
  unfold rayCoeff
  rw [h.iteratedDeriv_eq n]

theorem rayCoeff_reparam (n : ℕ) (r : ℝ) (ha : AnalyticAt ℝ f 0) :
    rayCoeff n (fun t => f (t * r)) = r ^ n * rayCoeff n f := by
  unfold rayCoeff
  change iteratedDeriv n (fun t : ℝ => f (t • r)) 0 / _ = _
  rw [iteratedDeriv_ray ha r n, iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_div_assoc]

theorem rayCoeff_mul_two (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff 2 (fun t => f t * g t) =
      f 0 * rayCoeff 2 g + rayCoeff 1 f * rayCoeff 1 g + rayCoeff 2 f * g 0 := by
  rw [rayCoeff_mul 2 ha hb]
  norm_num [Finset.sum_range_succ, rayCoeff_zero]

theorem rayCoeff_mul_three (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff 3 (fun t => f t * g t) =
      f 0 * rayCoeff 3 g + rayCoeff 1 f * rayCoeff 2 g + rayCoeff 2 f * rayCoeff 1 g +
        rayCoeff 3 f * g 0 := by
  rw [rayCoeff_mul 3 ha hb]
  norm_num [Finset.sum_range_succ, rayCoeff_zero]

theorem rayCoeff_mul_four (ha : AnalyticAt ℝ f 0) (hb : AnalyticAt ℝ g 0) :
    rayCoeff 4 (fun t => f t * g t) =
      f 0 * rayCoeff 4 g + rayCoeff 1 f * rayCoeff 3 g + rayCoeff 2 f * rayCoeff 2 g +
        rayCoeff 3 f * rayCoeff 1 g + rayCoeff 4 f * g 0 := by
  rw [rayCoeff_mul 4 ha hb]
  norm_num [Finset.sum_range_succ, rayCoeff_zero]

end QG.Geometry
