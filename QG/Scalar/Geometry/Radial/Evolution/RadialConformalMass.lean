import QG.Scalar.Geometry.Radial.Evolution.RadialConformalTail

/-! Physical energy bounds for the ADM coefficient in the exterior radial estimate. -/

noncomputable section

open MeasureTheory Set
open scoped ENNReal Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.FractionSymbol
open QG.ScalarModel.BH (units)

open private radial_value_bounds from QG.Scalar.Geometry.Radial.Evolution.RadialOuterSphere
open private regularSolve_laplacian_nonpos from QG.Scalar.Geometry.Radial.Evolution.RadialConformalTail
open private toLp_norm_sq from QG.Scalar.Geometry.Dirichlet.Plancherel

/-- The regular radial solution has a global unit lower conformal bound
in the physical coordinates. -/
theorem regularSolve_conformal_ge_one {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) (x : Space3) : 1 ≤ ψ ‖x‖ := by
  have hsign := regularSolve_laplacian_nonpos hs
  obtain ⟨_, _, _, hreg, hint, he, _, _⟩ := hs
  let K := {x : Space3 | 1 ≤ ψ ‖x‖}
  have hK : IsClosed K := isClosed_le continuous_const (hreg 0).continuous
  have hsub : ({0} : Set Space3)ᶜ ⊆ K := by
    intro y hy
    have hne : y ≠ 0 := by simpa using hy
    exact (radial_value_bounds (hreg 2) hint hsign he
      (norm_pos_iff.mpr hne)).1
  have hclosure := hK.closure_subset_iff.mpr hsub
  have hdense : Dense (({0} : Set Space3)ᶜ) := dense_compl_singleton 0
  rw [hdense.closure_eq] at hclosure
  exact hclosure (mem_univ x)

private theorem radial_integral_sq_eq_lpNorm {f : Function3} (hf : MemLp f 2 volume) :
    ∫ x, f x ^ 2 = lpNorm f 2 volume ^ 2 := by
  simpa only [Lp.norm_toLp, toReal_eLpNorm, Real.norm_eq_abs, sq_abs] using (toLp_norm_sq hf).symm

/-- The physical scalar and momentum L² rates bound the ADM mass from
above. The `ψ^8` momentum rescaling cancels the negative seventh power
in the constraint, giving linear dependence on the conformal cap. -/
theorem regularSolve_adm_upper_of_physical_rates {q : Amp} {a : Aux} {ψ : ℝ → ℝ}
    (hs : regularSolve q a ψ) {U : ℝ} (hu : ∀ x : Space3, ψ ‖x‖ ≤ U)
    (hP : ∀ i j : Axis, MemLp (fun x => spatialMomentum units (toEnergy units q) a x i j) 2 volume) :
    let y := toEnergy units q
    let p := spatialMomentum units y a
    mass ψ ≤ U / 2 * (∑ i, lpNorm (partialD (position y sc) i) 2 volume ^ 2) +
      1 / 2 * lpNorm (velocity y sc) 2 volume ^ 2 +
      16 * Real.pi * U * ∑ i, ∑ j, lpNorm (fun x => p x i j) 2 volume ^ 2 := by
  intro y P
  let u (x : Space3) := ψ ‖x‖
  let f (i : Axis) := partialD (position y sc) i
  let p := velocity y sc
  let F (x : Space3) := ∑ i, f i x ^ 2
  let D (x : Space3) := dot3 (P x) (P x)
  have huone := regularSolve_conformal_ge_one hs
  obtain ⟨hy, _, hEq, _, hint, _, _, _⟩ := hs
  have hf (i : Axis) : MemLp (f i) 2 volume :=
    (positionDerivative_l2_xNorm_two [i] (by simp) (by simp) hy sc).1
  have hp : MemLp p 2 volume := (velocityDerivative_l2_xNorm_two [] (by simp) hy sc).1
  have hsq {f : Function3} (hf : MemLp f 2 volume) : Integrable (fun x => f x ^ 2) :=
    (memLp_two_iff_integrable_sq hf.aestronglyMeasurable).mp hf
  have hF : Integrable F := integrable_finsetSum _ fun i _ => hsq (hf i)
  have hD (x : Space3) : D x = ∑ i, ∑ j, P x i j ^ 2 := by simp [D, dot3, pow_two]
  have hDi : Integrable D := by
    rw [show D = (fun x => ∑ i, ∑ j, P x i j ^ 2) from funext hD]
    exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hsq (hP i j)
  have hPscale (x : Space3) : dot3 (u x ^ 4 • P x) (u x ^ 4 • P x) = u x ^ 8 * D x := by
    simp only [D, dot3, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    congr 1
    funext i
    congr 1
    funext j
    ring
  have hmul (x : Space3) :
      -grad2 u x ≤ (Real.pi * U) * F x + Real.pi * p x ^ 2 + (32 * Real.pi ^ 2 * U) * D x := by
    have hu₁ : 1 ≤ u x := huone x
    have hu₀ : 0 < u x := zero_lt_one.trans_le hu₁
    have he : -grad2 u x = Real.pi * F x * u x +
        (Real.pi * p x ^ 2 + 32 * Real.pi ^ 2 * dot3 (u x ^ 4 • P x) (u x ^ 4 • P x)) *
          u x ^ (-7 : ℤ) := (hEq x).2.2.2.2
    rw [hPscale] at he
    have hcancel : u x ^ 8 * u x ^ (-7 : ℤ) = u x := by
      rw [← zpow_natCast (u x) 8, ← zpow_add₀ hu₀.ne']
      norm_num
    have hinv : u x ^ (-7 : ℤ) ≤ 1 := by
      rw [zpow_neg]
      apply inv_le_one_of_one_le₀
      exact one_le_zpow₀ hu₁ (by norm_num)
    have hD₀ : 0 ≤ D x := by
      rw [hD]
      exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hF₀ : 0 ≤ F x := Finset.sum_nonneg fun _ _ => sq_nonneg _
    calc
      -grad2 u x = Real.pi * F x * u x + (Real.pi * p x ^ 2) * u x ^ (-7 : ℤ) +
          (32 * Real.pi ^ 2 * D x) * u x := by
        calc
          _ = Real.pi * F x * u x + (Real.pi * p x ^ 2) * u x ^ (-7 : ℤ) +
              (32 * Real.pi ^ 2 * D x) * (u x ^ 8 * u x ^ (-7 : ℤ)) := by rw [he]; ring
          _ = _ := by rw [hcancel]
      _ ≤ Real.pi * F x * U + (Real.pi * p x ^ 2) * 1 + (32 * Real.pi ^ 2 * D x) * U :=
        add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hu x) (by positivity))
          (mul_le_mul_of_nonneg_left hinv (by positivity)))
          (mul_le_mul_of_nonneg_left (hu x) (by positivity))
      _ = _ := by ring
  have h₁ := hF.const_mul (Real.pi * U)
  have h₂ := (hsq hp).const_mul Real.pi
  have h₃ := hDi.const_mul (32 * Real.pi ^ 2 * U)
  have hInt := integral_mono_ae hint.neg ((h₁.add h₂).add h₃) (Filter.Eventually.of_forall hmul)
  change (∫ x, -grad2 u x) ≤
    ∫ x, (Real.pi * U * F x + Real.pi * p x ^ 2) + 32 * Real.pi ^ 2 * U * D x at hInt
  have h₁₂ : Integrable (fun x => Real.pi * U * F x + Real.pi * p x ^ 2) := h₁.add h₂
  rw [integral_add h₁₂ h₃, integral_add h₁ h₂] at hInt
  simp only [integral_neg, integral_const_mul] at hInt
  have hFI : ∫ x, F x = ∑ i, lpNorm (f i) 2 volume ^ 2 := by
    change (∫ x, ∑ i, f i x ^ 2) = _
    rw [integral_finsetSum _ (fun i _ => hsq (hf i))]
    exact Finset.sum_congr rfl fun i _ => radial_integral_sq_eq_lpNorm (hf i)
  have hDI : ∫ x, D x = ∑ i, ∑ j, lpNorm (fun x => P x i j) 2 volume ^ 2 := by
    simp_rw [hD]
    rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hsq (hP i j))]
    apply Finset.sum_congr rfl
    intro i _
    rw [integral_finsetSum _ (fun j _ => hsq (hP i j))]
    exact Finset.sum_congr rfl fun j _ => radial_integral_sq_eq_lpNorm (hP i j)
  rw [hFI, hDI, radial_integral_sq_eq_lpNorm hp] at hInt
  unfold mass
  change -(∫ x, grad2 u x) / (2 * Real.pi) ≤ _
  apply (div_le_iff₀ (show 0 < 2 * Real.pi by positivity)).2
  exact hInt.trans_eq (by ring)

end QG.Scalar.Geometry
