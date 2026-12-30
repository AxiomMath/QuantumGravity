import QG.Geometry.Hamiltonian.ProjectedForce
import QG.Geometry.Hamiltonian.CubicAdjoint

/-! Differentiating a homogeneous Taylor coefficient agrees with taking
the previous coefficient of the directional derivative. -/

noncomputable section
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private theorem snoc_swap (u v : E) (n : ℕ) (i : Fin (n+1)) :
    (Fin.snoc (fun _ : Fin n => v) u : Fin (n+1) → E) ∘ Equiv.swap (Fin.last n) i =
      Function.update (fun _ => v) i u := by
  funext j
  by_cases h : j = i
  · subst j
    simp
  rw [Function.comp_apply, Function.update_of_ne h]
  have hn : Equiv.swap (Fin.last n) i j ≠ Fin.last n := by
    have he := (Equiv.swap (Fin.last n) i).injective.ne h
    rwa [Equiv.swap_apply_right] at he
  obtain ⟨k, hk⟩ := Fin.exists_castSucc_eq.mpr hn
  rw [← hk, Fin.snoc_castSucc]

theorem rayCoeff_variation {F : E → ℝ} (ha : AnalyticAt ℝ F 0) (n : ℕ) (u v : E) :
    HasDerivAt (fun t : ℝ => rayCoeff (n+1) (fun r : ℝ => F (r • (v + t • u))))
      (-rayCoeff n (forceRay F u v)) 0 := by
  let M := iteratedFDeriv ℝ (n+1) F 0
  let x : Fin (n+1) → E := fun _ => v
  let y : Fin (n+1) → E := fun _ => u
  have he : M.linearDeriv x y =
      ((n+1 : ℕ) : ℝ) * M (Fin.snoc (fun _ : Fin n => v) u) := by
    have h (i : Fin (n+1)) : M (Function.update x i (y i)) =
        M (Fin.snoc (fun _ : Fin n => v) u) := by
      rw [show Function.update x i (y i) = _ from (snoc_swap u v n i).symm]
      exact ha.contDiffAt.iteratedFDeriv_comp_perm _ _
    simp only [ContinuousMultilinearMap.linearDeriv_apply, h, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd := ((M.hasFDerivAt x).comp_hasDerivAt_of_eq 0 (pair_derivative x y)
    (by simp)).div_const ((n+1).factorial : ℝ)
  rw [he, Nat.factorial_succ, Nat.cast_mul, mul_div_mul_left _ _ (by positivity),
    ← Nat.cast_mul, ← Nat.factorial_succ] at hd
  simp only [rayCoeff, iteratedDeriv_ray ha, forceRay_deriv ha, neg_div, neg_neg]
  exact hd

variable [FiniteDimensional ℝ E] {c : Constants} {d : ℕ}

theorem protected_cubic_variation (C : Chart c) (b : Series) (hd : 4 ≤ d)
    (L : E →ₗ[ℝ] Label) (u v : E) :
    HasDerivAt (fun t : ℝ => cubicEnergy c (L v + t • L u))
      (-rayCoeff 2 (forceRay (fun y => b.germ C d (L y)) u v)) 0 := by
  have H := plane_bounds C L
  have h := H.restriction b d
  have he (w : E) : rayCoeff (2+1) (fun r : ℝ => b.germ C d (L (r • w))) =
      cubicEnergy c (L w) := by
    rw [rayCoeff, iteratedDeriv_ray h, H.protected_coeff b (by decide) (by omega),
      ← iteratedDeriv_ray H.energy]
    simp only [map_smul]
    exact (cubic_vertex C (L w)).2
  have hv := rayCoeff_variation h 2 u v
  simp_rw [he, map_add, map_smul] at hv
  exact hv

end QG.Geometry
