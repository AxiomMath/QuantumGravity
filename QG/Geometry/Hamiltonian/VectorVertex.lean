import QG.Geometry.Hamiltonian.SourceRecursion

/-! The second-order vector equation for the solved chart on a Schwartz ray. -/

noncomputable section

open Filter Matrix
open scoped Topology

namespace QG.Geometry
open ScalarModel

variable {c : Constants}

private theorem rayCoeff_time_mul (n : ℕ) (b : ℝ) :
    rayCoeff n (fun t : ℝ => t * b) = b * (if n = 1 then 1 else 0) := by
  rw [show (fun t : ℝ => t * b) = (fun t : ℝ => b * t) from funext fun t => mul_comm t b,
    rayCoeff_scale, rayCoeff_id]

private theorem flatGamma_metric_zero_scalar (c : Constants) (z : Label) {p : Potentials}
    (hp : p.u = 0) (i j k : Axis) (x : Space3) :
    flatGamma (metric c z p) i j k x = c.kappa * flatGamma (tensorAt z.1.1) i j k x := by
  have hu : DifferentiableAt ℝ p.u x := by rw [hp]; exact differentiableAt_const _
  have h (a b d : Axis) :
      entryD (metric c z p) a b d x = c.kappa * entryD (tensorAt z.1.1) a b d x := by
    simp only [entryD, metric_partial c z p x hu, hp, partialD_zero, Pi.zero_apply,
      mul_zero, zero_add, tensorAt, Matrix.of_apply]
  simp only [flatGamma, h]
  ring

private theorem rayCoeff_vectorSource (C : Chart c) (z : Label) (i : Axis) (x : Space3) :
    rayCoeff 2 (fun t : ℝ => vectorSource c (t • z) (C.solve (t • z)) i x) =
      quadraticVector z i x := by
  let H (t : ℝ) := metric c (t • z) (C.solve (t • z))
  let G (k l : Axis) (t : ℝ) := gamma3 (H t) x i k l
  let P (k l : Axis) (t : ℝ) := piTensor c (t • z) (C.solve (t • z)) x k l
  let B (j : Axis) (t : ℝ) := (H t x)⁻¹ i j
  let a (j : Axis) := partialD z.1.2 j x
  let πs := z.2.2 x
  let s (t : ℝ) := t * πs
  let A (t : ℝ) := ∑ j, B j t * (t * a j)
  let M (t : ℝ) := ∑ k, ∑ l, G k l t * P k l t
  let h := plane_bounds C (rayLabel z)
  have hG (k l : Axis) : AnalyticAt ℝ (G k l) 0 := (h.gamma 0 i k l).bound.eval x
  have hP (k l : Axis) : AnalyticAt ℝ (P k l) 0 := (h.momentum 0 k l).bound.eval x
  have hB (j : Axis) : AnalyticAt ℝ (B j) 0 := (h.inverse 0 i j).bound.eval x
  have hG₀ (k l : Axis) : G k l 0 = 0 := by simp [G, H, gamma_zero]
  have hP₀ (k l : Axis) : P k l 0 = 0 := by simp [P]
  have hB₀ (j : Axis) : B j 0 = (1 : Mat3) i j := by simp [B, H]
  have hG₁ (k l : Axis) : rayCoeff 1 (G k l) = c.kappa * flatGamma (tensorAt z.1.1) i k l x := by
    have ht : deriv (G k l) 0 = flatGamma (metric c z (potentialFirst C (rayLabel z) 1)) i k l x := by
      simpa only [G, H, rayLabel_apply, smul_eq_mul, mul_one, one_smul] using
        (h.tangent_gamma (1 : ℝ) i k l x).deriv
    rw [rayCoeff_one, ht, flatGamma_metric_zero_scalar c z (h.scalar_first_zero 1)]
  have hP₁ (k l : Axis) : rayCoeff 1 (P k l) = z.2.1.val k l x / c.kappa := by
    have ht := h.tangent_piTensor (1 : ℝ) k l x
    simpa only [rayCoeff_one, P, rayLabel_apply, smul_eq_mul, mul_one, one_smul] using ht.deriv
  have hM : AnalyticAt ℝ M 0 := Finset.analyticAt_fun_sum _ fun k _ =>
    Finset.analyticAt_fun_sum _ fun l _ => (hG k l).mul (hP k l)
  have hMC : rayCoeff 2 M = ∑ k, ∑ l, flatGamma (tensorAt z.1.1) i k l x * z.2.1.val k l x := by
    rw [show M = (fun t => ∑ k, ∑ l, G k l t * P k l t) from rfl,
      rayCoeff_sum (F := fun k t => ∑ l, G k l t * P k l t) 2 _
        (fun k _ => Finset.analyticAt_fun_sum _ fun l _ => (hG k l).mul (hP k l))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [rayCoeff_sum (F := fun l t => G k l t * P k l t) 2 _ (fun l _ => (hG k l).mul (hP k l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [rayCoeff_mul_two (hG k l) (hP k l), hG₀, hP₀, hG₁, hP₁]
    simp only [zero_mul, zero_add, mul_zero, add_zero]
    field_simp [(kappa_pos c).ne']
  have ha (j : Axis) : AnalyticAt ℝ (fun t : ℝ => t * a j) 0 :=
    analyticAt_id.mul analyticAt_const
  have hA : AnalyticAt ℝ A 0 := Finset.analyticAt_fun_sum _ fun j _ => (hB j).mul (ha j)
  have hA₀ : A 0 = 0 := by simp [A]
  have hA₁ : rayCoeff 1 A = a i := by
    have hterm (j : Axis) : rayCoeff 1 (fun t : ℝ => B j t * (t * a j)) =
        (1 : Mat3) i j * a j := by
      rw [rayCoeff_mul (f := B j) (g := fun t : ℝ => t * a j) 1 (hB j) (ha j)]
      norm_num [Finset.sum_range_succ, rayCoeff_zero, rayCoeff_time_mul, hB₀]
    rw [show A = (fun t => ∑ j, B j t * (t * a j)) from rfl,
      rayCoeff_sum (F := fun j t => B j t * (t * a j)) 1 _ (fun j _ => (hB j).mul (ha j))]
    simp only [hterm, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true]
  have hs : AnalyticAt ℝ s 0 := analyticAt_id.mul analyticAt_const
  have hs₀ : s 0 = 0 := zero_mul _
  have hs₁ : rayCoeff 1 s = πs := by
    simp [s, rayCoeff_time_mul]
  have hSC : rayCoeff 2 (fun t => s t * A t) = πs * a i := by
    rw [rayCoeff_mul_two hs hA, hs₀, hs₁, hA₀, hA₁]
    ring
  have heq : (fun t : ℝ => vectorSource c (t • z) (C.solve (t • z)) i x) =
      fun t => (-1) * M t + (s t * A t) / 2 := by
    funext t
    have hd (j : Axis) : partialD ((t • z).1.2 : Function3) j x = t * a j :=
      congrFun (partialD_scale t (z.1.2 : Function3) j) x
    simp only [vectorSource, M, G, P, H, s, A, B, πs, hd, Prod.smul_snd,
      _root_.smul_apply, smul_eq_mul]
    ring
  rw [heq, rayCoeff_add (f := fun t => (-1) * M t) (g := fun t => s t * A t / 2) 2
    (analyticAt_const.mul hM) ((hs.mul hA).div_const), rayCoeff_scale, rayCoeff_div, hMC, hSC]
  unfold quadraticVector
  dsimp only [πs, a]
  ring

theorem vector_vertex (C : Chart c) (z : Label) :
    vectorLap (rayPot C z 2).Y = quadraticVector z := by
  funext i x
  exact ((poisson_coeffs C z 2).2 i x).trans (rayCoeff_vectorSource C z i x)

end QG.Geometry
