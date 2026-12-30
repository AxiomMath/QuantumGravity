import QG.Geometry.Hamiltonian.StationaryReduction
import QG.Geometry.Hamiltonian.MatrixRay
import QG.Geometry.Hamiltonian.LongitudinalVariation

/-! The flat second-order coefficient of the first-derivative auxiliary density. -/

noncomputable section
open Filter MeasureTheory Matrix
open scoped Topology

namespace QG.Scalar.Geometry

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian

set_option synthInstance.maxSize 1024

def flatData : Fields := readData (0 : FreeData 5)

private theorem flatData_zero : flatData = ⟨0, 0, 0, 0⟩ := by
  simp [flatData, readData]
  rfl

private def rayMetricAux (c : Constants) (p : Unknown 5) (t : ℝ) : Metric3 :=
  flatData.metric c (readPotential (t • p))

def gradGamma (u : Function3) (x : Space3) (a i j : Axis) : ℝ :=
  (kr a j * partialD u i x + kr a i * partialD u j x - kr i j * partialD u a x) / 2

private def rayGammaCore (c : Constants) (p : Unknown 5) (t : ℝ) (x : Space3)
    (a i j : Axis) : ℝ :=
  ∑ b, (rayMetricAux c p t x)⁻¹ a b * gradGamma (readPotential p).u x b i j

private theorem rayEntryD (c : Constants) (p : Unknown 5) (t : ℝ) (k i j : Axis) (x : Space3) :
    entryD (rayMetricAux c p t) k i j x = t * (kr i j * partialD (readPotential p).u k x) := by
  have he : (fun y => rayMetricAux c p t y i j) =
      fun y => kr i j + (t * kr i j) * (readPotential p).u y := by
    funext y
    simp only [rayMetricAux, flatData_zero, Fields.metric, Matrix.of_apply, (readPotential_smul t p).1,
      Pi.zero_apply, mul_zero, add_zero, Pi.smul_apply, smul_eq_mul]
    ring
  rw [entryD, he]
  change fderiv ℝ (fun y => kr i j + (t * kr i j) * (readPotential p).u y) x (axis k) = _
  rw [fderiv_const_add, fderiv_const_mul ((readPotential_smooth p).1.differentiable (by norm_num) x)]
  change (t * kr i j) * partialD (readPotential p).u k x = _
  ring

private theorem rayGamma_eq (c : Constants) (p : Unknown 5) (t : ℝ) (x : Space3)
    (a i j : Axis) : gamma3 (rayMetricAux c p t) x a i j =
      t * rayGammaCore c p t x a i j := by
  rw [gamma_formula]
  simp only [flatGamma, rayEntryD, rayGammaCore, gradGamma, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem connBulk_scaled (C : Mat3) (D : Axis → Axis → Axis → ℝ) (t : ℝ) :
    connBulk C (fun a i j => t * D a i j) = t^2 * connBulk C D := by
  simp only [connBulk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem connFlux_scaled (C : Mat3) (D : Axis → Axis → Axis → ℝ) (t : ℝ) (k : Axis) :
    connFlux C (fun a i j => t * D a i j) k = t * connFlux C D k := by
  simp only [connFlux, mul_sub, Finset.mul_sum]
  congr 1 <;> (apply Finset.sum_congr rfl; intro i _; apply Finset.sum_congr rfl; intro j _; ring)

theorem gradGamma_connBulk (u : Function3) (x : Space3) :
    connBulk 1 (gradGamma u x) = gradientSquare u x / 2 := by
  norm_num [connBulk, gradGamma, gradientSquare, Matrix.one_apply, kr, Axis, Fin.sum_univ_succ]
  ring

theorem gradGamma_connFlux (u : Function3) (x : Space3) (k : Axis) :
    connFlux 1 (gradGamma u x) k = -2 * partialD u k x := by
  fin_cases k <;>
    norm_num [connFlux, gradGamma, Matrix.one_apply, kr, Axis, Fin.sum_univ_succ] <;> ring

private theorem partialD_smul' (t : ℝ) (f : Function3) (i : Axis) (x : Space3) :
    partialD (t • f) i x = t * partialD f i x := congrFun (partialD_scale t f i) x

private def momentumCore (p : Unknown 5) (x : Space3) : Mat3 :=
  Matrix.of fun i j => longitudinal (readPotential p).Y i j x

private theorem momentumCore_eq (c : Constants) (p : Unknown 5) (t : ℝ) (x : Space3) :
    flatData.momentum c (readPotential (t • p)) x = t • momentumCore p x := by
  ext i j
  simp only [flatData_zero, Fields.momentum, momentumCore, Matrix.of_apply, Pi.zero_apply,
    zero_div, zero_add, (readPotential_smul t p).2, Pi.smul_apply, partialD_smul',
    Matrix.smul_apply, smul_eq_mul, longitudinal, divergence, ← Finset.mul_sum]
  ring

private theorem momentumCore_trace (p : Unknown 5) (x : Space3) : (momentumCore p x).trace = 0 := by
  norm_num [momentumCore, Matrix.trace, longitudinal, divergence, kr, Axis, Fin.sum_univ_succ]
  ring

private def rayLieCore (c : Constants) (p m : Unknown 5) (t : ℝ) (x : Space3) : Mat3 :=
  Matrix.of fun i j => ∑ k,
    ((readPotential m).Y k x * entryD (rayMetricAux c p t) k i j x +
      rayMetricAux c p t x k j * partialD ((readPotential m).Y k) i x +
      rayMetricAux c p t x i k * partialD ((readPotential m).Y k) j x)

private theorem rayLie_eq (c : Constants) (p m : Unknown 5) (t : ℝ) (x : Space3) :
    metricLie (rayMetricAux c p t) (readPotential (t • m)).Y x =
      t • rayLieCore c p m t x := by
  ext i j
  simp only [metricLie, lieMetric, rayLieCore, Matrix.of_apply, (readPotential_smul t m).2, Pi.smul_apply,
    partialD_smul', Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem rayMetric_zero (c : Constants) (p : Unknown 5) (x : Space3) :
    rayMetricAux c p 0 x = 1 := by
  ext i j
  simp [rayMetricAux, flatData_zero, readPotential, Fields.metric, Matrix.one_apply, kr]

private theorem metric_zero_lie (c : Constants) (p m : Unknown 5) (x : Space3) :
    dot3 (rayLieCore c p m 0 x) (momentumCore p x) =
      dot3 (momentumCore m x) (momentumCore p x) := by
  simp only [dot3, rayLieCore, momentumCore, Matrix.of_apply, rayEntryD, zero_mul, mul_zero,
    zero_add, rayMetric_zero, longitudinal, divergence]
  norm_num [kr, Matrix.one_apply, Axis, Fin.sum_univ_succ]
  ring

private def rayCore (c : Constants) (p m : Unknown 5) (t : ℝ) (x : Space3) : ℝ :=
  let h := rayMetricAux c p t x
  let P := momentumCore p x
  let D := densInv (rayMetricAux c p t) x
  let G := rayGammaCore c p t x
  (1 + t * (readPotential m).u x) *
    (c.gamma / Real.sqrt h.det * (dot3 P (h * P * h) - (dot3 h P)^2 / 2) -
      connBulk D G / c.gamma) +
    (∑ i, connFlux D G i * partialD (readPotential m).u i x) / c.gamma +
    dot3 (rayLieCore c p m t x) P

private theorem dot3_smul_left (t : ℝ) (A B : Mat3) : dot3 (t • A) B = t * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

private theorem dot3_smul_right (t : ℝ) (A B : Mat3) : dot3 A (t • B) = t * dot3 A B := by
  simp only [dot3, Matrix.smul_apply, smul_eq_mul, mul_left_comm _ t, Finset.mul_sum]

private theorem ray_density_factor (c : Constants) (p m : Unknown 5) (t : ℝ) (x : Space3) :
    firstDensity c flatData (readPotential (t • p)) (readPotential (t • m)) x =
      t^2 * rayCore c p m t x := by
  unfold firstDensity rayCore
  dsimp only
  unfold Fields.kinetic
  dsimp only
  rw [show flatData.metric c (readPotential (t • p)) = rayMetricAux c p t from rfl,
    momentumCore_eq, rayLie_eq]
  have hg : (fun a i j => gamma3 (rayMetricAux c p t) x a i j) =
      fun a i j => t * rayGammaCore c p t x a i j := by
    funext a i j
    exact rayGamma_eq c p t x a i j
  have hpi : flatData.pi = 0 := by rw [flatData_zero]
  have hphi : flatData.phi = 0 := by rw [flatData_zero]
  simp only [connectionFlux, hg, connFlux_scaled, connBulk_scaled, (readPotential_smul t m).1,
    partialD_smul', Pi.smul_apply, smul_eq_mul, mul_smul_comm, smul_mul_assoc,
    dot3_smul_left, dot3_smul_right, mul_pow, hpi, hphi, Pi.zero_apply,
    partialD_zero, mul_zero, Finset.sum_const_zero, advection, add_zero, zero_div,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  have hflux : (∑ i, t * connFlux (densInv (rayMetricAux c p t) x) (rayGammaCore c p t x) i *
      (t * partialD (readPotential m).u i x)) = t^2 *
        ∑ i, connFlux (densInv (rayMetricAux c p t) x) (rayGammaCore c p t x) i *
          partialD (readPotential m).u i x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hflux]
  ring

private theorem rayCore_analytic (c : Constants) (p m : Unknown 5) (x : Space3) :
    AnalyticAt ℝ (fun t => rayCore c p m t x) 0 := by
  let P := fun t : ℝ => t • p
  have hP : AnalyticAt ℝ P 0 := analyticAt_id.fun_smul analyticAt_const
  have H := (fieldBounds_of_analytic (Z := fun _ : ℝ => (0 : FreeData 5)) (P := P)
    rfl (zero_smul ..) analyticAt_const hP).metric c
  let h := fun t => rayMetricAux c p t x
  let G := fun t => rayGammaCore c p t x
  let D := fun t => densInv (rayMetricAux c p t) x
  let B := momentumCore p x
  have hh : RayMat h := fun i j => (H.entry i j).decay.eval x
  have hv : AnalyticAt ℝ (fun t => (Real.sqrt (h t).det)⁻¹) 0 := H.inv_density.decay.eval x
  have hi (i j : Axis) : AnalyticAt ℝ (fun t => (h t)⁻¹ i j) 0 := (H.inverse i j).decay.eval x
  have hd (i j : Axis) : AnalyticAt ℝ (fun t => D t i j) 0 :=
    ((H.density.mul (H.inverse i j)).decay.eval x)
  have hg (a i j : Axis) : AnalyticAt ℝ (fun t => G t a i j) 0 :=
    Finset.analyticAt_fun_sum _ fun b _ => (hi a b).mul analyticAt_const
  have hdot {U V : ℝ → Mat3} (hu : RayMat U) (hv : RayMat V) :
      AnalyticAt ℝ (fun t => dot3 (U t) (V t)) 0 := by
    unfold dot3
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      Finset.analyticAt_fun_sum _ fun j _ => (hu i j).mul (hv i j)
  have hB : RayMat (fun _ => B) := fun _ _ => analyticAt_const
  have hK : AnalyticAt ℝ (fun t => c.gamma * (Real.sqrt (h t).det)⁻¹) 0 :=
    (analyticAt_const (v := c.gamma)).fun_mul hv
  have hpow : AnalyticAt ℝ (fun t => (dot3 (h t) B)^2) 0 :=
    (hdot hh hB).fun_pow 2
  have hk := hK.fun_mul
    ((hdot hB ((hh.mul hB).mul hh)).fun_sub (hpow.div_const (c := 2)))
  have hbulk : AnalyticAt ℝ (fun t => connBulk (D t) (G t)) 0 := by
    unfold connBulk
    exact Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hd i j).mul (Finset.analyticAt_fun_sum _ fun k _ => Finset.analyticAt_fun_sum _ fun l _ =>
        ((hg k j l).mul (hg l i k)).sub ((hg k k l).mul (hg l i j)))
  have hflux (k : Axis) : AnalyticAt ℝ (fun t => connFlux (D t) (G t) k) 0 := by
    unfold connFlux
    exact (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
      (hd i j).mul (hg k i j)).sub
      (Finset.analyticAt_fun_sum _ fun i _ => Finset.analyticAt_fun_sum _ fun j _ =>
        (hd i k).mul (hg j i j))
  have hlie : RayMat (fun t => rayLieCore c p m t x) := by
    intro i j
    simp only [rayLieCore, Matrix.of_apply, rayEntryD]
    exact Finset.analyticAt_fun_sum _ fun k _ =>
      ((analyticAt_const.mul (analyticAt_id.mul analyticAt_const)).add
        ((hh k j).mul analyticAt_const)).add ((hh i k).mul analyticAt_const)
  have hN : AnalyticAt ℝ (fun t : ℝ => 1 + t * (readPotential m).u x) 0 :=
    analyticAt_const.add (analyticAt_id.mul analyticAt_const)
  have hresult := ((hN.fun_mul (hk.fun_sub (hbulk.div_const (c := c.gamma)))).fun_add
    ((Finset.analyticAt_fun_sum Finset.univ fun i _ => (hflux i).fun_mul
      (analyticAt_const (v := partialD (readPotential m).u i x))).div_const (c := c.gamma))).fun_add
      (hdot hlie hB)
  simpa only [rayCore, div_eq_mul_inv] using hresult

/-- Quadratic density on the independent auxiliary fields at the vacuum. -/
def flatAuxDensity (c : Constants) (p m : Potentials) (x : Space3) : ℝ :=
  c.gamma * (∑ i, ∑ j, (longitudinal p.Y i j x)^2) - gradientSquare p.u x / (2*c.gamma) -
    (2/c.gamma) * (∑ i, partialD m.u i x * partialD p.u i x) +
    ∑ i, ∑ j, longitudinal m.Y i j x * longitudinal p.Y i j x

private theorem rayCore_zero (c : Constants) (p m : Unknown 5) (x : Space3) :
    rayCore c p m 0 x = flatAuxDensity c (readPotential p) (readPotential m) x := by
  have hG : rayGammaCore c p 0 x = gradGamma (readPotential p).u x := by
    funext a i j
    simp [rayGammaCore, rayMetric_zero, Matrix.one_apply]
  have htr : dot3 1 (momentumCore p x) = 0 := by
    convert momentumCore_trace p x using 1
    simp [dot3, Matrix.one_apply, Matrix.trace]
  simp only [rayCore, rayMetric_zero, Matrix.det_one, Real.sqrt_one, div_one, one_mul, mul_one,
    htr, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div, sub_zero, zero_mul, add_zero, densInv,
    inv_one, one_smul, hG, gradGamma_connBulk, gradGamma_connFlux, metric_zero_lie]
  simp only [flatAuxDensity, dot3, momentumCore, Matrix.of_apply, pow_two]
  have hsum : (∑ i, -2 * partialD (readPotential p).u i x * partialD (readPotential m).u i x) =
      -2 * ∑ i, partialD (readPotential m).u i x * partialD (readPotential p).u i x := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  ring

theorem flat_firstDensity_rayCoeff (c : Constants) (p m : Unknown 5) (x : Space3) :
    rayCoeff 2 (fun t => firstDensity c flatData (readPotential (t • p)) (readPotential (t • m)) x) =
      flatAuxDensity c (readPotential p) (readPotential m) x := by
  have hpow : AnalyticAt ℝ (fun t : ℝ => t ^ 2) 0 := analyticAt_id.pow 2
  rw [show (fun t => firstDensity c flatData (readPotential (t • p)) (readPotential (t • m)) x) =
      (fun t => t^2 * rayCore c p m t x) from funext fun t => ray_density_factor c p m t x,
    rayCoeff_mul_two hpow (rayCore_analytic c p m x)]
  have h₁ : rayCoeff 1 (fun t : ℝ => t ^ 2) = 0 := by
    rw [rayCoeff_one, deriv_pow_field]
    norm_num
  have h₂ : rayCoeff 2 (fun t : ℝ => t ^ 2) = 1 := by
    rw [show (fun t : ℝ => t ^ 2) = (fun t => t * t) from funext fun t => pow_two t,
      rayCoeff_mul_two (f := fun t : ℝ => t) (g := fun t : ℝ => t) analyticAt_id analyticAt_id]
    norm_num [rayCoeff_id]
  norm_num [h₁, h₂, rayCore_zero]

end QG.Scalar.Geometry
