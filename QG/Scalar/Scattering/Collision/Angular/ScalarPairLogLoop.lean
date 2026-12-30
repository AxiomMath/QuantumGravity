import QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds
import QG.Scalar.Scattering.Collision.Angular.ScalarPairFibreSchur

/-! Exact logarithmic dependence of the scalar loop and of the small edge row. -/

noncomputable section
open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private pairShape_bounds from QG.Scalar.Scattering.Collision.Angular.MixedAngularSmooth
open private smallAngularMultiplier smallAngularMultiplier_zero_local
  from QG.Scalar.Scattering.Collision.Angular.MixedAngularLogBounds

private def loopLinearLogCoeff (r : ℝ) : ℂ :=
  let a : Fin 3 → ℝ := ![1,-r,-(1-r)]
  let B (i : Fin 3) : ℝ :=
    (163*(a (i+1)^2+a (i+2)^2)+43*a (i+1)*a (i+2))/960
  (-32 : ℂ) * ∑ i, (B i : ℂ)

/-- Logarithmic dilation of the literal one-loop input is an exponential
times an affine function. The imaginary parts of the three logarithms are
the same before and after dilation. -/
theorem loopInput_exp_eq (A : CollisionData)
    {r : ℝ} (hr : r ∈ Ioo 0 1) (x : ℝ) :
    loopInput (Real.exp x) r A.μ A.contact =
      (Real.exp (2*x) : ℂ) * (loopInput 1 r A.μ A.contact + (x : ℂ) * loopLinearLogCoeff r) := by
  let t := Real.exp x
  let a : Fin 3 → ℝ := ![1,-r,-(1-r)]
  let A₀ (i j : Fin 3) : ℝ := (a i ^ 4 + a j ^ 4) / (8*a i*a j)
  let B₀ (i : Fin 3) : ℝ :=
    (163*(a (i+1)^2+a (i+2)^2)+43*a (i+1)*a (i+2))/960
  let L₀ (i : Fin 3) : ℂ :=
    (Real.log (|a i| / A.μ^2) : ℂ) - if 0 < a i then Complex.I*Real.pi else 0
  have ht : 0 < t := Real.exp_pos _
  have ha (i : Fin 3) : a i ≠ 0 := by
    fin_cases i
    · norm_num [a]
    · simpa [a] using hr.1.ne'
    · simp [a]
      linarith [hr.2]
  have ha' : (![t,-t*r,-t*(1-r)] : Fin 3 → ℝ) = fun i => t*a i := by
    funext i
    fin_cases i
    · simp [a]
    · simp [a]
    · simp [a]; ring
  have hbase : (![1,-1*r,-1*(1-r)] : Fin 3 → ℝ) = a := by
    funext i
    fin_cases i <;> norm_num [a]
  have hA (i j : Fin 3) :
      ((t*a i)^4 + (t*a j)^4) / (8*(t*a i)*(t*a j)) = t^2*A₀ i j := by
    dsimp only [A₀]
    field_simp [ht.ne',ha i,ha j]
  have hB (i : Fin 3) :
      (163*((t*a (i+1))^2+(t*a (i+2))^2)+43*(t*a (i+1))*(t*a (i+2)))/960 =
      t^2*B₀ i := by dsimp only [B₀]; ring
  have hA' (i j : Fin 3) :
      (((((t*a i)^4 + (t*a j)^4) / (8*(t*a i)*(t*a j))) : ℝ) : ℂ) =
        (t : ℂ)^2*(A₀ i j : ℂ) := by
    exact_mod_cast hA i j
  have hB' (i : Fin 3) :
      ((((163*((t*a (i+1))^2+(t*a (i+2))^2)+43*(t*a (i+1))*(t*a (i+2)))/960) : ℝ) : ℂ) =
        (t : ℂ)^2*(B₀ i : ℂ) := by
    exact_mod_cast hB i
  have hL (i : Fin 3) :
      (Real.log (|t*a i| / A.μ^2) : ℂ) - (if 0 < t*a i then Complex.I*Real.pi else 0) =
        (x : ℂ) + L₀ i := by
    simp only [mul_pos_iff_of_pos_left ht]
    rw [abs_mul, abs_of_pos ht, mul_div_assoc,
      Real.log_mul ht.ne' (div_ne_zero (abs_ne_zero.mpr (ha i)) (pow_ne_zero _ A.small.1.ne')),
      Real.log_exp, Complex.ofReal_add]
    dsimp only [L₀]
    ring
  change loopInput t r A.μ A.contact = _
  rw [show Real.exp (2*x) = t^2 by rw [two_mul,Real.exp_add,pow_two]]
  unfold loopInput
  dsimp only
  rw [ha', hbase]
  dsimp only
  simp only [hA',hB',hL]
  simp only [Complex.ofReal_mul,Complex.ofReal_pow,
    show ∀ i j, ((x : ℂ)+L₀ i)-((x : ℂ)+L₀ j)=L₀ i-L₀ j from fun _ _ => by ring,
    mul_pow, Complex.ofReal_sum]
  have hsum (i : Fin 3) :
      (∑ j : Fin 3, if i < j then ((t : ℂ)^2 * (A₀ i j : ℂ)) * (L₀ i-L₀ j)^2 else 0) =
      (t : ℂ)^2 * ∑ j : Fin 3, if i < j then (A₀ i j : ℂ) * (L₀ i-L₀ j)^2 else 0 := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    split_ifs <;> ring
  simp_rw [hsum, ← Finset.mul_sum]
  have hBsum : (∑ i : Fin 3, ((t : ℂ)^2 * (B₀ i : ℂ)) * ((x : ℂ)+L₀ i)) =
      (t : ℂ)^2 * ((x : ℂ) * ∑ i, (B₀ i : ℂ) + ∑ i, (B₀ i : ℂ)*L₀ i) := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hBsum]
  change _ = (t : ℂ)^2 *
    (-16 * (∑ i : Fin 3, ∑ j : Fin 3, if i < j then (A₀ i j : ℂ) * (L₀ i - L₀ j)^2 else 0) -
      32 * (∑ i, (B₀ i : ℂ) * L₀ i) + (A.contact : ℂ) * (∑ i, (a i : ℂ)^2) +
      (x : ℂ) * (-32 * ∑ i, (B₀ i : ℂ)))
  ring

/-- The exact scalar loop entry is smooth under logarithmic dilation for
all strictly interior scattering angles. -/
theorem contDiff_loopInput_exp (A : CollisionData) {r : ℝ} (hr : r ∈ Ioo 0 1) (k : ℕ) :
    ContDiff ℝ k (fun x : ℝ => loopInput (Real.exp x) r A.μ A.contact) := by
  simp_rw [loopInput_exp_eq A hr]
  have hExp : ContDiff ℝ k (fun x : ℝ => Real.exp (2*x)) :=
    (Real.contDiff_exp.of_le le_top).comp (contDiff_const.mul contDiff_id)
  have hC : ContDiff ℝ k (fun x : ℝ => (x : ℂ)) :=
    Complex.ofRealCLM.contDiff
  exact (Complex.ofRealCLM.contDiff.comp hExp).mul
    (contDiff_const.add (hC.mul contDiff_const))

private def scalarLogEdgeCut (A : CollisionData) (r x : ℝ) : ℝ :=
  let d := r*(1-r)
  edgeQ A.χ (Real.sqrt (1-d) * Real.exp x) (d/(1-d)^(3/2 : ℝ))

private theorem scalarLogEdgeCut_zero_local (A : CollisionData) {r x : ℝ}
    (hr : r ∈ Icc 0 1) (hx : Real.exp x < A.edge/2) (hx₁ : Real.exp x ≤ 1)
    (hcut : r*(1-r) < edgeFloor A (Real.exp x)) :
    scalarLogEdgeCut A r =ᶠ[𝓝 x] fun _ => 0 := by
  let b := 1-2*r
  have hb : |b| ≤ 1 := abs_le.mpr ⟨by dsimp [b]; linarith [hr.2], by dsimp [b]; linarith [hr.1]⟩
  have hbr : (1-b)/2 = r := by dsimp only [b]; ring
  have hCut := smallAngularMultiplier_zero_local A hb hx hx₁ (by rwa [hbr])
  let l := Real.sqrt (1-r*(1-r))
  have hl : 0 < l := Real.sqrt_pos.mpr (by nlinarith only [sq_nonneg (r-1/2)])
  filter_upwards [hCut] with y hy
  have hpos : 0 < (hStar*l)*Real.exp y :=
    mul_pos (mul_pos (by unfold hStar; positivity) hl) (Real.exp_pos y)
  change smallAngularMultiplier A b y = 0 at hy
  unfold smallAngularMultiplier at hy
  simp only [hbr] at hy
  exact (mul_eq_zero.mp hy).resolve_right (div_ne_zero (A.positive.2.2.1 _ hpos).ne' hpos.ne')

private theorem scalarEdgePairValue_exp_local (A : CollisionData) {r x : ℝ}
    (hr : r ∈ Icc 0 1) (hx : Real.exp x < A.edge/2) :
    (fun y => scalarEdgePairValue A (Real.exp y) r) =ᶠ[𝓝 x]
      fun y => let d := r*(1-r)
               let l := Real.sqrt (1-d)
               let v := d/(1-d)^(3/2 : ℝ)
               Real.pi * (4*l/v) * Real.exp y * scalarLogEdgeCut A r y +
                 (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re := by
  let d := r*(1-r)
  let l := Real.sqrt (1-d)
  let v := d/(1-d)^(3/2 : ℝ)
  have hl : l ≤ 1 := Real.sqrt_le_one.mpr (by dsimp [d]; nlinarith [hr.1,hr.2])
  filter_upwards [Real.continuous_exp.continuousAt.eventually (Iio_mem_nhds hx)] with y hy
  have hwe : Real.exp y * l ≤ A.edge/2 :=
    (mul_le_of_le_one_right (Real.exp_pos _).le hl).trans (le_of_lt hy)
  have he : Real.exp y * l ≤ A.edge := hwe.trans (half_le_self A.small.2.1.le)
  have hz : 2*(Real.exp y*l/A.edge) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one A.small.2.1]
    linarith
  change A.zeta (Real.exp y*l/A.edge) *
      (Real.pi*(4*(Real.exp y*l)/v)*(if Real.exp y*l ≤ A.edge then edgeQ A.χ (Real.exp y*l) v else 0) +
        (if Real.exp y*l ≤ A.edge then edgeQ A.χ (Real.exp y*l) v else 0)^2 *
          (loopInput (Real.exp y) r A.μ A.contact).re) =
    Real.pi*(4*l/v)*Real.exp y*scalarLogEdgeCut A r y +
      (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re
  rw [CollisionData.zeta, A.step.2.1 _ hz, sub_zero, one_mul, ite_eq_left he, mul_comm (Real.exp y) l]
  change Real.pi*(4*(l*Real.exp y)/v)*scalarLogEdgeCut A r y +
      (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re = _
  ring

/-- Below the exact moving angular cutoff every logarithmic derivative of
the literal scalar edge row vanishes. -/
theorem iteratedDeriv_scalarEdgePairValue_exp_eq_zero (A : CollisionData)
    (k : ℕ) {r x : ℝ} (hr : r ∈ Icc 0 1) (hx : Real.exp x < A.edge/2)
    (hx₁ : Real.exp x ≤ 1) (hcut : r*(1-r) < edgeFloor A (Real.exp x)) :
    iteratedDeriv k (fun y => scalarEdgePairValue A (Real.exp y) r) x = 0 := by
  have hZero : (fun y => scalarEdgePairValue A (Real.exp y) r) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [scalarEdgePairValue_exp_local A hr hx, scalarLogEdgeCut_zero_local A hr hx hx₁ hcut]
      with y hy hZ
    change scalarLogEdgeCut A r y = 0 at hZ
    rw [hy]
    simp [hZ]
  rw [hZero.iteratedDeriv_eq k]
  simp

/-- In the small-scale regime, pointwise log smoothness holds for every
scalar angle, including both endpoints where the edge row is locally zero. -/
theorem contDiffAt_scalarEdgePairValue_exp (A : CollisionData) (k : ℕ) {r x : ℝ}
    (hr : r ∈ Icc 0 1) (hx : Real.exp x < A.edge/2) (hx₁ : Real.exp x ≤ 1) :
    ContDiffAt ℝ k (fun y => scalarEdgePairValue A (Real.exp y) r) x := by
  by_cases hi : r ∈ Ioo 0 1
  · let d := r*(1-r)
    let l := Real.sqrt (1-d)
    let v := d/(1-d)^(3/2 : ℝ)
    have hl : 0 < l := Real.sqrt_pos.mpr (by dsimp [d]; nlinarith only [sq_nonneg (r-1/2)])
    have hQ : ContDiff ℝ k (scalarLogEdgeCut A r) := by
      have he : scalarLogEdgeCut A r =
          fun y => edgeQ A.χ (Real.exp (Real.log l+y)) v := by
        funext y
        simp [scalarLogEdgeCut,l,d,v,Real.exp_add,Real.exp_log hl]
      rw [he]
      exact ((exists_iteratedDeriv_edgeQ_exp_le A k).1 v).comp (contDiff_const.add contDiff_id)
    have hLoop : ContDiff ℝ k (fun y => (loopInput (Real.exp y) r A.μ A.contact).re) :=
      Complex.reCLM.contDiff.comp (contDiff_loopInput_exp A hi k)
    have hc : ContDiff ℝ k (fun y =>
        Real.pi*(4*l/v)*Real.exp y*scalarLogEdgeCut A r y +
          (scalarLogEdgeCut A r y)^2 * (loopInput (Real.exp y) r A.μ A.contact).re) :=
      (((contDiff_const.mul (Real.contDiff_exp.of_le le_top)).mul hQ).add ((hQ.pow 2).mul hLoop))
    exact hc.contDiffAt.congr_of_eventuallyEq (scalarEdgePairValue_exp_local A hr hx)
  · have hcut : r*(1-r) < edgeFloor A (Real.exp x) := by
      have hd : r*(1-r) = 0 := by
        by_contra h
        have hr₀ : 0 < r := lt_of_le_of_ne hr.1 (by intro he; exact h (by simp [← he]))
        have hr₁ : r < 1 := lt_of_le_of_ne hr.2 (by intro he; exact h (by simp [he]))
        exact hi ⟨hr₀,hr₁⟩
      rw [hd]
      exact edgeFloor_pos A _
    have hZero : (fun y => scalarEdgePairValue A (Real.exp y) r) =ᶠ[𝓝 x] fun _ => 0 := by
      filter_upwards [scalarEdgePairValue_exp_local A hr hx,scalarLogEdgeCut_zero_local A hr hx hx₁ hcut]
        with y hy hZ
      change scalarLogEdgeCut A r y = 0 at hZ
      rw [hy]
      simp [hZ]
    exact contDiffAt_const.congr_of_eventuallyEq hZero

end QG.Scalar.Scattering
