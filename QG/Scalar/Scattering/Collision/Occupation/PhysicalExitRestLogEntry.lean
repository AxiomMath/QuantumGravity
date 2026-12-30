import QG.Scalar.Scattering.Collision.Mixed.FixedTotalPhysicalMixedColumn
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel
import QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedDeflectionWeight
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogCoeff

/-! Exact rest-frame entries and the fixed output spin transport. -/

noncomputable section
open MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private opposite_eq_smul_unit from QG.Scalar.Scattering.Trees.Recoil.MixedRestBornKernel

/-- The mass on the common logarithmic chart is the one used by the physical Duhamel centre. -/
theorem fixedTotalMixedRestCentre_exp_logCollision (c : Constants) (x : ℝ) :
    (fixedTotalMixedRestCentre c (Real.exp x) (Real.exp_pos x) : Four) =
      (Real.exp (logMassOfLogCollision c x), 0) := by
  let m := c.mass * Real.sqrt (Real.exp x)
  let r := Real.exp (logMassOfLogCollision c x)
  have hm : 0 < m := mul_pos (planck_pos c) (Real.sqrt_pos.mpr (Real.exp_pos x))
  have hr : 0 < r := Real.exp_pos _
  have h₁ := fixedTotalMixedRestCentre_massParameter c (Real.exp x) (Real.exp_pos x)
  change c.G * invariantMass (m,0) ^ 2 / c.hbar = Real.exp x at h₁
  rw [invariantMass_rest _ hm.le] at h₁
  have h₂ : c.G * r^2 / c.hbar = Real.exp x := logCollision_exp_logMass c x
  have h₃ : c.G * m^2 = c.G * r^2 :=
    (div_left_inj' c.quantum.ne').mp (h₁.trans h₂.symm)
  have hmr := (sq_eq_sq₀ hm.le hr.le).mp (mul_left_cancel₀ c.gravity.ne' h₃)
  exact Prod.ext hmr rfl

/-- Spin transport on the exact outgoing shape measure is constant as
the positive rest mass varies. -/
theorem mixedRestSpinAction_rest (n : ℕ) {m : ℝ} (hm : 0 < m) :
    let P : futureCone := ⟨(m,0), by simpa [futureCone] using hm⟩
    mixedRestSpinAction n P = mixedRestSpinAction n ⟨(1,0), unitOccupationTotal_future⟩ := by
  intro P
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [mixedRestSpinAction_ae n P f,
    mixedRestSpinAction_ae n ⟨(1,0), unitOccupationTotal_future⟩ f] with z hP hU
  rw [hP, hU]
  change (Real.sqrt 2 : ℂ) * (∑ j : Spins (2+n),
    conj (fixedTotalSpinCoeff (m,0) z.1.val z.2 j) * f (z.1,j)) = _
  simp only [fixedTotalSpinCoeff_rest _ _ _ hm]

/-- The square-root phase Jacobian of the ordinary exit is exactly the
ordinary degree factor on the common rest chart. -/
theorem ordinaryMixedRestEntry_rest_log (A : CollisionData) (c : Constants) (n : ℕ)
    (y : ℝ) (u : AngularIndex) (v : OrdinaryRestIndex n) :
    ordinaryMixedRestEntry A c n (Real.exp y,0) u v =
      if 5 ≤ 2+(2+n) then
        ordinaryScale c A (2+(2+n)) y 2 (2+n) (opposite 1 u.1.val) v.1.val
          ![sc, Sum.inl u.2] v.2 else 0 := by
  unfold ordinaryMixedRestEntry restShellAt higherOrdinaryBlock
  rw [shellAt_rest_dilation _ (Real.exp_pos y), boostedRestPair_at_rest (Real.exp_pos y),
    opposite_eq_smul_unit, invariantMass_rest _ (Real.exp_nonneg y)]
  by_cases h : 5 ≤ 2+(2+n)
  · simp only [mem_univ, and_true, ite_eq_left h, ordinaryScale, ite_true, Complex.real_smul]
    have he : Real.exp ((((2+(2+n) : ℕ) : ℝ)-4)*y) = Real.exp y ^ n := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [he, Complex.ofReal_pow]
  · simp [h]

/-- Exact pointwise logarithmic derivatives of the bare ordinary exit on
its incident and outgoing phase and spin coordinates. -/
theorem iteratedDeriv_ordinaryMixedRestEntry_logCollision
    (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ)
    (u : AngularIndex) (v : OrdinaryRestIndex n) :
    iteratedDeriv k (fun y => ordinaryMixedRestEntry A c n
      (Real.exp (logMassOfLogCollision c y),0) u v) x =
      if 5 ≤ 2+(2+n) then (1/2 : ℝ)^k •
        ordinaryScaleDerivative c A (2+(2+n)) k (logMassOfLogCollision c x)
          2 (2+n) (opposite 1 u.1.val) v.1.val ![sc, Sum.inl u.2] v.2 else 0 := by
  simp_rw [ordinaryMixedRestEntry_rest_log]
  split_ifs
  · let F (y : ℝ) := ordinaryScale c A (2+(2+n)) y 2 (2+n)
      (opposite 1 u.1.val) v.1.val ![sc, Sum.inl u.2] v.2
    let b := -Real.log (c.G/c.hbar)/2
    let G (y : ℝ) := F (y+b)
    have hF : ContDiff ℝ k F := contDiff_ordinaryScale_entry A c _ k le_rfl (by omega)
      _ _ _ _
    have hG : ContDiff ℝ k G := hF.comp (contDiff_id.add contDiff_const)
    have he (y : ℝ) : (1/2 : ℝ)*y + b = logMassOfLogCollision c y := by
      dsimp [b, logMassOfLogCollision]
      ring
    have hFG : (fun y => F (logMassOfLogCollision c y)) =
        (fun y => G ((1/2 : ℝ)*y)) := funext fun y => congrArg F (he y).symm
    change iteratedDeriv k (fun y => F (logMassOfLogCollision c y)) x = _
    rw [hFG, iteratedDeriv_comp_const_smul hG]
    change (1/2 : ℝ)^k • iteratedDeriv k (fun y => F (y+b)) ((1/2 : ℝ)*x) = _
    rw [iteratedDeriv_comp_add_const]
    change (1/2 : ℝ)^k • iteratedDeriv k F ((1/2 : ℝ)*x + b) = _
    rw [he]
    rfl
  · exact iteratedDeriv_fun_const_zero

open private logMassOfLogCollision_add from QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogCoeff
open private scaleMark_future from QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot

private theorem iteratedDeriv_massWeightedAddedMark_logCollision
    (A : CollisionData) (c : Constants) (p : Shell 2) (q : Shell 3)
    (hp : total p ∈ futureCone) (a : Fin 3) (i : Spins 2) (j : Spins 3) (k : ℕ) (x : ℝ) :
    let m := Real.exp (logMassOfLogCollision c x)
    iteratedDeriv k (fun y =>
      let r := Real.exp (logMassOfLogCollision c y)
      r • addedMarkSlot A c (r • p) (r • q) a i j) x =
      ((1/2 : ℝ)^k * m) • addedMarkRelativeLogSlot A c k (m • p) (m • q) a i j := by
  intro m
  let F (y : ℝ) :=
    let r := Real.exp (logMassOfLogCollision c y)
    r • addedMarkSlot A c (r • p) (r • q) a i j
  let G (h : ℝ) := Real.exp h • addedMarkSlot A c (Real.exp h • (m • p))
    (Real.exp h • (m • q)) a i j
  have hm : 0 < m := Real.exp_pos _
  have hmp : total (m • p) ∈ futureCone := by
    rw [total_smul _ hm.le]
    exact scaleMark_future hp hm
  have hG : ContDiff ℝ k G := contDiff_addedMarkLogSlot A c _ _ a i j hmp k
  have he (h : ℝ) : F (h+x) = m • G ((1/2 : ℝ)*h) := by
    dsimp only [F, G]
    rw [add_comm h x, logMassOfLogCollision_add, Real.exp_add]
    change (m * Real.exp ((1/2 : ℝ)*h)) •
      addedMarkSlot A c ((m * Real.exp ((1/2 : ℝ)*h)) • p)
        ((m * Real.exp ((1/2 : ℝ)*h)) • q) a i j = _
    have hs {r : ℕ} (w : Shell r) : (m * Real.exp ((1/2 : ℝ)*h)) • w =
        Real.exp ((1/2 : ℝ)*h) • (m • w) := by rw [smul_smul, mul_comm]
    rw [hs p, hs q, smul_smul m (Real.exp ((1/2 : ℝ)*h))]
  change iteratedDeriv k F x = _
  rw [← show iteratedDeriv k (fun h => F (h+x)) 0 = iteratedDeriv k F x by
    rw [iteratedDeriv_comp_add_const]; simp only [zero_add]]
  simp_rw [he]
  have hG' : ContDiff ℝ k (fun h => G ((1/2 : ℝ)*h)) :=
    hG.comp (contDiff_const.mul contDiff_id)
  change iteratedDeriv k (m • (fun h : ℝ => G ((1/2 : ℝ)*h))) 0 = _
  rw [iteratedDeriv_const_smul hG'.contDiffAt, iteratedDeriv_comp_const_smul hG]
  change m • ((1/2 : ℝ)^k • iteratedDeriv k G ((1/2 : ℝ)*0)) = _
  rw [mul_zero]
  simp only [addedMarkRelativeLogSlot, ite_eq_left hmp, G, smul_smul]
  rw [mul_comm m]

/-- Exact pointwise logarithmic derivatives of the added marked exit,
including the outgoing square-root phase Jacobian. -/
theorem iteratedDeriv_markedPhysicalRestEntry_logCollision
    (A : CollisionData) (c : Constants) (k : ℕ) (x : ℝ) (u : AngularIndex) (v : MarkedRestIndex) :
    let m := Real.exp (logMassOfLogCollision c x)
    iteratedDeriv k (fun y =>
      let P : Four := (Real.exp (logMassOfLogCollision c y),0)
      invariantMass P • markedRestKernel A c P u v) x =
      ∑ a : Fin 3, ((1/2 : ℝ)^k * m) • addedMarkRelativeLogSlot A c k
        (m • opposite 1 u.1.val) (m • v.1.val) a ![sc, Sum.inl u.2] v.2 := by
  intro m
  let p := opposite 1 u.1.val
  let q := v.1.val
  have hp : total p ∈ futureCone := by
    change total (opposite 1 u.1.val) ∈ futureCone
    rw [← boostedRestPair_at_rest one_pos, total_boostedRestPair _ unitOccupationTotal_future]
    exact unitOccupationTotal_future
  have hentry (y : ℝ) :
      let P : Four := (Real.exp (logMassOfLogCollision c y),0)
      invariantMass P • markedRestKernel A c P u v =
        ∑ a : Fin 3, let r := Real.exp (logMassOfLogCollision c y)
          r • addedMarkSlot A c (r • p) (r • q) a ![sc, Sum.inl u.2] v.2 := by
    dsimp only
    rw [markedRestKernel, restShellAt, shellAt_rest_dilation _ (Real.exp_pos _),
      boostedRestPair_at_rest (Real.exp_pos _), opposite_eq_smul_unit,
      invariantMass_rest _ (Real.exp_nonneg _), marked_true_sub_false_eq_sum_addedMarkSlot, Finset.smul_sum]
  simp_rw [hentry]
  rw [iteratedDeriv_fun_sum]
  · exact Finset.sum_congr rfl fun a _ =>
      iteratedDeriv_massWeightedAddedMark_logCollision A c p q hp a _ _ k x
  · intro a _
    exact ((contDiff_addedMarkLogSlot A c p q a _ _ hp k).comp
      ((contDiff_id.div_const 2).sub contDiff_const)).contDiffAt

end QG.Scalar.Scattering
