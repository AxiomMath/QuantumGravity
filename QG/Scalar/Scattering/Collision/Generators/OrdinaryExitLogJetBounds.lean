import QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeEnvelope
import QG.Scalar.Scattering.Collision.Generators.OrdinaryScaleAnchor

/-! Pointwise ordinary exit jets on the conserving angular and shape coordinates. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private restLogTotal from QG.Scalar.Scattering.Collision.Occupation.PhysicalBareExitDerivatives

/-- The differential order (k) uses the degree of the actual zero-spectator
ordinary exit, and includes the log-collision to log-mass factor. -/
def ordinaryExitLogJet (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ)
    (z : AngularIndex × OrdinaryRestIndex n) : ℂ :=
  if 5 ≤ 2+(2+n) then (1/2 : ℝ)^k •
    ordinaryScaleDerivative c A (2+(2+n)) k (logMassOfLogCollision c x)
      2 (2+n) (opposite 1 z.1.1.val) z.2.1.val ![sc, Sum.inl z.1.2] z.2.2 else 0

theorem ordinaryExitLogJet_zero (A : CollisionData) (c : Constants) (n : ℕ) (x : ℝ)
    (z : AngularIndex × OrdinaryRestIndex n) :
    ordinaryExitLogJet A c n 0 x z = ordinaryMixedRestEntry A c n (restLogTotal c x) z.1 z.2 := by
  simpa only [iteratedDeriv_zero, ordinaryExitLogJet, restLogTotal] using
    (iteratedDeriv_ordinaryMixedRestEntry_logCollision A c n 0 x z.1 z.2).symm

theorem hasDerivAt_ordinaryExitLogJet (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ)
    (z : AngularIndex × OrdinaryRestIndex n) :
    HasDerivAt (fun y => ordinaryExitLogJet A c n k y z) (ordinaryExitLogJet A c n (k+1) x z) x := by
  simp only [ordinaryExitLogJet]
  split_ifs
  · let F (y : ℝ) := ordinaryScaleDerivative c A (2+(2+n)) k y
      2 (2+n) (opposite 1 z.1.1.val) z.2.1.val ![sc, Sum.inl z.1.2] z.2.2
    let V := ordinaryScaleDerivative c A (2+(2+n)) (k+1) (logMassOfLogCollision c x)
      2 (2+n) (opposite 1 z.1.1.val) z.2.1.val ![sc, Sum.inl z.1.2] z.2.2
    have hF : HasDerivAt F V (logMassOfLogCollision c x) :=
      hasDerivAt_ordinaryScaleDerivative A c le_rfl (by omega) _ k _ _ _ _ _
    have hL : HasDerivAt (logMassOfLogCollision c) (1/2 : ℝ) x := by
      change HasDerivAt (fun y => y/2-Real.log (c.G/c.hbar)/2) (1/2) x
      exact ((hasDerivAt_id x).div_const (2 : ℝ)).sub_const (Real.log (c.G/c.hbar)/2)
    have hc : HasDerivAt (fun y => F (logMassOfLogCollision c y)) ((1/2 : ℝ) • V) x :=
      hF.hasFDerivAt.comp_hasDerivAt x hL
    have hd := hc.const_smul ((1/2 : ℝ)^k)
    change HasDerivAt (fun y => (1/2 : ℝ)^k • F (logMassOfLogCollision c y))
      ((1/2 : ℝ)^(k+1) • V) x
    rw [pow_succ, mul_smul]
    exact hd
  · exact hasDerivAt_const x 0

open private measurable_parameter_deriv from QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable

set_option maxHeartbeats 1600000 in
theorem measurable_ordinaryExitLogJet_joint (A : CollisionData) (c : Constants) (n k : ℕ) :
    Measurable (fun z : ℝ × (AngularIndex × OrdinaryRestIndex n) =>
      ordinaryExitLogJet A c n k z.1 z.2) := by
  induction k with
  | zero =>
    have hT : Measurable (restLogTotal c) := by unfold restLogTotal logMassOfLogCollision; fun_prop
    simp_rw [ordinaryExitLogJet_zero]
    have hm : Measurable (fun z : ℝ × (AngularIndex × OrdinaryRestIndex n) =>
        (restLogTotal c z.1, z.2)) :=
      (hT.comp measurable_fst).prodMk measurable_snd
    exact (measurable_ordinaryMixedRestEntry A c n).comp hm
  | succ k ih =>
    have hd (v : AngularIndex × OrdinaryRestIndex n) (t : ℝ) :=
      hasDerivAt_ordinaryExitLogJet A c n k t v
    have h := measurable_parameter_deriv (fun t v => ordinaryExitLogJet A c n k t v) ih
      (fun v t => (hd v t).differentiableAt)
    have he (z : ℝ × (AngularIndex × OrdinaryRestIndex n)) := (hd z.2 z.1).deriv
    simpa only [he] using h

set_option maxHeartbeats 2600000 in
theorem measurable_ordinaryExitLogJet (A : CollisionData) (c : Constants) (n k : ℕ) (x : ℝ) :
    Measurable (ordinaryExitLogJet A c n k x) :=
  (show Measurable (Function.uncurry (ordinaryExitLogJet A c n k)) from
    measurable_ordinaryExitLogJet_joint A c n k).of_uncurry_left

set_option maxHeartbeats 1200000 in
/-- The ordinary exit derivatives retain the fixed-degree mass power and
the selected cutoff support. The same bound applies to all shapes and
spin slots, with a constant depending on the cutoff shape, degree and order. -/
theorem exists_ordinaryExitLogJet_pointwise (A : CollisionData) (n k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A' : CollisionData), A'.χ = A.χ →
      A'.R (2+(2+n)) ≤ Real.exp (-2) →
      ∀ (c : Constants) (x : ℝ) (v : AngularIndex × OrdinaryRestIndex n),
      let z := c.vertex * Real.exp (logMassOfLogCollision c x)
      ‖ordinaryExitLogJet A' c n k x v‖ ≤
        C*z^(n+2)*(max 1 (1+Real.log (1/z)))^((n+2)*(n+4)) ∧
      (ordinaryExitLogJet A' c n k x v ≠ 0 → 1 ≤ n ∧ z < Real.exp 2 * A'.R (2+(2+n))) := by
  obtain ⟨J, hJ, hcut⟩ := exists_bound_iteratedDeriv_ordinaryDilationFactor A 2 (2+n) k
  obtain ⟨K, hK, hgeom⟩ := exists_tree_and_energy_bounds_of_ordinaryDilation 2 (2+n) le_rfl (by omega)
  refine ⟨J*K, mul_nonneg hJ hK, ?_⟩
  intro A' hχ hR c x v z
  let y := logMassOfLogCollision c x
  let m := Real.exp y
  let p := opposite 1 v.1.1.val
  let q := v.2.1.val
  let i : Spins 2 := ![sc, Sum.inl v.1.2]
  let j := v.2.2
  let d := 2+(2+n)
  let H := ordinaryScaleDerivative c A' d k 0 2 (2+n) (m • p) (m • q) i j
  let L := 1 + Real.log (1/z)
  have hm : 0 < m := Real.exp_pos _
  have hz : 0 < z := mul_pos (vertex_pos c) hm
  have hp : total p = (1,0) := by
    change total (opposite 1 v.1.1.val) = (1,0)
    rw [← boostedRestPair_at_rest one_pos, total_boostedRestPair _ unitOccupationTotal_future]
  have hq : total q = (1,0) := restShapes_total v.2.1
  have hp' : total (m • p) = (m,0) := by
    rw [total_smul _ hm.le,hp]
    simp [Prod.smul_mk, smul_eq_mul]
  have hq' : total (m • q) = (m,0) := by
    rw [total_smul _ hm.le,hq]
    simp [Prod.smul_mk, smul_eq_mul]
  have hm' : invariantMass (total (m • p)) = m := by rw [hp',invariantMass_rest _ hm.le]
  have he : Real.exp (((d : ℝ)-4)*y) = m^n := by
    rw [← Real.exp_nat_mul]
    congr 1
    dsimp [d]
    push_cast
    ring
  have hEq : ordinaryExitLogJet A' c n k x v = if 5 ≤ d then
      (1/2 : ℝ)^k • ((m^n : ℂ) * H) else 0 := by
    unfold ordinaryExitLogJet
    rw [ordinaryScaleDerivative_eq_relative A' c d k 2 (2+n) le_rfl (by omega) y y]
    simp only [sub_self, he, Complex.ofReal_pow]
    rfl
  by_cases h : ordinaryExitLogJet A' c n k x v = 0
  · rw [h, norm_zero]
    exact ⟨by positivity, fun hn => (hn rfl).elim⟩
  have hD : 5 ≤ d := by by_contra hn; exact h (by rw [hEq, ite_eq_right hn])
  have hH : H ≠ 0 := by
    intro hzero
    exact h (by simp [hEq,hD,hzero])
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  obtain ⟨τ, hτ, hW⟩ := exists_ordinaryWindow_dilate_ne_zero_of_derivative_ne_zero A' c d k _ _ i j h0 hH
  obtain ⟨_, hsupport, hL, _, _, _, htree⟩ := hgeom A' c (m • p) (m • q) i j
    (hp'.trans hq'.symm) hR τ hτ hW
  rw [hm'] at hsupport hL htree
  change 1 ≤ L at hL
  let Fac := Real.sqrt (((2+n).factorial : ℝ) * (2 : ℕ).factorial)
  have hFac : 1 ≤ Fac := by
    have hn : (1 : ℝ) ≤ (2+n).factorial := by exact_mod_cast Nat.factorial_pos (2+n)
    rw [← Real.sqrt_one]
    apply Real.sqrt_le_sqrt
    exact one_le_mul_of_one_le_of_one_le hn (by norm_num)
  have hHfac : H = iteratedDeriv k (ordinaryDilationFactor A' c (m • p) (m • q)) 0 •
      (treeEntry c (m • p) (m • q) i j / (Fac : ℂ)) := by
    unfold H ordinaryScaleDerivative
    simp only [ordinaryScale_eq_dilation A' c _ _ i j (hm'.symm ▸ hm), ← Complex.real_smul, Fac, d]
    exact iteratedDeriv_smul_const (contDiff_ordinaryDilationFactor A' c (m • p) (m • q) k).contDiffAt _
  have hHnorm : ‖H‖ ≤ J * (K * c.vertex^(d-2) * m^2 * L^((d-2)*d)) := by
    rw [hHfac,norm_smul,Real.norm_eq_abs, norm_div, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans hFac)]
    exact mul_le_mul (hcut A' hχ c _ _ (hp'.trans hq'.symm) (hm'.symm ▸ hm) 0 h0)
      ((div_le_self (norm_nonneg _) hFac).trans htree) (by positivity) hJ
  have hξ : (1/2 : ℝ)^k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hξ' : 0 ≤ (1/2 : ℝ)^k := by positivity
  refine ⟨?_,fun _ => ⟨by dsimp [d] at hD; omega, hsupport⟩⟩
  rw [hEq, ite_eq_left hD, norm_smul, norm_mul, Real.norm_of_nonneg hξ',
    Complex.norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.le, max_eq_right hL]
  refine (mul_le_of_le_one_left (by positivity) hξ).trans ?_
  refine (mul_le_mul_of_nonneg_left hHnorm (by positivity)).trans_eq ?_
  rw [show d-2 = n+2 by dsimp [d]; omega, show d = n+4 by dsimp [d]; omega]
  dsimp [z, y, m]
  rw [mul_pow, pow_add (Real.exp (logMassOfLogCollision c x)) n 2]
  ring

end QG.Scalar.Scattering
