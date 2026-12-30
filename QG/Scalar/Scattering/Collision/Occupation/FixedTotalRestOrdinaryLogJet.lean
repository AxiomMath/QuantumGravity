import QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryCoeff
import QG.Scalar.Scattering.Collision.Generators.OrdinaryDerivativeMeasurable

/-! Pointwise logarithmic jets of the exact ordinary coefficients on the
common unit-rest spectator measure. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_eq_momentumMap from QG.Scalar.Scattering.Collision.Occupation.FixedTotalTransportedQuartic

/-- The variable (x) is the logarithm of (Gm^2/\hbar), so the logarithm
of the physical mass is affine in (x) with slope one half. -/
def logMassOfLogCollision (c : Constants) (x : ℝ) : ℝ :=
  x/2 - Real.log (c.G/c.hbar)/2

theorem logCollision_exp_logMass (c : Constants) (x : ℝ) :
    c.G * Real.exp (logMassOfLogCollision c x)^2 / c.hbar = Real.exp x := by
  have h : 0 < c.G/c.hbar := div_pos c.gravity c.quantum
  rw [show c.G * Real.exp (logMassOfLogCollision c x)^2 / c.hbar =
    (c.G/c.hbar) * Real.exp (logMassOfLogCollision c x)^2 by ring]
  rw [pow_two, ← Real.exp_add, show logMassOfLogCollision c x + logMassOfLogCollision c x =
    x - Real.log (c.G/c.hbar) by unfold logMassOfLogCollision; ring, Real.exp_sub, Real.exp_log h]
  field_simp [c.gravity.ne', c.quantum.ne']

private theorem shellAt_rest_dilation {r : ℕ} (p : Shell r) {m : ℝ} (hm : 0 < m) :
    shellAt p (invariantMass ((m,0) : Four)) (m,0) = m • p := by
  have hP : ((m,0) : Four) ∈ futureCone := by simpa [futureCone] using hm
  rw [shellAt_eq_momentumMap p hP, invariantMass_rest m hm.le]
  funext l
  change momentumMap (pairBoost ((m,0) : Four) hP) (m • p l) = m • p l
  change ((pairBoost ((m,0) : Four) hP).L (nullVec (m • p l))).2 = m • p l
  have he := pairBoost_apply ((m,0) : Four) hP (nullVec (m • p l))
  rw [he, boostTo_at_rest hm]
  rfl

private theorem fixedTotalSpinCoeff_rest {r : ℕ} (p : Shell r) (i j : Spins r)
    {m : ℝ} (hm : 0 < m) : fixedTotalSpinCoeff (m,0) p i j =
      fixedTotalSpinCoeff (1,0) p i j := by
  unfold fixedTotalSpinCoeff
  rw [show boostTo ((m,0) : Four) = boostTo ((1,0) : Four) by
    funext q
    rw [boostTo_at_rest hm, boostTo_at_rest zero_lt_one]]

/-- In the exact rest transport the spin matrices are fixed, and the
coarea and normalization factor (m^{a+b}) is precisely the factor in
`ordinaryScale`. -/
theorem fixedTotalOrdinaryCoeff_rest_log_eq (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (y : ℝ)
    (z : SpectatorShells a b n) :
    let d := 2+a+(2+b)
    fixedTotalOrdinaryCoeff A c S a b n i j k l r (Real.exp y,0) z =
      if 5 ≤ d ∧ d ∈ S then
        conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins b n j k)) *
          ordinaryScale c A d y (2+a) (2+b) (spectatorActiveShell a n z.1)
            (spectatorActiveShell b n z.2) i j *
          fixedTotalSpinCoeff (1,0) z.1 l (appendSpins a n i k)
      else 0 := by
  intro d
  unfold fixedTotalOrdinaryCoeff higherOrdinaryBlock
  have hdilate {r : ℕ} (p : Shell r) :
      shellAt p (Real.exp y) (Real.exp y,0) = Real.exp y • p := by
    simpa only [invariantMass_rest _ (Real.exp_nonneg y)] using
      shellAt_rest_dilation p (Real.exp_pos y)
  simp only [invariantMass_rest _ (Real.exp_nonneg y), hdilate,
    fixedTotalSpinCoeff_rest _ _ _ (Real.exp_pos y)]
  change _ = if 5 ≤ d ∧ d ∈ S then _ else _
  split_ifs with hd
  · rw [ordinaryScale, ite_eq_left (show 2+a+(2+b) = d from rfl)]
    have he : Real.exp ((((d : ℕ) : ℝ)-4)*y) = Real.exp y ^ (a+b) := by
      rw [← Real.exp_nat_mul]
      congr 1
      dsimp only [d]
      push_cast
      ring
    rw [he]
    ring
  · simp

/-- At every rest shape, the actual ordinary transported coefficient has
the displayed logarithmic derivative. This identity is before integration
on the prescribed spectator measure. -/
theorem iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (order : ℕ) (x : ℝ)
    (z : SpectatorShells a b n) :
    let d := 2+a+(2+b)
    iteratedDeriv order (fun x => fixedTotalOrdinaryCoeff A c S a b n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z) x =
      if 5 ≤ d ∧ d ∈ S then ((1/2 : ℝ)^order) •
        (conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins b n j k)) *
          ordinaryScaleDerivative c A d order (logMassOfLogCollision c x) (2+a) (2+b)
            (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j *
          fixedTotalSpinCoeff (1,0) z.1 l (appendSpins a n i k))
      else 0 := by
  intro d
  let F (y : ℝ) := ordinaryScale c A d y (2+a) (2+b) (spectatorActiveShell a n z.1)
    (spectatorActiveShell b n z.2) i j
  let U := conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins b n j k))
  let V := fixedTotalSpinCoeff (1,0) z.1 l (appendSpins a n i k)
  by_cases hd : 5 ≤ d ∧ d ∈ S
  · have he (x : ℝ) : fixedTotalOrdinaryCoeff A c S a b n i j k l r
          (Real.exp (logMassOfLogCollision c x),0) z = U * F (logMassOfLogCollision c x) * V := by
      simpa only [d, F, U, V, ite_eq_left hd] using
        fixedTotalOrdinaryCoeff_rest_log_eq A c S a b n i j k l r (logMassOfLogCollision c x) z
    simp_rw [he]
    rw [ite_eq_left hd]
    let j₀ : ℝ := - Real.log (c.G/c.hbar)/2
    let G (y : ℝ) := U * F (y+j₀) * V
    have hF : ContDiff ℝ order F :=
      contDiff_ordinaryScale_entry A c d order (by omega) (by omega) _ _ i j
    have hG : ContDiff ℝ order G :=
      (contDiff_const.mul (hF.comp (contDiff_id.add contDiff_const))).mul contDiff_const
    have hg : (fun x : ℝ => U * F (logMassOfLogCollision c x) * V) =
        (fun x => G ((1/2 : ℝ) * x)) := by
      funext y
      dsimp only [G, logMassOfLogCollision, j₀]
      congr 3
      ring
    rw [hg, iteratedDeriv_comp_const_smul hG]
    change ((1/2 : ℝ)^order) • iteratedDeriv order G ((1/2 : ℝ) * x) = _
    apply congrArg (fun z : ℂ => ((1/2 : ℝ)^order) • z)
    have hShift (y : ℝ) : (1/2 : ℝ) * y + j₀ = logMassOfLogCollision c y := by
      dsimp only [j₀, logMassOfLogCollision]
      ring
    have htranslate := congrFun
      (iteratedDeriv_comp_add_const (n := order) (f := fun y : ℝ => U * F y * V) (s := j₀))
      ((1/2 : ℝ)*x)
    refine htranslate.trans ?_
    change iteratedDeriv order (fun y : ℝ => U * F y * V) ((1/2 : ℝ) * x + j₀) = _
    rw [hShift]
    have heF : (fun y : ℝ => U * F y * V) = (fun y => (U*V) * F y) := by
      funext y
      ring
    rw [heF, iteratedDeriv_const_mul (U*V) hF.contDiffAt]
    change U*V * ordinaryScaleDerivative c A d order (logMassOfLogCollision c x) (2+a) (2+b)
        (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j =
      U * ordinaryScaleDerivative c A d order (logMassOfLogCollision c x) (2+a) (2+b)
        (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j * V
    ring
  · have he (x : ℝ) : fixedTotalOrdinaryCoeff A c S a b n i j k l r
          (Real.exp (logMassOfLogCollision c x),0) z = 0 := by
      simpa only [d, ite_eq_right hd] using
        fixedTotalOrdinaryCoeff_rest_log_eq A c S a b n i j k l r (logMassOfLogCollision c x) z
    simp only [he, ite_eq_right hd, iteratedDeriv_fun_const_zero]

/-- The exact transported ordinary coefficient is smooth in the
logarithm of the positive invariant collision parameter at each
fixed spectator shape. -/
theorem contDiff_fixedTotalOrdinaryCoeff_logCollision (A : CollisionData) (c : Constants)
    (S : Set ℕ) (a b n : ℕ) (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n)
    (l : Spins (2+(a+n))) (r : Spins (2+(b+n))) (order : ℕ) (z : SpectatorShells a b n) :
    ContDiff ℝ order (fun x => fixedTotalOrdinaryCoeff A c S a b n i j k l r
      (Real.exp (logMassOfLogCollision c x),0) z) := by
  simp_rw [fixedTotalOrdinaryCoeff_rest_log_eq]
  split_ifs
  · have hMass : ContDiff ℝ order (logMassOfLogCollision c) :=
      (contDiff_id.div_const 2).sub contDiff_const
    have h := contDiff_ordinaryScale_entry A c (2+a+(2+b)) order
      (by omega) (by omega) (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j
    exact (contDiff_const.mul (h.comp hMass)).mul contDiff_const
  · exact contDiff_const

/-- The logarithmic jet is measurable in the original spectator shape. -/
theorem measurable_iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision
    (A : CollisionData) (c : Constants) (S : Set ℕ) (a b n : ℕ)
    (i : Spins (2+a)) (j : Spins (2+b)) (k : Spins n) (l : Spins (2+(a+n)))
    (r : Spins (2+(b+n))) (order : ℕ) (x : ℝ) :
    Measurable (fun z : SpectatorShells a b n =>
      iteratedDeriv order (fun x => fixedTotalOrdinaryCoeff A c S a b n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z) x) := by
  simp_rw [iteratedDeriv_fixedTotalOrdinaryCoeff_logCollision]
  split_ifs
  · have h := measurable_ordinaryScaleDerivative A c
      (by omega : 2 ≤ 2+a) (by omega : 2 ≤ 2+b) (2+a+(2+b)) order i j
    have hActive : Measurable (fun z : SpectatorShells a b n =>
        ((logMassOfLogCollision c x), (spectatorActiveShell a n z.1, spectatorActiveShell b n z.2))) :=
      measurable_const.prodMk
        (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
          ((measurable_spectatorActiveShell b n).comp measurable_snd))
    have hU := (measurable_fixedTotalSpinCoeff unitOccupationTotal_future r
      (appendSpins b n j k)).comp
      (measurable_snd : Measurable (Prod.snd : SpectatorShells a b n → _))
    have hV := (measurable_fixedTotalSpinCoeff unitOccupationTotal_future l
      (appendSpins a n i k)).comp
      (measurable_fst : Measurable (Prod.fst : SpectatorShells a b n → _))
    have hPrice : Measurable (fun _ : SpectatorShells a b n => ((1/2 : ℝ)^order)) := measurable_const
    exact hPrice.smul (((Complex.continuous_conj.measurable.comp hU).mul
      (h.comp hActive)).mul hV)
  · exact measurable_const

end QG.Scalar.Scattering
