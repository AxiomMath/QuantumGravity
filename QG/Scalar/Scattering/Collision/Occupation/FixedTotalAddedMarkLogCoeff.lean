import QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot

/-! The logarithmic jets of the exact transported added mark in the common rest chart. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private scaleMark_future from QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot

private theorem logMassOfLogCollision_add (c : Constants) (x h : ℝ) :
    logMassOfLogCollision c (x+h) = logMassOfLogCollision c x + (1/2 : ℝ)*h := by
  unfold logMassOfLogCollision
  ring

theorem fixedTotalAddedMarkCoeff_rest_log_eq (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (y : ℝ)
    (z : SpectatorShells 0 1 n) :
    let p := spectatorActiveShell 0 n z.1
    let q := spectatorActiveShell 1 n z.2
    fixedTotalMarkedCoeff (fun pq => addedMarkSlot A c pq.1 pq.2 a i j) n i j k l r
        (Real.exp y,0) z =
      (Real.exp y) • (conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins 1 n j k)) *
        addedMarkSlot A c (Real.exp y • p) (Real.exp y • q) a i j *
        fixedTotalSpinCoeff (1,0) z.1 l (appendSpins 0 n i k)) := by
  intro p q
  unfold fixedTotalMarkedCoeff
  rw [shellAt_rest_dilation p (Real.exp_pos y), shellAt_rest_dilation q (Real.exp_pos y)]
  simp only [fixedTotalSpinCoeff_rest _ _ _ (Real.exp_pos y),
    invariantMass_rest _ (Real.exp_nonneg y), Complex.real_smul]
  ring

theorem iteratedDeriv_fixedTotalAddedMarkCoeff_logCollision (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (order : ℕ) (x : ℝ)
    (z : SpectatorShells 0 1 n)
    (hz : total (spectatorActiveShell 0 n z.1) ∈ futureCone) :
    let K (pq : Shell 2 × Shell 3) := addedMarkSlot A c pq.1 pq.2 a i j
    let J (pq : Shell 2 × Shell 3) := addedMarkRelativeLogSlot A c order pq.1 pq.2 a i j
    iteratedDeriv order (fun x => fixedTotalMarkedCoeff K n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z) x =
      ((1/2 : ℝ)^order) • fixedTotalMarkedCoeff J n i j k l r
        (Real.exp (logMassOfLogCollision c x),0) z := by
  intro K J
  let m := Real.exp (logMassOfLogCollision c x)
  let p := spectatorActiveShell 0 n z.1
  let q := spectatorActiveShell 1 n z.2
  let U := conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins 1 n j k))
  let V := fixedTotalSpinCoeff (1,0) z.1 l (appendSpins 0 n i k)
  let G (h : ℝ) :=
    Real.exp h • addedMarkSlot A c (Real.exp h • (m • p)) (Real.exp h • (m • q)) a i j
  have hm : 0 < m := Real.exp_pos _
  have hmp : total (m • p) ∈ futureCone := by
    rw [total_smul m hm.le]
    exact scaleMark_future hz hm
  have hG : ContDiff ℝ order G := contDiff_addedMarkLogSlot A c (m • p) (m • q) a i j hmp order
  let F (y : ℝ) := fixedTotalMarkedCoeff K n i j k l r (Real.exp (logMassOfLogCollision c y),0) z
  have he (h : ℝ) : F (h+x) = ((m : ℂ) * U * V) * G ((1/2 : ℝ)*h) := by
    change fixedTotalMarkedCoeff (fun pq => addedMarkSlot A c pq.1 pq.2 a i j) n i j k l r
      (Real.exp (logMassOfLogCollision c (h+x)),0) z = _
    rw [fixedTotalAddedMarkCoeff_rest_log_eq, add_comm h x, logMassOfLogCollision_add, Real.exp_add]
    change (m * Real.exp ((1/2 : ℝ)*h)) •
      (U * addedMarkSlot A c ((m * Real.exp ((1/2 : ℝ)*h)) • p)
        ((m * Real.exp ((1/2 : ℝ)*h)) • q) a i j * V) = _
    have hs (N : ℕ) (v : Shell N) :
        (m * Real.exp ((1/2 : ℝ)*h)) • v =
          Real.exp ((1/2 : ℝ)*h) • (m • v) := by rw [smul_smul, mul_comm]
    rw [hs _ p, hs _ q]
    simp only [G, Complex.real_smul, Complex.ofReal_mul]
    ring
  change iteratedDeriv order F x = _
  rw [← show iteratedDeriv order (fun h => F (h+x)) 0 = iteratedDeriv order F x by
    rw [iteratedDeriv_comp_add_const]; simp only [zero_add]]
  simp_rw [he]
  have hG' : ContDiff ℝ order (fun h => G ((1/2 : ℝ)*h)) := by
    change ContDiff ℝ order (G ∘ fun h : ℝ => (1/2 : ℝ)*h)
    exact hG.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_const_mul ((m : ℂ) * U * V) (hG'.contDiffAt (x := 0)),
    iteratedDeriv_comp_const_smul hG]
  simp only [mul_zero]
  change _ = ((1/2 : ℝ)^order) • fixedTotalMarkedCoeff J n i j k l r (m,0) z
  unfold fixedTotalMarkedCoeff
  rw [shellAt_rest_dilation p hm, shellAt_rest_dilation q hm]
  simp only [fixedTotalSpinCoeff_rest _ _ _ hm, invariantMass_rest _ hm.le]
  change _ = ((1/2 : ℝ)^order : ℝ) • ((m : ℂ) * U *
    addedMarkRelativeLogSlot A c order (m • p) (m • q) a i j * V)
  simp only [addedMarkRelativeLogSlot, ite_eq_left hmp, Complex.real_smul, G]
  ring

end QG.Scalar.Scattering
