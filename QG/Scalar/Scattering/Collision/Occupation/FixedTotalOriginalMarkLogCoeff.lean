import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkLogSlot
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogCoeff

/-! The logarithmic jets of the exact transported original mark in the common rest chart. -/

noncomputable section
open MeasureTheory Set
open scoped Classical ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private shellAt_rest_dilation fixedTotalSpinCoeff_rest
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalRestOrdinaryLogJet
open private scaleMark_future from QG.Scalar.Scattering.Collision.Occupation.AddedMarkLogSlot

open private logMassOfLogCollision_add from QG.Scalar.Scattering.Collision.Occupation.FixedTotalAddedMarkLogCoeff
open private originalMarkWickSlot originalMarkWickSlot_eq_zero_or_originalMark
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOriginalMarkWick

/-- The literal logarithmic jets with the original scalar-spin conditions. -/
def originalMarkWickLogSlot (A : CollisionData) (c : Constants)
    (order : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3) (pq : Shell 2 × Shell 3) : ℂ :=
  match j a with
  | .inl (d,e) => if allScalar i ∧ (∀ b ≠ a, j b = sc) then
      (originalMarkRelativeLogSlot A c order pq.1 pq.2 a d e : ℂ) else 0
  | .inr _ => 0

theorem originalMarkWickLogSlot_zero (A : CollisionData) (c : Constants)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    originalMarkWickLogSlot A c 0 a i j = originalMarkWickSlot A c a i j := by
  funext pq
  unfold originalMarkWickLogSlot originalMarkWickSlot
  cases j a with
  | inl axes =>
    rcases axes with ⟨d,e⟩
    simp only [originalMarkRelativeLogSlot_zero]
  | inr u => rfl

private theorem originalMarkWickLogSlot_cases (A : CollisionData) (c : Constants)
    (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    (∀ k, originalMarkWickLogSlot A c k a i j = 0) ∨
      ∃ d e, ∀ k, originalMarkWickLogSlot A c k a i j =
        fun pq => (originalMarkRelativeLogSlot A c k pq.1 pq.2 a d e : ℂ) := by
  cases hj : j a with
  | inl v =>
    obtain ⟨d,e⟩ := v
    by_cases h : allScalar i ∧ (∀ b ≠ a, j b = sc)
    · exact Or.inr ⟨d,e,fun _ => funext fun pq => by simp only [originalMarkWickLogSlot,hj,ite_eq_left h]⟩
    · exact Or.inl (fun _ => funext fun pq => by simp only [originalMarkWickLogSlot,hj,ite_eq_right h,Pi.zero_apply])
  | inr _ => exact Or.inl (fun _ => funext fun pq => by simp only [originalMarkWickLogSlot,hj,Pi.zero_apply])

theorem measurable_originalMarkWickLogSlot (A : CollisionData) (c : Constants)
    (order : ℕ) (a : Fin 3) (i : Spins 2) (j : Spins 3) :
    Measurable (originalMarkWickLogSlot A c order a i j) := by
  rcases originalMarkWickLogSlot_cases A c a i j with h | ⟨d,e,h⟩
  · rw [h]
    exact measurable_const
  · rw [h]
    exact Complex.continuous_ofReal.measurable.comp (measurable_originalMarkRelativeLogSlot A c order a d e)

private theorem contDiff_originalMarkWickLogSlot (A : CollisionData) (c : Constants)
    (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hp : total p ∈ futureCone) (order : ℕ) :
    ContDiff ℝ order (fun h : ℝ => Real.exp h • originalMarkWickSlot A c a i j
      (Real.exp h • p, Real.exp h • q)) := by
  rcases originalMarkWickSlot_eq_zero_or_originalMark A c a i j with h | ⟨d,e,h⟩
  · simp only [h, Pi.zero_apply, smul_zero, contDiff_const]
  · simp only [h, Complex.real_smul, ← Complex.ofReal_mul]
    change ContDiff ℝ order (Complex.ofRealCLM ∘ (fun h : ℝ => Real.exp h *
      originalMark A c (Real.exp h • p) (Real.exp h • q) a d e))
    exact Complex.ofRealCLM.contDiff.comp (contDiff_originalMarkLogSlot A c p q a d e hp order)

private theorem originalMarkWickLogSlot_eq_iteratedDeriv (A : CollisionData) (c : Constants)
    (order : ℕ) (p : Shell 2) (q : Shell 3) (a : Fin 3) (i : Spins 2) (j : Spins 3)
    (hp : total p ∈ futureCone) :
    originalMarkWickLogSlot A c order a i j (p,q) =
      iteratedDeriv order (fun h : ℝ => Real.exp h • originalMarkWickSlot A c a i j
        (Real.exp h • p, Real.exp h • q)) 0 := by
  rcases originalMarkWickLogSlot_cases A c a i j with h | ⟨d,e,h⟩
  · have hzero := (originalMarkWickLogSlot_zero A c a i j).symm.trans (h 0)
    simp only [h,hzero,Pi.zero_apply,smul_zero,iteratedDeriv_fun_const_zero]
  · have hbase := (originalMarkWickLogSlot_zero A c a i j).symm.trans (h 0)
    simp only [originalMarkRelativeLogSlot_zero] at hbase
    simp only [h,hbase,originalMarkRelativeLogSlot,ite_eq_left hp,Complex.real_smul,← Complex.ofReal_mul]
    let F (h : ℝ) := Real.exp h * originalMark A c (Real.exp h • p) (Real.exp h • q) a d e
    change Complex.ofRealCLM (iteratedDeriv order F 0) =
      iteratedDeriv order (Complex.ofRealCLM ∘ F) 0
    simp only [iteratedDeriv]
    rw [Complex.ofRealCLM.iteratedFDeriv_comp_left
      (contDiff_originalMarkLogSlot A c p q a d e hp order).contDiffAt (by simp)]
    rfl

theorem fixedTotalOriginalMarkWickCoeff_rest_log_eq (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (y : ℝ)
    (z : SpectatorShells 0 1 n) :
    let p := spectatorActiveShell 0 n z.1
    let q := spectatorActiveShell 1 n z.2
    fixedTotalMarkedCoeff (originalMarkWickSlot A c a i j) n i j k l r
        (Real.exp y,0) z =
      (Real.exp y) • (conj (fixedTotalSpinCoeff (1,0) z.2 r (appendSpins 1 n j k)) *
        originalMarkWickSlot A c a i j (Real.exp y • p, Real.exp y • q) *
        fixedTotalSpinCoeff (1,0) z.1 l (appendSpins 0 n i k)) := by
  intro p q
  unfold fixedTotalMarkedCoeff
  rw [shellAt_rest_dilation p (Real.exp_pos y), shellAt_rest_dilation q (Real.exp_pos y)]
  simp only [fixedTotalSpinCoeff_rest _ _ _ (Real.exp_pos y),
    invariantMass_rest _ (Real.exp_nonneg y), Complex.real_smul]
  ring

theorem iteratedDeriv_fixedTotalOriginalMarkWickCoeff_logCollision (A : CollisionData) (c : Constants)
    (a : Fin 3) (n : ℕ) (i : Spins 2) (j : Spins 3) (k : Spins n)
    (l : Spins (2+(0+n))) (r : Spins (2+(1+n))) (order : ℕ) (x : ℝ)
    (z : SpectatorShells 0 1 n)
    (hz : total (spectatorActiveShell 0 n z.1) ∈ futureCone) :
    let K := originalMarkWickSlot A c a i j
    let J := originalMarkWickLogSlot A c order a i j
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
    Real.exp h • originalMarkWickSlot A c a i j (Real.exp h • (m • p), Real.exp h • (m • q))
  have hm : 0 < m := Real.exp_pos _
  have hmp : total (m • p) ∈ futureCone := by
    rw [total_smul m hm.le]
    exact scaleMark_future hz hm
  have hG : ContDiff ℝ order G := contDiff_originalMarkWickLogSlot A c (m • p) (m • q) a i j hmp order
  let F (y : ℝ) := fixedTotalMarkedCoeff K n i j k l r (Real.exp (logMassOfLogCollision c y),0) z
  have he (h : ℝ) : F (h+x) = ((m : ℂ) * U * V) * G ((1/2 : ℝ)*h) := by
    change fixedTotalMarkedCoeff (originalMarkWickSlot A c a i j) n i j k l r
      (Real.exp (logMassOfLogCollision c (h+x)),0) z = _
    rw [fixedTotalOriginalMarkWickCoeff_rest_log_eq, add_comm h x, logMassOfLogCollision_add, Real.exp_add]
    change (m * Real.exp ((1/2 : ℝ)*h)) •
      (U * originalMarkWickSlot A c a i j (((m * Real.exp ((1/2 : ℝ)*h)) • p),
        ((m * Real.exp ((1/2 : ℝ)*h)) • q)) * V) = _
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
    originalMarkWickLogSlot A c order a i j (m • p,m • q) * V)
  rw [originalMarkWickLogSlot_eq_iteratedDeriv A c order _ _ a i j hmp]
  simp only [Complex.real_smul, G]
  ring

end QG.Scalar.Scattering
