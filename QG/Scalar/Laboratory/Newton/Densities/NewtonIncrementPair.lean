import QG.Scalar.Laboratory.Newton.Flow.NewtonGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonIncrements

/-! Homogeneous Taylor increments extend physical pairing to the whole strong phase. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

private abbrev E := ↥freeSpace

/-- A small ball supplies the physical representation of every partial-sum
derivative. Each homogeneous increment carries that representation to any
phase point by rescaling, and finite addition recovers the partial sum. -/
theorem newton_increment_pair {f : ℕ → E → ℝ} (h : NewtonIncrements 6 f)
    {r : ℝ} (hr : 0 < r) (hp : ∀ n x, ‖x‖ ≤ r → ∃ g, HasFDerivAt (f n) (trialWeakPhasePair g) x)
    (n : ℕ) (x : E) : HasFDerivAt (f n) (trialWeakPhasePair (newtonGradient (f n) x)) x := by
  have hSmall (k : ℕ) (y : E) (hy : ‖y‖ ≤ r) :
      ∃ g, HasFDerivAt (newtonIncrement f k) (trialWeakPhasePair g) y := by
    cases k with
    | zero => exact hp 0 y hy
    | succ k =>
      obtain ⟨g, hg⟩ := hp (k + 1) y hy
      obtain ⟨g', hg'⟩ := hp k y hy
      exact ⟨g - g', by simpa only [newtonIncrement, map_sub] using hg.sub hg'⟩
  let t := r / (‖x‖ + 1)
  have ht : 0 < t := div_pos hr (by positivity)
  let T : E →L[ℝ] E := t • ContinuousLinearMap.id ℝ E
  have hTx : ‖T x‖ ≤ r := by
    simp only [T, smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_of_nonneg ht.le]
    have hBound : t * ‖x‖ ≤ t * (‖x‖ + 1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ht.le
    exact hBound.trans_eq (div_mul_cancel₀ r (by positivity))
  have hGlobal (k : ℕ) : ∃ g, HasFDerivAt (newtonIncrement f k) (trialWeakPhasePair g) x := by
    obtain ⟨p, hCoeff⟩ := h k
    obtain ⟨g, hg⟩ := hSmall k (T x) hTx
    let b := (t ^ (k + 6))⁻¹
    have hb : b * t ^ (k + 6) = 1 := inv_mul_cancel₀ (pow_ne_zero _ ht.ne')
    have hScale : (fun z => b * newtonIncrement f k (T z)) = newtonIncrement f k := by
      funext z
      simp only [T, hCoeff, smul_apply, ContinuousLinearMap.id_apply]
      rw [ContinuousMultilinearMap.map_smul_univ, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, smul_eq_mul, ← mul_assoc, hb, one_mul]
    have hPair : b • (trialWeakPhasePair g).comp T = trialWeakPhasePair ((b * t) • g) := by
      ext v
      simp only [T, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        map_smul, smul_eq_mul, mul_assoc]
    have hd := (hg.comp x T.hasFDerivAt).const_mul b
    change HasFDerivAt (fun z => b * newtonIncrement f k (T z))
      (b • (trialWeakPhasePair g).comp T) x at hd
    rw [hScale, hPair] at hd
    exact ⟨_, hd⟩
  have hPartial (k : ℕ) : ∃ g, HasFDerivAt (f k) (trialWeakPhasePair g) x := by
    induction k with
    | zero => exact hGlobal 0
    | succ k ih =>
      obtain ⟨g, hg⟩ := hGlobal (k + 1)
      obtain ⟨g', hg'⟩ := ih
      have he : newtonIncrement f (k + 1) + f k = f (k + 1) := sub_add_cancel _ _
      refine ⟨g + g', ?_⟩
      rw [map_add, ← he]
      exact hg.add hg'
  obtain ⟨g, hg⟩ := hPartial n
  rw [newton_gradient_eq hg]
  exact hg

end QG.Scalar.Laboratory
