import QG.Scalar.Fields.Newton.Angular.HighWordGrowth

/-! Pointwise cubic growth of the physical Sobolev energy. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (xNorm_nonneg)
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The derivative of the finite sum is bounded by the common word
derivative bound times the number of words. -/
theorem high_sobolev_growth_of_words {m : ℕ} {f : E → ℝ} {y : ℝ → Amp} {t P : ℝ}
    (hWord : ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
      ∃ d, HasDerivAt (fun s => newtonWordEnergy f a (y s)) d t ∧ |d| ≤ P) :
    ∃ d, HasDerivAt (fun s => newtonSobolevEnergy f m (y s)) d t ∧
      |d| ≤ (∑ n ∈ Finset.range (m + 1), (Fintype.card (Fin n → Axis) : ℝ)) * P := by
  classical
  let d (n : ℕ) (a : Fin n → Axis) : ℝ := if hn : n ≤ m then (hWord hn a).choose else 0
  have hd (n : ℕ) (hn : n ∈ Finset.range (m + 1)) (a : Fin n → Axis) :
      HasDerivAt (fun s => newtonWordEnergy f a (y s)) (d n a) t ∧ |d n a| ≤ P := by
    have hn' := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
    simpa only [d, dite_eq_left hn'] using (hWord hn' a).choose_spec
  refine ⟨∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, d n a, ?_, ?_⟩
  · unfold newtonSobolevEnergy
    exact HasDerivAt.fun_sum fun n hn => HasDerivAt.fun_sum fun a _ => (hd n hn a).1
  · calc
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ a : Fin n → Axis, |d n a| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum
          fun n _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ n ∈ Finset.range (m + 1), ∑ _ : Fin n → Axis, P :=
        Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun a _ => (hd n hn a).2
      _ = _ := by simp [Finset.sum_mul]

/-- A half-unit weak Hessian bound, its derivative in the actual velocity,
and the spatial row remainder imply cubic growth of the unchanged energy. -/
theorem high_sobolev_growth (m : ℕ) {D : ℝ} (hD : 0 < D) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ}, NewtonKernelPair f → ContDiff ℝ ∞ (newtonGradient f) →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t : ℝ}, t ∈ Icc (-T) T → X 2 (grad (y t)) →
      newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      HighRowWords m (y t) D (newtonGradient f) →
      (∀ u, weakNorm (fderiv ℝ (newtonGradient f) (newtonPoint (y t)) u) ≤ 1/2 * weakNorm u) →
      (∀ u, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) (newtonPoint (y t))
        ![newtonPoint (vectorField (grad (y t))), u]) ≤ D * xNorm m (y t) * weakNorm u) →
      ∃ d, HasDerivAt (fun s => newtonSobolevEnergy f m (y s)) d t ∧
        |d| ≤ C * xNorm m (y t) ^ 3 := by
  obtain ⟨K, hK, hWord⟩ := high_word_growth m hD
  let count := ∑ n ∈ Finset.range (m + 1), (Fintype.card (Fin n → Axis) : ℝ)
  have hCount : 0 ≤ count := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  refine ⟨(count + 1) * K, by positivity, ?_⟩
  intro f hp hSmooth ρ T y z grad hSol t ht hGradX hGrad hRows hNear hJet
  obtain ⟨d, hd, hBound⟩ := high_sobolev_growth_of_words
    (hWord hp hSmooth hSol ht hGradX hGrad hRows hNear hJet)
  refine ⟨d, hd, hBound.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (mul_nonneg hK.le (pow_nonneg (xNorm_nonneg m (y t)) 3))

end QG.Scalar.Fields
