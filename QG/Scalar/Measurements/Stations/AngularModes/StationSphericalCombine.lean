import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalBlocks

/-! Pairing of finite sums in spherical degree blocks. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null
open scoped ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.Boson
open private pair_sum_right from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalPhysicalReflection

set_option autoImplicit false

private theorem stationSpherical_pair_sums {α β : Type} [Fintype α] [Fintype β]
    (x : α → Amp) (y : β → Amp) (hx : ∀ i, Amplitude (x i)) (hy : ∀ j, Amplitude (y j)) :
    pairAmp (∑ i, x i) (∑ j, y j) = ∑ i, ∑ j, pairAmp (x i) (y j) := by
  have hY : Amplitude (∑ j, y j) := (pair_sum_right Finset.univ zero_amplitude y hy).1
  rw [← pair_conj, (pair_sum_right Finset.univ hY x hx).2, map_sum]
  simp only [pair_conj]
  exact Finset.sum_congr rfl fun i _ => (pair_sum_right Finset.univ (hx i) y hy).2

/-- Orthogonal real coefficient lists give zero complex pairing within the
same degree, and distinct degrees pair to zero for all coefficient lists. -/
theorem stationSpherical_combine (H : Harmonics) {l k : ℕ}
    (x : Fin (2*l+1) → Amp) (y : Fin (2*k+1) → Amp)
    (hx : ∀ i, Amplitude (x i)) (hy : ∀ j, Amplitude (y j))
    (hX : ∀ i (R : QG.Scalar.Binding.VacancyRotation), QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (x i) =ᵐ[volume]
      ∑ a, QG.Scalar.Microscopic.partnerAngularRotation H l R.val i a • x a)
    (hY : ∀ j (R : QG.Scalar.Binding.VacancyRotation), QG.Scalar.Laboratory.facePastRotateAmp R.val.symm (y j) =ᵐ[volume]
      ∑ a, QG.Scalar.Microscopic.partnerAngularRotation H k R.val j a • y a)
    (v : Fin (2*l+1) → ℝ) (w : Fin (2*k+1) → ℝ)
    (hvw : ∀ h : l = k, ∑ i, v i * w (Fin.cast (congrArg (fun n => 2*n+1) h) i) = 0) :
    pairAmp (∑ i, v i • x i) (∑ j, w j • y j) = 0 := by
  obtain ⟨c,hBlock⟩ := stationSpherical_blocks H x y hx hy hX hY
  have hxv (i : Fin (2*l+1)) : Amplitude (v i • x i) := by
    simpa only [Complex.coe_smul] using amplitude_smul (v i : ℂ) (hx i)
  have hyw (j : Fin (2*k+1)) : Amplitude (w j • y j) := by
    simpa only [Complex.coe_smul] using amplitude_smul (w j : ℂ) (hy j)
  rw [stationSpherical_pair_sums _ _ hxv hyw]
  simp only [← Complex.coe_smul, pair_smul_left, pair_smul_right, Complex.conj_ofReal,
    hBlock, ← mul_assoc]
  by_cases hlk : l = k
  · subst k
    have hDot : (∑ i, v i * w i) = 0 := by simpa using hvw rfl
    calc
      _ = ∑ i, ((v i : ℂ) * (w i : ℂ)) * c := by
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_eq_single i]
        · simp [mul_comm]
        · intro j _ hji
          have hvji : i.val ≠ j.val := fun h => hji (Fin.ext h.symm)
          simp [hvji]
        · simp
      _ = 0 := by
        have hDotComplex := congrArg Complex.ofReal hDot
        simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_zero] at hDotComplex
        rw [← Finset.sum_mul, hDotComplex, zero_mul]
  · simp [hlk]

end QG.Scalar.Measurements.Stations
