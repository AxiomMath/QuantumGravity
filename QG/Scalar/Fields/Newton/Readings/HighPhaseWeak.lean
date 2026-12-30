import QG.Scalar.Laboratory.Newton.Flow.NewtonWeakJet

/-! The linearized physical gradient and its derivative in the weak norm. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open QG.Scalar.Laboratory Scattering Geometry.Dirichlet
open private weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- One weak direction costs the weak Hessian price in the linearized
gradient and in its derivative. The linearized gradient is symmetric in
the physical pairing. -/
theorem high_phase_weak {F : E → ℝ} {x : E} {A B C : ℝ}
    (hPair : NewtonKernelPair F) (hJets : NewtonKernelJets 1 x F A B C) :
    (∀ v, weakNorm (fderiv ℝ (newtonGradient F) x v) ≤ C * weakNorm v) ∧
    (∀ v w, trialWeakPhasePair (fderiv ℝ (newtonGradient F) x v) w =
      trialWeakPhasePair (fderiv ℝ (newtonGradient F) x w) v) ∧
    ∀ u v, weakNorm (fderiv ℝ (fderiv ℝ (newtonGradient F)) x u v) ≤ C * ‖u‖ * weakNorm v := by
  refine ⟨?_, ?_, ?_⟩
  · intro v
    have h := newton_weak_jet (n := 1) hPair hJets (by decide) (by decide)
      (fun _ => v) 0 zero_le_one (fun j hj => (hj (Fin.eq_zero j)).elim)
    simpa only [iteratedFDeriv_one_apply, Nat.sub_self, pow_zero, mul_one] using h
  · intro v w
    have hTest (v w : E) :
        trialWeakPhasePair (fderiv ℝ (newtonGradient F) x v) w =
          fderiv ℝ (fderiv ℝ F) x v w := by
      let T := trialWeakPhasePair.flip w
      have he : T ∘ newtonGradient F = fun z => fderiv ℝ F z w :=
        funext fun z => DFunLike.congr_fun (hPair z).fderiv.symm w
      have hd := T.hasFDerivAt.comp x
        ((hJets.gradient.smooth.differentiable (by simp) x).hasFDerivAt)
      rw [he] at hd
      exact (DFunLike.congr_fun hd.fderiv v).symm.trans
        (newton_variation_fderiv hJets.value.smooth x v w)
    rw [hTest v w, hTest w v]
    exact (contDiff_infty.mp hJets.value.smooth 2).contDiffAt.isSymmSndFDerivAt (by norm_num) v w
  · intro u v
    have hv (j : Fin 2) (hj : j ≠ 1) : ‖(![u, v] : Fin 2 → E) j‖ ≤ ‖u‖ := by
      fin_cases j
      · exact le_rfl
      · exact (hj rfl).elim
    have h := newton_weak_jet (n := 2) hPair hJets (by decide) (by decide)
      ![u, v] 1 (norm_nonneg u) hv
    simpa [iteratedFDeriv_two_apply] using h

end QG.Scalar.Fields
