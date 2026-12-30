import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialCoarseTails
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialAtoms
import QG.Spectral.Atoms

/-! The first perturbation coefficient for the physical coarse boundary. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private coarseFreeResolution coarseFreeResolution_operator coarseFreeResolution_point
  coarseFreeEnergy_selfAdjoint coarseTrialEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

variable {c : Constants} (x : Realized c)

/-- The physical coarse trial admits one positive coefficient with the
exponential square budget and no spectral atom at its test boundary. -/
theorem exists_coarseTrialCoefficient_noAtom {b : ℝ} (hb : 0 < b) {C : Op x.H}
    (hC : IsSelfAdjoint C) :
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • (C*C)‖ ≤ Real.exp (-b) ∧
      (boundedSpectrum (coarseTrialEnergy x b C s) (coarseTrialEnergy_selfAdjoint x hb hC s)).P {b} = 0 := by
  let E := coarseFreeEnergy x b
  have hker (v : x.H.E) (he : E v = (b : ℂ) • v) : v = 0 := by
    let B := coarseFreeResolution x b
    have h : Graph B.operator v (b • v) := by
      rw [coarseFreeResolution_operator x hb, everywhereGraph]
      exact he
    have hv := (eigenProjection B b v).mp h
    exact hv.symm.trans ((lawZero B (measurableSet_singleton b) v).mp (coarseFreeResolution_point x hb v))
  let ε := Real.exp (-b) / (‖C*C‖+1)
  have hden : 0 < ‖C*C‖+1 := by positivity
  have hε : 0 < ε := div_pos (Real.exp_pos _) hden
  obtain ⟨s, hs, hEig⟩ := exists_trialPerturbation_noEigen
    (fun _ : Unit => E+C) (fun _ => (coarseFreeEnergy_selfAdjoint x hb).add hC) (fun _ => C)
    (fun _ => b) (fun _ v hCv hv => hker v (by
      change E v + C v = _ at hv
      simpa only [hCv, add_zero] using hv)) hε
  have hCost : ‖(s : ℂ) • (C*C)‖ ≤ Real.exp (-b) := by
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hs.1.le]
    calc
      s * ‖C*C‖ ≤ ε * ‖C*C‖ := mul_le_mul_of_nonneg_right hs.2.le (norm_nonneg _)
      _ ≤ ε * (‖C*C‖ + 1) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hε.le
      _ = Real.exp (-b) := div_mul_cancel₀ _ hden.ne'
  refine ⟨s, hs.1, hCost, ?_⟩
  apply ContinuousLinearMap.ext
  intro u
  let T := coarseTrialEnergy x b C s
  let R := boundedSpectrum T (coarseTrialEnergy_selfAdjoint x hb hC s)
  let v := R.P {b} u
  change v = 0
  have hm : MeasurableSet ({b} : Set ℝ) := measurableSet_singleton _
  have hf := R.inter {b} {b} hm hm
  rw [inter_self] at hf
  have hv : R.P {b} v = v := DFunLike.congr_fun hf.symm u
  have h := (eigenProjection R b v).mpr hv
  rw [boundedSpectrum_operator T _, everywhereGraph] at h
  apply hEig () v
  change E v + C v + (s : ℂ) • C.adjoint (C v) = (b : ℂ) • v
  rwa [hC.adjoint_eq]

variable {r ζ : ℝ} {C : ℕ → Op x.H} (S : TrialShellBounds x.F.energy C r ζ)

/-- At a sufficiently high coarse boundary one physical coefficient
simultaneously meets the exponential budget, the no-atom test and the
rounding tail criterion. -/
theorem exists_coarseShellTrial_roundingCoefficient {b : ℝ} (hb : 16 ≤ b) (hζ : ζ ≤ 1/200) :
    let hb₀ : 0 < b := by linarith
    let C₀ := S.compression (32*b)
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • (C₀*C₀)‖ ≤ Real.exp (-b) ∧
      (boundedSpectrum (coarseTrialEnergy x b C₀ s)
        (coarseTrialEnergy_selfAdjoint x hb₀ (S.compression_selfAdjoint _) s)).P {b} = 0 ∧
      let P := coarseTrialJointCut x hb₀ (S.compression_selfAdjoint (32*b)) s
      ‖(1 - P) * x.F.energy.P (Iio (b/2))‖ + ‖P * x.F.energy.P (Ici (2*b))‖ < 1/32 := by
  intro hb₀ C₀
  obtain ⟨s, hs, hCost, hAtom⟩ :=
    exists_coarseTrialCoefficient_noAtom x hb₀ (S.compression_selfAdjoint (32*b))
  exact ⟨s, hs, hCost, hAtom, coarseShellTrial_roundingTail_exp x S hb s hζ hCost⟩

end QG.Scalar.Scattering
