import QG.Scalar.Fields.Newton.Readings.NewtonReadForm
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadPairRate
import QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

/-! Symmetry and the two energy pairings of the Hessian of a physical reading. -/

noncomputable section

open scoped ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral QG.Scalar.Dynamics.Radiation
open private broad_real_smul_symmetric broad_anticommutator_symmetric
  from QG.Scalar.Dynamics.Radiation.SoftModes.SharpBroadSymmetry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The ordered Hessian is symmetric and has a uniform form price in
each of the two energy spectra. -/
theorem high_read_hessian (c : Constants) (p : ℕ) :
    let J := completedSectors.jointEnergy c.hbar 1
    let E := (completedSectors.fock c.hbar).energy
    ∃ C ≥ (0 : ℝ), ∀ {d : ℕ} (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ),
      ContDiff ℝ ∞ g → ∀ {D M : ℝ}, 0 ≤ D → 0 ≤ M → ‖iteratedFDeriv ℝ 2 g x‖ ≤ M →
      ∀ (u : Fin d → Amp) (B : Fin d → Module.End ℂ (movingEnergyCore J)),
        (∀ j, BroadLine c (u j) (B j)) →
        (∀ j, normAmp (weightAmp (labelWeight (p+1)) (u j)) ≤ D) →
        LinearMap.IsSymmetric (newtonReadLayer g x B 2) ∧
        ∀ G : Spectrum completedHilbert, G = J ∨ G = E →
          BroadImaginary J G p (newtonReadLayer g x B 2) ((d:ℝ)^2*M*C*D^2) := by
  intro J E
  obtain ⟨KJ,hKJ,hPairJ⟩ := broad_pair_rate c J p (Or.inl rfl)
  obtain ⟨KE,_,hPairE⟩ := broad_pair_rate c E p (Or.inr rfl)
  let K := max KJ KE
  have hK : 0 ≤ K := hKJ.trans (le_max_left _ _)
  have hPair (G : Spectrum completedHilbert) (hG : G = J ∨ G = E) : BroadPairRate c G p K := by
    rcases hG with rfl | rfl
    · intro f g A B hA hB
      exact (hPairJ hA hB).mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
    · intro f g A B hA hB
      exact (hPairE hA hB).mono (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _))
  refine ⟨K/2,by positivity,?_⟩
  intro d g x hg D M _ hM hJet u B hLine hD
  let coeff := newtonReadCoefficient g x 2
  have hSym : (iteratedFDeriv ℝ 2 g x).domDomCongr Fin.revPerm = iteratedFDeriv ℝ 2 g x :=
    isSymmSndFDerivAt_iff_iteratedFDeriv.mp (hg.contDiffAt.isSymmSndFDerivAt (by simp))
  have hCoeff (a : Fin 2 → Fin d) : coeff (a ∘ Fin.revPerm) = coeff a := by
    have h := DFunLike.congr_fun hSym (fun j => Pi.single (a j) 1)
    exact congrArg (fun z : ℝ => z / ((2 : ℕ).factorial : ℝ)) h
  have hSwap : (∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 0) * B (a 1))) =
      ∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 1) * B (a 0)) := by
    refine Fintype.sum_equiv (Fin.revPerm.arrowCongr (Equiv.refl (Fin d))) _ _ (fun a => ?_)
    change (coeff a : ℂ) • (B (a 0) * B (a 1)) =
      (coeff (a ∘ Fin.revPerm.symm) : ℂ) •
        (B (a (Fin.revPerm.symm 1)) * B (a (Fin.revPerm.symm 0)))
    rw [Fin.revPerm_symm, hCoeff a,
      show Fin.revPerm (1 : Fin 2) = 0 by decide, show Fin.revPerm (0 : Fin 2) = 1 by decide]
  let Q (a : Fin 2 → Fin d) := B (a 0) * B (a 1) + B (a 1) * B (a 0)
  have hLayer : newtonReadLayer g x B 2 =
      ((1 / 2 : ℝ) : ℂ) • ∑ a, (coeff a : ℂ) • Q a := by
    rw [newton_read_layer_two]
    change (∑ a : Fin 2 → Fin d, (coeff a : ℂ) • (B (a 0) * B (a 1))) = _
    simp only [Q, smul_add, Finset.sum_add_distrib, ← hSwap, ← add_smul]
    rw [show ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) = 1 by norm_num, one_smul]
  rw [hLayer]
  constructor
  · have hB (j : Fin d) : LinearMap.IsSymmetric (B j) := by
      obtain ⟨X,_,hX⟩ := (hLine j).action
      exact broad_graph_symmetric hX
    apply broad_real_smul_symmetric
    intro v z
    simp only [LinearMap.sum_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact broad_real_smul_symmetric (coeff a)
      (broad_anticommutator_symmetric (hB (a 0)) (hB (a 1))) v z
  · intro G hG
    have hTerm (a : Fin 2 → Fin d) :
        BroadImaginary J G p ((coeff a : ℂ) • Q a) (M*(K*D^2)) := by
      have hQ : BroadImaginary J G p (Q a) (K*D*D) :=
        BroadPairRate.mixed (hPair G hG) hK (hLine (a 0)) (hLine (a 1)) (hD (a 0)) (hD (a 1))
      refine (hQ.smul (coeff a)).mono ?_
      rw [mul_assoc K, ← pow_two]
      exact mul_le_mul_of_nonneg_right ((abs_newtonReadCoefficient_le g x 2 a).trans hJet)
        (mul_nonneg hK (sq_nonneg _))
    have hSum := BroadImaginary.sum Finset.univ (fun a _ => hTerm a)
    have hSize : (∑ _ : Fin 2 → Fin d, M*(K*D^2)) = (d:ℝ)^2*(M*(K*D^2)) := by simp
    rw [hSize] at hSum
    convert hSum.smul (1/2) using 1
    rw [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
    ring

end QG.Scalar.Fields
