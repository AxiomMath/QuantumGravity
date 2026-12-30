import QG.Scalar.Integration.Splitting.RegisteredSpeciesMotion
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation

/-! The physical incident and daughter cuts preserve active TT covariance. -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ENNReal

namespace QG.Scalar.Integration.RegisteredSpeciesMotion

open ScalarModel ScalarModel.BH QG.Scalar.Binding Boson Boson.Removal Fields Scattering
open RegisteredSpeciesConversion
open ScalarConversion (stageBand lowBand annulus stageLabels stageWeight)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private RowRotation.spinWeight_scalar_iff from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowRotation
open private pairSourceRegion_measurable pairTargetRegion_measurable
  from QG.Scalar.Integration.Splitting.RegisteredSpeciesConversion

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

private theorem norm_shell_leg (M : RadialMotion) {n : ℕ} (k : Shell n) (i : Fin n) :
    ‖M.shell n k i‖ = ‖k i‖ := by
  simp only [RadialMotion.shell, vacancyShellIsometry_apply, LinearIsometryEquiv.norm_map]

private theorem frequency_shell_leg (M : RadialMotion) (c : Constants) {n : ℕ} (k : Shell n)
    (i : Fin n) : frequency c (M.shell n k i) = frequency c (k i) :=
  congrArg (fun q : ℝ => c.length * q) (norm_shell_leg M k i)

private theorem spinMatrix_scalar_iff {M : RadialMotion} {c : Constants} {n : ℕ}
    {k : Shell n} {σ τ : Spins n} (h : spinMatrix M c k σ τ ≠ 0) (i : Fin n) :
    σ i = sc ↔ τ i = sc := by
  cases M with
  | rotate A hA => exact RowRotation.spinWeight_scalar_iff (vacancyLorentzRotation A hA).val h i
  | sign | mate | spatial =>
    have hEq : σ = τ := by
      by_contra hNe
      exact h (by simp [spinMatrix, hNe])
    rw [hEq]

private theorem shell_ae_of_modes_ae {n : ℕ} {P : Modes n → Prop} (h : ∀ᵐ p ∂dm n, P p) :
    ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n, P (k,σ) :=
  (Measure.ae_ae_of_ae_prod h).mono fun _ h => ae_count_iff.mp h

private theorem hardModeCut_motion (M : RadialMotion) (c : Constants) {n : ℕ}
    {A : Set (Modes n)} (hA : MeasurableSet A)
    (hInvariant : ∀ (k : Shell n) (σ τ : Spins n),
      spinMatrix M c (c.hbar • k) σ τ ≠ 0 → ((M.shell n k,σ) ∈ A ↔ (k,τ) ∈ A)) :
    TransferMotion M c (hardModeCut hA) := by
  intro u u' hu
  have hRead (v : Lp ℂ 2 (dm n)) : ∀ᵐ k : Shell n ∂volume, ∀ σ : Spins n,
      hardModeCut hA v (k,σ) = A.indicator v (k,σ) :=
    shell_ae_of_modes_ae (hardModeCut_ae hA v)
  filter_upwards [hu, hRead u, (M.shell_preserving n).quasiMeasurePreserving.ae (hRead u')] with
    k hMotion hIn hOut
  intro σ
  rw [hOut σ]
  by_cases hMem : (M.shell n k,σ) ∈ A
  · rw [indicator_of_mem hMem, hMotion σ]
    refine Finset.sum_congr rfl fun τ _ => ?_
    by_cases hSpin : spinMatrix M c (c.hbar • k) σ τ = 0
    · simp only [hSpin, zero_mul]
    · rw [hIn τ, indicator_of_mem ((hInvariant k σ τ hSpin).mp hMem)]
  · rw [indicator_of_notMem hMem]
    symm
    refine Finset.sum_eq_zero fun τ _ => ?_
    by_cases hSpin : spinMatrix M c (c.hbar • k) σ τ = 0
    · simp only [hSpin, zero_mul]
    · have hNot : (k,τ) ∉ A := fun h => hMem ((hInvariant k σ τ hSpin).mpr h)
      rw [hIn τ, indicator_of_notMem hNot, map_zero, mul_zero]

private theorem pairSourceCut_motion (M : RadialMotion) (c : Constants) (a B : ℝ) (j : ℕ) :
    TransferMotion M c (pairSourceCut c a B j) := by
  apply hardModeCut_motion M c (pairSourceRegion_measurable c a B j)
  intro k σ τ hSpin
  simp only [pairSourceRegion, mem_ofPred_eq, stageBand, mem_inter_iff,
    lowBand, norm_shell_leg, frequency_shell_leg, ne_eq, spinMatrix_scalar_iff hSpin, iff_self]

private theorem pairTargetCut_motion (M : RadialMotion) (c : Constants) (a B : ℝ) (j : ℕ) :
    TransferMotion M c (pairTargetCut c a B j) := by
  apply hardModeCut_motion M c (pairTargetRegion_measurable c a B j)
  intro k σ τ hSpin
  simp only [pairTargetRegion, mem_ofPred_eq, annulus,
    norm_shell_leg, frequency_shell_leg, ne_eq, spinMatrix_scalar_iff hSpin, iff_self]

private theorem stagePairTransfer_wave
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2)) (c : Constants) (a B : ℝ)
    (v : Lp ℂ 2 (dm 1)) :
    ∀ᵐ k : Shell 2 ∂volume, ∀ σ : Spins 2,
      stagePairTransfer D c a B v (k,σ) =
        ∑ j ∈ stageLabels B, (stageWeight B j : ℂ) * pairDyad D c a B j v (k,σ) := by
  refine shell_ae_of_modes_ae (P := fun p : Modes 2 =>
    stagePairTransfer D c a B v p =
      ∑ j ∈ stageLabels B, (stageWeight B j : ℂ) * pairDyad D c a B j v p) ?_
  simp only [stagePairTransfer, _root_.sum_apply, _root_.smul_apply,
    RCLike.real_smul_eq_coe_smul (K := ℂ)]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hWeights : ∀ᵐ p ∂dm 2, ∀ j : ℕ,
      ((stageWeight B j : ℂ) • pairDyad D c a B j v) p =
        (stageWeight B j : ℂ) * pairDyad D c a B j v p :=
    ae_all_iff.mpr fun j => Lp.coeFn_smul (stageWeight B j : ℂ) _
  filter_upwards [hWeights] with p hp
  exact Finset.sum_congr rfl fun j _ => hp j

/-- The staged TT transfer inherits each radial-motion law from the
uncut geometric dyad transfers, with both physical cuts retained. -/
theorem stagePairTransfer_motion
    (D : ℕ → Lp ℂ 2 (dm 1) →L[ℂ] Lp ℂ 2 (dm 2)) (c : Constants) (a B : ℝ)
    (M : RadialMotion) (hD : ∀ j, TransferMotion M c (D j)) :
    TransferMotion M c (stagePairTransfer D c a B) := by
  intro u u' hu
  have hDyads (j : ℕ) : ModeRead M c (pairDyad D c a B j u) (pairDyad D c a B j u') :=
    pairTargetCut_motion M c a B j (hD j (pairSourceCut_motion M c a B j hu))
  filter_upwards [stagePairTransfer_wave D c a B u,
    (M.shell_preserving 2).quasiMeasurePreserving.ae (stagePairTransfer_wave D c a B u'),
    ae_all_iff.mpr hDyads] with k hIn hOut hMotion
  intro σ
  rw [hOut σ]
  simp only [hMotion, hIn, _root_.map_sum, map_mul, M.scalar_real, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun j _ => by ring

end QG.Scalar.Integration.RegisteredSpeciesMotion
