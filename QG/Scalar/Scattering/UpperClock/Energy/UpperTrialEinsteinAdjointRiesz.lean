import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinAdjointForm
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

/-! The original and permuted Riesz contractions give the same
unweighted trilinear pairing. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Boson.WhiteSymbol
open private strongWeight strongWeight_pos shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinCubicBound trialEinsteinCubicBound_pos trialEinsteinCubicCoefficient_measurable
  trialEinsteinCubicCoefficient_bound trialEinsteinStrongForm trialEinsteinStrongSymbol
  trialStrongRieszBilinear trialStrongRieszBilinear_inner from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear
open private trialShearSpin_integrable_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearForm
open private spinTriple_slots from QG.Boson.WhiteSymbol.Symmetry

private abbrev H := ↥realFrameSpace

def trialShearPairWeight (k : Space3) : ℝ := (strongWeight k ^ 2)⁻¹

private theorem shearShell_relabel (σ : Equiv.Perm (Fin 3)) (k : Shell 3) :
    k ∘ σ ∈ shearShell ↔ k ∈ shearShell := by
  have hs : (k ∘ σ) 0 + (k ∘ σ) 1 + (k ∘ σ) 2 = k 0 + k 1 + k 2 := by
    simpa only [Fin.sum_univ_three, Function.comp_apply] using (Equiv.sum_comp σ k)
  change ((k ∘ σ) 0 + (k ∘ σ) 1 + (k ∘ σ) 2 = 0 ∧ ∀ j, (k ∘ σ) j ≠ 0) ↔ _
  rw [hs]
  constructor
  · intro ⟨h, hn⟩
    exact ⟨h, fun j => by simpa using hn (σ.symm j)⟩
  · rintro ⟨h, hne⟩
    exact ⟨h, fun j => hne (σ j)⟩

private def trialEinsteinPermutedSymbol (c : Constants) (σ : Equiv.Perm (Fin 3)) :
    Shell 3 → Spins 3 → ℂ :=
  trialStrongAdjointSymbol (σ 2) (rotate (trialEinsteinCubicCoefficient c) σ)

private theorem trialEinsteinPermutedSymbol_measurable (c : Constants) (σ : Equiv.Perm (Fin 3))
    (a : Spins 3) : Measurable (fun k => trialEinsteinPermutedSymbol c σ k a) :=
  trialStrongAdjointSymbol_measurable _
    (measurable_rotate (trialEinsteinCubicCoefficient_measurable c) σ) a

private theorem trialEinsteinPermutedSymbol_bound (c : Constants) (σ : Equiv.Perm (Fin 3))
    (k : Shell 3) (a : Spins 3) (s : Fin 3) (hmin : ∀ j, ‖k s‖ ≤ ‖k j‖) :
    ‖trialEinsteinPermutedSymbol c σ k a‖ ≤ 24 * trialEinsteinCubicBound c * trialShearLegWeight (k s) := by
  apply trialStrongAdjointSymbol_bound (trialEinsteinCubicBound_pos c).le _ _ _ _ _ hmin
  intro q hq b
  have h := trialEinsteinCubicCoefficient_bound c (q ∘ σ) (fun j => hq (σ j)) (b ∘ σ)
  change ‖rotate (trialEinsteinCubicCoefficient c) σ q b‖ ≤
    trialEinsteinCubicBound c * (∑ j, ‖q (σ j)‖) / ∏ j, ‖q (σ j)‖ at h
  rwa [Equiv.sum_comp σ (fun j => ‖q j‖), Equiv.prod_comp σ (fun j => ‖q j‖)] at h

private theorem trialEinsteinPermutedSymbol_weight (c : Constants) (σ : Equiv.Perm (Fin 3))
    (k : Shell 3) (a : Spins 3) :
    trialEinsteinPermutedSymbol c σ k a * (trialShearPairWeight (k 2) : ℂ) =
      rotate (trialEinsteinStrongSymbol c) σ k a * (trialShearPairWeight (k (σ 2)) : ℂ) := by
  by_cases hk : k ∈ shearShell
  · have hk' := (shearShell_relabel σ k).2 hk
    have hw : strongWeight (k (σ 0)) * strongWeight (k (σ 1)) * strongWeight (k (σ 2)) =
        strongWeight (k 0) * strongWeight (k 1) * strongWeight (k 2) := by
      simpa only [Fin.prod_univ_three] using Equiv.prod_comp σ (fun j => strongWeight (k j))
    have hc (q : Shell 3) (o : Fin 3) :
        ‖q o‖ * strongWeight (q 2) / (strongWeight (q 0) * strongWeight (q 1)) *
          trialShearPairWeight (q 2) =
        ‖q o‖ / (strongWeight (q 0) * strongWeight (q 1) * strongWeight (q 2)) := by
      unfold trialShearPairWeight
      field_simp [(strongWeight_pos (q 0)).ne', (strongWeight_pos (q 1)).ne',
        (strongWeight_pos (q 2)).ne']
    unfold trialEinsteinPermutedSymbol trialStrongAdjointSymbol trialEinsteinStrongSymbol
      trialStrongShearSymbol rotate
    simp only [indicator_of_mem hk, indicator_of_mem hk', Function.comp_apply]
    have h := hc (k ∘ σ) 2
    simp only [Function.comp_apply] at h
    rw [mul_right_comm, mul_right_comm
      (↑(‖k (σ 2)‖ * strongWeight (k (σ 2)) /
        (strongWeight (k (σ 0)) * strongWeight (k (σ 1)))) : ℂ)]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, hc, h, hw]
  · have hk' := mt (shearShell_relabel σ k).1 hk
    simp [trialEinsteinPermutedSymbol, trialStrongAdjointSymbol, trialEinsteinStrongSymbol,
      trialStrongShearSymbol, rotate, indicator_of_notMem hk, indicator_of_notMem hk']

private def trialEinsteinPermutedForm (c : Constants) (σ : Equiv.Perm (Fin 3)) : H [×3]→L[ℝ] ℝ :=
  trialShearAdjointForm (trialEinsteinPermutedSymbol_measurable c σ)
    (trialShearLegWeight_memLp.const_mul (24 * trialEinsteinCubicBound c))
    (fun k => mul_nonneg (mul_nonneg (by norm_num) (trialEinsteinCubicBound_pos c).le)
      (trialShearLegWeight_nonneg k)) (trialEinsteinPermutedSymbol_bound c σ)

def trialEinsteinAdjointRiesz (c : Constants) (σ : Equiv.Perm (Fin 3)) : H →L[ℝ] H →L[ℝ] H :=
  (3 / (2 * Real.sqrt 2) : ℝ) • trialStrongRieszBilinear (trialEinsteinPermutedForm c σ)

theorem trialEinsteinAdjointRiesz_inner (c : Constants) (σ : Equiv.Perm (Fin 3)) (u v w : H) :
    ⟪trialEinsteinAdjointRiesz c σ u v, w⟫_ℝ =
      (3 / (2 * Real.sqrt 2)) * trialEinsteinPermutedForm c σ ![u, v, w] := by
  rw [trialEinsteinAdjointRiesz]
  exact (real_inner_smul_left _ _ _).trans (congrArg (_ * ·)
    (trialStrongRieszBilinear_inner (trialEinsteinPermutedForm c σ) u v w))

private theorem weightedSpinTriple {K : Shell 3 → Spins 3 → ℂ} (a : Spins 3)
    (v : Fin 3 → H) (s : Fin 3) (u : H)
    (hu : frameRep u =ᵐ[volume] weightedAmp (frameRep (v s)) trialShearPairWeight) :
    spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
      (frameRep (Function.update v s u 0)) (frameRep (Function.update v s u 1))
      (frameRep (Function.update v s u 2)) =ᵐ[volume]
        spinTriple (a 0) (a 1) (a 2) (fun k => K k a * (trialShearPairWeight (k s) : ℂ))
          (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) := by
  filter_upwards [plane_leg_congr hu s] with p hp
  have he : ∀ j : Fin 3, frameRep (Function.update v s u j) (planeTriple p j) (a j) =
      (Function.update (fun j => frameRep (v j) (planeTriple p j) (a j)) s)
        ((trialShearPairWeight (planeTriple p s) : ℂ) * frameRep (v s) (planeTriple p s) (a s)) j := by
    intro j
    by_cases hj : j = s
    · subst j
      simp only [Function.update_self]
      exact congrFun hp (a s)
    · simp only [Function.update_of_ne hj]
  rw [spinTriple_slots K (fun j => frameRep (Function.update v s u j)),
    spinTriple_slots (fun k a => K k a * (trialShearPairWeight (k s) : ℂ)) (fun j => frameRep (v j))]
  simp_rw [he]
  fin_cases s <;> simp [Fin.prod_univ_three] <;> ring

/-- Moving the two physical deweightings across the trilinear pairing
preserves the value on the conserving plane. -/
theorem trialEinsteinAdjoint_form_eq (c : Constants) (σ : Equiv.Perm (Fin 3))
    (v : Fin 3 → H) (u w : H)
    (hu : frameRep u =ᵐ[volume] weightedAmp (frameRep (v 2)) trialShearPairWeight)
    (hw : frameRep w =ᵐ[volume] weightedAmp (frameRep (v (σ 2))) trialShearPairWeight) :
    trialEinsteinPermutedForm c σ (Function.update v 2 u) =
      trialEinsteinStrongForm c (Function.update v (σ 2) w ∘ σ) := by
  let K := trialEinsteinStrongSymbol c
  let K' := trialEinsteinPermutedSymbol c σ
  let F (j : Fin 3) := frameRep (Function.update v (σ 2) w (σ j))
  have hI (a : Spins 3) : Integrable
      (spinTriple (a 0) (a 1) (a 2) (fun k => K k a) (F 0) (F 1) (F 2)) := by
    exact (trialShearSpin_integrable_bound
      (trialStrongShearSymbol_measurable (trialEinsteinCubicCoefficient_measurable c) a)
      (trialShearLegWeight_memLp.const_mul (16 * trialEinsteinCubicBound c))
      (fun k => mul_nonneg (mul_nonneg (by norm_num) (trialEinsteinCubicBound_pos c).le)
        (trialShearLegWeight_nonneg k))
      (fun k => by
        simpa only [mul_ite] using
          (trialStrongShearSymbol_bound (trialEinsteinCubicBound_pos c).le
            (trialEinsteinCubicCoefficient_bound c) k a))
      _ _ _ (frameRep_real _).1 (frameRep_real _).1 (frameRep_real _).1).1
  have he (j : Fin 3) : F (σ.symm j) = frameRep (Function.update v (σ 2) w j) := by simp [F]
  have hrot := integral_spinSum_rotate K F hI σ
  simp only [he] at hrot
  unfold trialEinsteinPermutedForm trialEinsteinStrongForm
  rw [trialShearAdjointForm_apply, trialShearStrongForm_apply]
  change _ = (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => K k a)
    (F 0) (F 1) (F 2) p).re
  rw [← hrot]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  apply integral_congr_ae
  filter_upwards [weightedSpinTriple (K := K') a v 2 u hu,
    weightedSpinTriple (K := rotate K σ) a v (σ 2) w hw] with p h₁ h₂
  rw [h₁, h₂]
  simp only [spinTriple, K, K', trialEinsteinPermutedSymbol_weight]

end QG.Scalar.Scattering
