import QG.Scalar.Fields.SplitStress.LabSplitOrdinaryForm

/-! Coherent entries of the ordinary split form at a finite bump stage. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (centerBump)
open private normalizedProfile_norm_le normalizedProfile_continuous translationPhase_continuous
  from QG.Scalar.Fields.SplitStress.LabSplitPhases

set_option autoImplicit false
set_option maxHeartbeats 1000000

private theorem labSplitMixedPair_memLp (c : Constants) (R : Smoothing) (h : Mat3)
    (i j : Index) {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (n : ℕ) :
    MemLp (labSplitMixedPair c R h i j sc sc ρ r n) 2 volume := by
  let a (i : Index) (k : Space3) :=
    amplitude c.hbar (labSplitAxes c h (labSplitBump R n 0) i) k sc
  let K (p : MomentumPair) := a i p.1 * conj (a j p.2)
  let M (p : MomentumPair) :=
    labSplitTranslationPhase (p.1 - p.2) r * labSplitNormalizedProfile R (ρ • (p.1 - p.2)) *
      labSplitTimeFactor R ρ (‖p.1‖ - ‖p.2‖)
  have ha (i : Index) : MemLp (a i) 2 volume :=
    (amplitude_valid c.quantum (labSplitAxes c h (labSplitBump R n 0) i)).1 sc
  have hK : MemLp K 2 volume := by
    apply (memLp_two_iff_integrable_sq_norm
      ((ha i).aestronglyMeasurable.comp_fst.mul
        (Complex.continuous_conj.comp_aestronglyMeasurable (ha j).aestronglyMeasurable.comp_snd))).mpr
    simpa only [K, Pi.mul_apply, norm_mul, Complex.norm_conj, mul_pow] using
      ((ha i).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).mul_prod
        ((ha j).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hM : Continuous M := by
    have hDiff : Continuous (fun p : MomentumPair => p.1 - p.2) := continuous_fst.sub continuous_snd
    have hScale : Continuous (fun p : MomentumPair => ρ • (p.1 - p.2)) := by fun_prop
    exact (((translationPhase_continuous r).comp hDiff).mul
      ((normalizedProfile_continuous R).comp hScale)).mul
      ((labSplitTimeFactor_continuous R hρ).comp (continuous_fst.norm.sub continuous_snd.norm))
  have hEq (p : MomentumPair) : labSplitMixedPair c R h i j sc sc ρ r n p = K p * M p := by
    have hZero (k : Space3) : labSplitTranslationPhase k 0 = 1 := by
      simp [labSplitTranslationPhase]
    unfold labSplitMixedPair
    simp_rw [labSplitAxes_amplitude, map_mul]
    have hInt :
        (∫ b, (centerBump R ρ r b : ℂ) *
          (labSplitY c h i p.1 sc * transform (labSplitBump R n b) p.1) *
          (conj (labSplitY c h j p.2 sc) * conj (transform (labSplitBump R n b) p.2))) =
          (labSplitY c h i p.1 sc * conj (labSplitY c h j p.2 sc)) *
            ∫ b, (centerBump R ρ r b : ℂ) * transform (labSplitBump R n b) p.1 *
              conj (transform (labSplitBump R n b) p.2) := by
      rw [← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun b => by ring)
    rw [hInt, labSplitMixed_centerFactor R hρ]
    simp only [K, M, a, labSplitBumpAxes_amplitude, hZero, mul_one, map_mul]
    ring
  rw [funext hEq]
  refine hK.mono (hK.aestronglyMeasurable.mul hM.measurable.aestronglyMeasurable) (ae_of_all _ ?_)
  intro p
  have hBound : ‖M p‖ ≤ 1 := by
    simp only [M, norm_mul, labSplitTranslationPhase_norm, one_mul]
    simpa only [one_mul] using mul_le_mul (normalizedProfile_norm_le R _)
      (labSplitTimeFactor_norm_le_one R hρ _) (norm_nonneg _) zero_le_one
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) hBound

/-- At each finite stage the two scalar mixed coefficients and the two scalar
same-sign coefficients are single momentum-pair integrals against the
incident coherent amplitudes, with the original Fock overlap. -/
theorem labSplitOrdinaryForm_coherent {H : Hilbert} (S : Sectors H)
    (c : Constants) (R : Smoothing) (h : Mat3) (i j : Index)
    {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (n : ℕ)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let M (i j : Index) : ℂ := ∫ p : MomentumPair,
      labSplitMixedPair c R h i j sc sc ρ r n p * conj (f p.1 sc) * g p.2 sc
    let P (i j : Index) : ℂ := ∫ p : MomentumPair,
      labSplitOrdinaryCreation c R h i j sc sc ρ r n p * conj (f p.1 sc) * conj (f p.2 sc)
    let A (i j : Index) : ℂ := ∫ p : MomentumPair,
      labSplitOrdinaryAnnihilation c R h i j sc sc ρ r n p * g p.1 sc * g p.2 sc
    labSplitOrdinaryForm S c R h i j ρ r n (S.expVec f) (S.expVec g) =
      ((M i j + M j i) - (P i j + A i j)) * Complex.exp (pairAmp f g) := by
  intro M P A
  obtain ⟨hP, _⟩ := labSplitOrdinaryCreation_tendsto c R h i j sc sc hρ r hh hclose
  obtain ⟨hA, _⟩ := labSplitOrdinaryAnnihilation_tendsto c R h i j sc sc hρ r hh hclose
  have hNormal {d e : ℕ} (hde : d + e = 2) {K : MomentumPair → ℂ} (hK : MemLp K 2 volume) :
      normal S (pairLift hde sc sc K) (S.expVec f) (S.expVec g) =
        symbol (pairLift hde sc sc K) f g * Complex.exp (pairAmp f g) :=
    normal_coherent S (pairLift_memLp hde sc sc hK) hf hg
  unfold labSplitOrdinaryForm
  rw [hNormal rfl (labSplitMixedPair_memLp c R h i j hρ r n),
    hNormal rfl (labSplitMixedPair_memLp c R h j i hρ r n), hNormal rfl (hP n), hNormal rfl (hA n)]
  simp_rw [symbol_pairLift, pairJoin_symm_11, pairJoin_symm_20, pairJoin_symm_02]
  simp [M, P, A, modeProd, Fin.prod_univ_two, mul_assoc]
  ring

end QG.Scalar.Fields
