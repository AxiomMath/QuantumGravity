import QG.Scalar.Measurements.NullFaces.Operators.FacePrefixOccupation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection

/-! Bandwise one-body completeness and the projection on surviving coherent vectors. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Boson
open private amplitude_offBand from QG.Scalar.Fields.Returns.Sharp.SharpReturnBandProjection
open private faceMomentumOccupation_keep_wave from QG.Scalar.Measurements.NullFaces.Operators.FaceModeTightness

variable {H : Hilbert} {hbar R a : ℝ}

private def faceHighMomentum (hbar R : ℝ) : Set Space3 :=
  {k | R < hbar * ‖k‖}

private theorem faceHighMomentum_measurable (hbar R : ℝ) :
    MeasurableSet (faceHighMomentum hbar R) :=
  measurableSet_lt measurable_const (by fun_prop)

/-- The sharp upper cut on an individual one-body amplitude. -/
def faceLowAmplitude (hbar R : ℝ) (f : Amp) : Amp := (faceHighMomentum hbar R)ᶜ.indicator f

theorem faceLowAmplitude_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (faceLowAmplitude hbar R f) :=
  amplitude_offBand (faceHighMomentum_measurable hbar R) hf

private theorem faceLowAmplitude_low (f : Amp) :
    ∀ᵐ k ∂volume, R < hbar * ‖k‖ → faceLowAmplitude hbar R f k = 0 := by
  refine ae_of_all _ fun k hk => ?_
  have hk' : k ∈ faceHighMomentum hbar R := hk
  exact Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hk') _

private theorem faceLowAmplitude_pair {f g : Amp}
    (hg : ∀ᵐ k ∂volume, R < hbar * ‖k‖ → g k = 0) :
    pairAmp g (faceLowAmplitude hbar R f) = pairAmp g f := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards [hg] with k hk
  by_cases hi : k ∈ faceHighMomentum hbar R
  · rw [hk hi]
    simp
  · rw [show faceLowAmplitude hbar R f k = f k from Set.indicator_of_mem hi _]

/-- A fixed retained list and a countable unused list in the low one-body
space. Completeness is the exact Hilbert expansion of each low amplitude
after subtracting its finite retained projection. -/
structure FaceBandwiseOneBody (hbar R a : ℝ) where
  retainedSize : ℕ
  retained : Fin retainedSize → Amp
  unused : ℕ → Amp
  retainedValid : ∀ i, Amplitude (retained i)
  unusedValid : ∀ j, Amplitude (unused j)
  retainedLow : ∀ i, ∀ᵐ k ∂volume, R < hbar * ‖k‖ → retained i k = 0
  unusedLow : ∀ j, ∀ᵐ k ∂volume, R < hbar * ‖k‖ → unused j k = 0
  retainedFloor : ∀ i, ∀ᵐ k ∂volume, hbar * ‖k‖ ≤ a → retained i k = 0
  orthonormal : ∀ i j : Fin retainedSize ⊕ ℕ,
    pairAmp (Sum.elim retained unused i) (Sum.elim retained unused j) = if i = j then 1 else 0
  complete : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, R < hbar * ‖k‖ → f k = 0) →
    HasSum (fun j => pairAmp (unused j) f • ampLp (unused j))
      (ampLp f - ampLp (faceFamilyAmplitude retained Finset.univ f))

private theorem faceBandwise_unused_orthonormal (M : FaceBandwiseOneBody hbar R a) :
    ∀ i j, pairAmp (M.unused i) (M.unused j) = if i = j then 1 else 0 := by
  intro i j
  simpa using M.orthonormal (.inr i) (.inr j)

private theorem faceLowAmplitude_remove {ι : Type*} {u : ι → Amp}
    (hLow : ∀ j, ∀ᵐ k ∂volume, R < hbar * ‖k‖ → u j k = 0) (s : Finset ι) (f : Amp) :
    faceLowAmplitude hbar R (f - faceFamilyAmplitude u s f) =ᵐ[volume]
      faceLowAmplitude hbar R f - faceFamilyAmplitude u s (faceLowAmplitude hbar R f) := by
  have hEq : faceFamilyAmplitude u s (faceLowAmplitude hbar R f) = faceFamilyAmplitude u s f := by
    unfold faceFamilyAmplitude
    apply Finset.sum_congr rfl
    intro j _
    rw [faceLowAmplitude_pair (hLow j)]
  have hAll : ∀ᵐ k ∂volume, ∀ j : s, R < hbar * ‖k‖ → u j k = 0 :=
    ae_all_iff.mpr fun j => hLow j
  rw [hEq]
  filter_upwards [hAll] with k hk
  by_cases hi : k ∈ faceHighMomentum hbar R
  · have hZero : faceFamilyAmplitude u s f k = 0 := by
      rw [faceFamilyAmplitude, Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro j hj
      rw [Pi.smul_apply, hk ⟨j, hj⟩ hi, smul_zero]
    simp only [faceLowAmplitude, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hi),
      Pi.sub_apply, hZero, sub_self]
  · simp only [faceLowAmplitude, Set.indicator_of_mem (Set.mem_compl hi), Pi.sub_apply]

private theorem faceMomentumCount_any (hbar R : ℝ) (n : ℕ) (k : Shell n) :
    (1 : ℝ) ≤ (faceMomentumCount hbar R).value n k ↔ ∃ j, k j ∈ faceHighMomentum hbar R := by
  constructor
  · contrapose!
    intro hn
    simp only [faceHighMomentum, Set.mem_ofPred_eq] at hn
    simp [faceMomentumCount, hn]
  · rintro ⟨j, hj⟩
    change R < hbar * ‖k j‖ at hj
    have h := Finset.single_le_sum
      (s := (Finset.univ : Finset (Fin n)))
      (f := fun i => if R < hbar * ‖k i‖ then (1 : ℝ) else 0)
      (fun i _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
    simpa only [ite_eq_left hj, faceMomentumCount] using h

/-- On a coherent column, removing the true high-frequency occupation
event cuts each one-body leg individually. -/
theorem faceMomentumOccupation_keep_coherent (F : Fock H hbar) {f : Amp} (hf : Amplitude f) :
    (1 - faceMomentumOccupation F R 1) (F.expVec f) = F.expVec (faceLowAmplitude hbar R f) := by
  apply (faceFockSectors F).ext
  intro n
  filter_upwards [faceMomentumOccupation_keep_wave F R 1 n (F.expVec f), F.exponential f hf n,
    F.exponential (faceLowAmplitude hbar R f) (faceLowAmplitude_valid hf) n] with k hk hExp hLow
  change F.wave n ((1 - faceMomentumOccupation F R 1) (F.expVec f)) k =
    F.wave n (F.expVec (faceLowAmplitude hbar R f)) k
  rw [hk, hExp, hLow]
  by_cases h : (1 : ℝ) ≤ (faceMomentumCount hbar R).value n k
  · rw [ite_eq_left h]
    obtain ⟨j, hj⟩ := (faceMomentumCount_any hbar R n k).mp h
    funext i
    have hProd : (∏ l, faceLowAmplitude hbar R f (k l) (i l)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ j)
      simp only [faceLowAmplitude, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hj),
        Pi.zero_apply]
    simp [exponentialSector, hProd]
  · rw [ite_eq_right h]
    have hAll (j : Fin n) : k j ∈ (faceHighMomentum hbar R)ᶜ :=
      Set.mem_compl (fun hj => h ((faceMomentumCount_any hbar R n k).mpr ⟨j, hj⟩))
    funext i
    simp only [exponentialSector, faceLowAmplitude, Set.indicator_of_mem (hAll _)]

private theorem faceCoherent_congr (F : Fock H hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (h : f =ᵐ[volume] g) : F.expVec f = F.expVec g := by
  apply (faceFockSectors F).ext
  intro n
  have ha : ∀ᵐ k : Shell n ∂volume, ∀ j, f (k j) = g (k j) :=
    ae_all_iff.mpr fun j => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) j).ae h
  filter_upwards [F.exponential f hf n, F.exponential g hg n, ha] with k hF hG hk
  change F.wave n (F.expVec f) k = F.wave n (F.expVec g) k
  rw [hF, hG]
  funext i
  simp only [exponentialSector, hk]

private theorem faceCoherent_tendsto (F : Fock H hbar) {ι : Type} {l : Filter ι}
    {u : ι → Amp} {f : Amp} (hu : ∀ j, Amplitude (u j)) (hf : Amplitude f)
    (h : Tendsto (fun j => ampLp (u j)) l (𝓝 (ampLp f))) :
    Tendsto (fun j => F.expVec (u j)) l (𝓝 (F.expVec f)) := by
  have h₁ := (Complex.continuous_exp.continuousAt.tendsto).comp (pair_tendsto hu hu hf hf h h)
  have h₂ := (Complex.continuous_exp.continuousAt.tendsto).comp
    (pair_tendsto hu (fun _ => hf) hf hf h tendsto_const_nhds)
  have h₃ := (Complex.continuous_exp.continuousAt.tendsto).comp
    (pair_tendsto (fun _ => hf) hu hf hf tendsto_const_nhds h)
  have hConv := (Complex.continuous_re.continuousAt.tendsto).comp
    ((h₁.sub h₂).sub (h₃.sub (tendsto_const_nhds (x := Complex.exp (pairAmp f f)))))
  have hNorm (j : ι) : ‖F.expVec (u j) - F.expVec f‖ ^ 2 =
      (Complex.exp (pairAmp (u j) (u j)) - Complex.exp (pairAmp (u j) f) -
        (Complex.exp (pairAmp f (u j)) - Complex.exp (pairAmp f f))).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), inner_sub_left, inner_sub_right, inner_sub_right,
      faceFock_exp_pair F (hu j) (hu j), faceFock_exp_pair F (hu j) hf,
      faceFock_exp_pair F hf (hu j), faceFock_exp_pair F hf hf, RCLike.re_to_complex]
  have hConv' : Tendsto (fun j => ‖F.expVec (u j) - F.expVec f‖ ^ 2) l (𝓝 0) := by
    simpa only [hNorm, sub_self, Complex.zero_re, Function.comp_def] using hConv
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simpa only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] using hConv'.sqrt

private theorem faceBandwise_retained_limit (M : FaceBandwiseOneBody hbar R a) {f : Amp}
    (hf : Amplitude f) (hLow : ∀ᵐ k ∂volume, R < hbar * ‖k‖ → f k = 0) :
    Tendsto (fun n => ampLp (f - faceFamilyAmplitude M.unused (Finset.range n) f)) atTop
      (𝓝 (ampLp (faceFamilyAmplitude M.retained Finset.univ f))) := by
  have hSum (n : ℕ) : ampLp (faceFamilyAmplitude M.unused (Finset.range n) f) =
      ∑ j ∈ Finset.range n, pairAmp (M.unused j) f • ampLp (M.unused j) := by
    rw [faceFamilyAmplitude, faceAmpLp_sum _ (fun j => amplitude_smul _ (M.unusedValid j))]
    simp_rw [ampLp_smul _ (M.unusedValid _)]
  have h := (M.complete f hf hLow).tendsto_sum_nat
  simpa only [ampLp_sub hf (faceFamilyAmplitude_valid M.unusedValid _ f), hSum, sub_sub_cancel] using
    (tendsto_const_nhds (x := ampLp f)).sub h

/-- The strong unused-mode limit followed by the high cut is the lift
of the retained one-body projection on every coherent vector. -/
theorem faceBandwise_surviving_coherent (F : Fock H hbar) (M : FaceBandwiseOneBody hbar R a)
    {f : Amp} (hf : Amplitude f) :
    (1 - faceMomentumOccupation F R 1)
        ((1 - (faceFamilyExhaustion F M.unused).wholeOccupation) (F.expVec f)) =
      F.expVec (faceFamilyAmplitude M.retained Finset.univ (faceLowAmplitude hbar R f)) := by
  let A := faceFamilyExhaustion F M.unused
  let B := 1 - faceMomentumOccupation F R 1
  let g := faceLowAmplitude hbar R f
  have hg : Amplitude g := faceLowAmplitude_valid hf
  have hKeep : Tendsto (fun n => (1 - A.finiteOccupation n) (F.expVec f)) atTop
      (𝓝 ((1 - A.wholeOccupation) (F.expVec f))) := by
    simpa only [sub_apply, one_apply_eq_self] using
      (tendsto_const_nhds (x := F.expVec f)).sub (A.strong (F.expVec f))
  have hStrong := B.continuous.continuousAt.tendsto.comp hKeep
  have hLimit := faceCoherent_tendsto F (fun n =>
      amplitude_sub hg (faceFamilyAmplitude_valid M.unusedValid (Finset.range n) g))
    (faceFamilyAmplitude_valid M.retainedValid Finset.univ g)
    (faceBandwise_retained_limit M hg (faceLowAmplitude_low f))
  apply tendsto_nhds_unique hStrong
  apply hLimit.congr
  intro n
  change _ = B ((1 - A.finiteOccupation n) (F.expVec f))
  rw [show A.finiteOccupation n = faceFamilyOccupation F M.unused (Finset.range n) from rfl,
    faceFamilyOccupation_keep_coherent F M.unusedValid _ (faceBandwise_unused_orthonormal M) hf]
  rw [show B = 1 - faceMomentumOccupation F R 1 from rfl,
    faceMomentumOccupation_keep_coherent F (amplitude_sub hf (faceFamilyAmplitude_valid M.unusedValid _ f))]
  exact faceCoherent_congr F (amplitude_sub hg (faceFamilyAmplitude_valid M.unusedValid _ g))
    (faceLowAmplitude_valid (amplitude_sub hf (faceFamilyAmplitude_valid M.unusedValid _ f)))
    (faceLowAmplitude_remove M.unusedLow (Finset.range n) f).symm

end QG.Scalar.Laboratory
