import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledRawInput

/-! The occupation-row count comparison on the joint product measure. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal

/-- Apply the labelled-spectator comparison while integrating the unchanged
Cartesian active labels on any s-finite parameter measure. -/
theorem installedSpectator_product_count_integral
    {T : Type*} [MeasurableSpace T] {μ : Measure T} [SFinite μ]
    {V : Set Space3} (hV : MeasurableSet V) (s q : ℕ) {f : T × Modes (s+q) → ℂ}
    (hf : Integrable f (μ.prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q)))))
    (hSymm : ∀ e : Equiv.Perm (Fin (s+q)), ∀ᵐ z ∂μ.prod (dm (s+q)),
      f (z.1,(z.2.1 ∘ e,z.2.2 ∘ e)) = f z) :
    (∫ z, f z ∂μ.prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q)))) =
      ((s+q).choose s : ℂ) *
        ∫ z : T × Spectator s q, f (z.1,installedSpectatorJoin s q z.2)
          ∂μ.prod ((spectatorMeasure V s q).restrict (installedSpectatorCut V s q)) := by
  have hsubset : installedSpectatorPattern V (trialAnnularPattern s q) ⊆
      installedSpectatorCount V s (s+q) := fun z hz =>
    (congrArg Finset.card hz).trans (card_trialAnnularPattern s q)
  have hPat := hf.mono_measure (Measure.prod_mono le_rfl
    (Measure.restrict_mono_set (dm (s+q)) hsubset))
  have hJoined := ((MeasurePreserving.id μ).prod
    (installedSpectatorJoin_preserving hV s q)).integrable_comp_of_integrable hPat
  change Integrable (fun z : T × Spectator s q => f (z.1,installedSpectatorJoin s q z.2))
    (μ.prod ((spectatorMeasure V s q).restrict (installedSpectatorCut V s q))) at hJoined
  rw [integral_prod _ hf, integral_prod _ hJoined, ← integral_const_mul]
  apply integral_congr_ae
  have hSections (e : Equiv.Perm (Fin (s+q))) :
      ∀ᵐ t ∂μ, ∀ᵐ z ∂dm (s+q), f (t,(z.1 ∘ e,z.2 ∘ e)) = f (t,z) :=
    ae_ae_of_ae_prod (hSymm e)
  filter_upwards [hf.prod_right_ae, ae_all_iff.mpr hSections] with t hInt hSymm
  exact installedSpectator_count_integral hV s q hInt hSymm

private theorem installedRawRow_out (p n m : ℕ) :
    QuasiMeasurePreserving (fun z : (Modes p × Modes n) × Modes m => (z.1.1,z.2))
      (((dm p).prod (dm n)).prod (dm m)) ((dm p).prod (dm m)) :=
  MeasureTheory.QuasiMeasurePreserving.prodMap
    (quasiMeasurePreserving_fst (μ := dm p) (ν := dm n))
    (MeasurePreserving.id (dm m)).quasiMeasurePreserving

private theorem installedRawRow_in (p n m : ℕ) :
    QuasiMeasurePreserving (fun z : (Modes p × Modes n) × Modes m => (z.1.2,z.2))
      (((dm p).prod (dm n)).prod (dm m)) ((dm n).prod (dm m)) :=
  MeasureTheory.QuasiMeasurePreserving.prodMap
    (quasiMeasurePreserving_snd (μ := dm p) (ν := dm n))
    (MeasurePreserving.id (dm m)).quasiMeasurePreserving

/-- At a fixed position a seven-leg coefficient multiplies the two raw
endpoint waves on the same spectator list. -/
def installedRawRowIntegrand {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {p n m : ℕ} (K : Modes p → Modes n → ℂ) (v w : H.E)
    (z : (Modes p × Modes n) × Modes m) : ℂ :=
  K z.1.1 z.1.2 * conj (raw (F.wave (p+m) w) z.1.1 z.2) *
    raw (F.wave (n+m) v) z.1.2 z.2

/-- Replace the raw spectator count event by the active and inactive lists. The coefficient
depends on the active labels, and the two endpoint waves automatically supply the required
shared spectator symmetry. -/
theorem installedRawRow_count_integral {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (s q p n : ℕ)
    (K : Modes p → Modes n → ℂ) (v w : H.E)
    (hf : Integrable (installedRawRowIntegrand (m := s+q) F K v w)
      (((dm p).prod (dm n)).prod
        ((dm (s+q)).restrict (installedSpectatorCount V s (s+q))))) :
    (∫ z, installedRawRowIntegrand F K v w z
      ∂((dm p).prod (dm n)).prod ((dm (s+q)).restrict (installedSpectatorCount V s (s+q)))) =
      ((s+q).choose s : ℂ) *
        ∫ z : (Modes p × Modes n) × Spectator s q,
          installedRawRowIntegrand F K v w (z.1,installedSpectatorJoin s q z.2)
          ∂((dm p).prod (dm n)).prod
            ((spectatorMeasure V s q).restrict (installedSpectatorCut V s q)) := by
  refine installedSpectator_product_count_integral hV s q hf (fun e => ?_)
  filter_upwards [(installedRawRow_out p n (s+q)).ae (installedRaw_spectator_perm F p _ e w),
    (installedRawRow_in p n (s+q)).ae (installedRaw_spectator_perm F n _ e v)] with z ho hi
  change raw (F.wave (p+(s+q)) w) z.1.1 (z.2.1 ∘ e,z.2.2 ∘ e) = _ at ho
  change raw (F.wave (n+(s+q)) v) z.1.2 (z.2.1 ∘ e,z.2.2 ∘ e) = _ at hi
  simp only [installedRawRowIntegrand, ho, hi]

end QG.Scalar.Scattering.ParticleCalibration
