import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationInstalledMatrix
import QG.Boson.Removal.Modes

/-! Active and inactive scattering spectators as one physical raw removal list. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel Recognition FittedCartesianSymmetry Boson Removal
open private trialActivePattern_perm exists_trialPattern_perm from
  QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCount

/-- The active spectator cut already present in both installed endpoint waves. -/
def installedSpectatorCut (V : Set Space3) (s q : ℕ) : Set (Spectator s q) :=
  {z | z.1.2 ∈ trialLegSet V s}

/-- A fixed pattern of survivor momenta in the raw removal list. -/
def installedSpectatorPattern (V : Set Space3) {m : ℕ} (I : Finset (Fin m)) :
    Set (Modes m) :=
  Prod.fst ⁻¹' trialActivePattern V I

/-- The exact raw-survivor count event. -/
def installedSpectatorCount (V : Set Space3) (s m : ℕ) : Set (Modes m) :=
  {z | (trialActiveLegs V z.1).card = s}

/-- Concatenate the active spectators before the inactive spectators. -/
def installedSpectatorJoin (s q : ℕ) : Spectator s q ≃ᵐ Modes (s+q) :=
  MeasurableEquiv.prodAssoc.trans (MeasurableEquiv.prodComm.trans (joinEquiv s q))

theorem installedSpectatorJoin_apply {s q : ℕ} (z : Spectator s q) :
    installedSpectatorJoin s q z = Removal.join (z.1.2,z.2) z.1.1 := by
  exact joinEquiv_apply _

theorem installedSpectatorPattern_measurable {V : Set Space3} (hV : MeasurableSet V)
    {m : ℕ} (I : Finset (Fin m)) : MeasurableSet (installedSpectatorPattern V I) :=
  measurable_fst (trialActivePattern_measurable hV I)

private theorem installedTrials_join_preserving {V : Set Space3}
    (hV : MeasurableSet V) (s q : ℕ) :
    MeasurePreserving (joinEquiv s q)
      (((dm s).restrict (Prod.fst ⁻¹' trialLegSet V s)).prod
        ((dm q).restrict (Prod.fst ⁻¹' trialLegSet Vᶜ q)))
      ((dm (s+q)).restrict (installedSpectatorPattern V (trialAnnularPattern s q))) := by
  have hJoin : MeasurePreserving (joinEquiv s q) ((dm s).prod (dm q)) (dm (s+q)) := by
    rw [funext (fun z => joinEquiv_apply z)]
    exact join_preserving s q
  rw [prod_restrict]
  have hp : joinEquiv s q ⁻¹' installedSpectatorPattern V (trialAnnularPattern s q) =
      (Prod.fst ⁻¹' trialLegSet V s) ×ˢ (Prod.fst ⁻¹' trialLegSet Vᶜ q) := by
    ext z
    have h := Set.ext_iff.mp (trialAnnularAppend_preimage V s q) (z.1.1,z.2.1)
    simpa only [mem_preimage, joinEquiv_apply, installedSpectatorPattern, Removal.join,
      trialAnnularAppend_apply, mem_prod] using h
  rw [← hp]
  exact hJoin.restrict_preimage (installedSpectatorPattern_measurable hV _)

/-- The labelled measure after its active spectator cut is the raw measure on precisely one
choice of the active labels. -/
theorem installedSpectatorJoin_preserving {V : Set Space3}
    (hV : MeasurableSet V) (s q : ℕ) :
    MeasurePreserving (installedSpectatorJoin s q)
      ((spectatorMeasure V s q).restrict (installedSpectatorCut V s q))
      ((dm (s+q)).restrict (installedSpectatorPattern V (trialAnnularPattern s q))) := by
  let μ := (dm q).restrict (Prod.fst ⁻¹' trialLegSet Vᶜ q)
  let α := (volume : Measure (Shell s)).restrict (trialLegSet V s)
  let β : Measure (Spins s) := count
  let ν := (dm s).restrict (Prod.fst ⁻¹' trialLegSet V s)
  have hμ : μ = trialAnnularSpectators V q := by
    dsimp only [μ, dm]
    rw [show (Prod.fst ⁻¹' trialLegSet Vᶜ q : Set (Modes q)) = trialLegSet Vᶜ q ×ˢ univ by
      ext z; simp]
    change ((volume : Measure (Shell q)).prod (count : Measure (Spins q))).restrict
      (trialLegSet Vᶜ q ×ˢ univ) = _
    rw [← prod_restrict, restrict_univ]
    rfl
  have hν : α.prod β = ν := by
    dsimp only [α, β, ν, dm]
    rw [show (Prod.fst ⁻¹' trialLegSet V s : Set (Modes s)) = trialLegSet V s ×ˢ univ by
      ext z; simp, ← prod_restrict, restrict_univ]
  have hSource : (spectatorMeasure V s q).restrict (installedSpectatorCut V s q) =
      (μ.prod α).prod β := by
    rw [show installedSpectatorCut V s q =
      (((univ : Set (Modes q)) ×ˢ trialLegSet V s) ×ˢ (univ : Set (Spins s))) by
        ext z; simp [installedSpectatorCut]]
    change (((trialAnnularSpectators V q).prod (volume : Measure (Shell s))).prod
      (count : Measure (Spins s))).restrict
        (((univ : Set (Modes q)) ×ˢ trialLegSet V s) ×ˢ univ) = _
    rw [← prod_restrict, ← prod_restrict, restrict_univ, restrict_univ, hμ]
  rw [hSource]
  have hAssoc : MeasurePreserving
      (MeasurableEquiv.prodAssoc : ((Modes q × Shell s) × Spins s) ≃ᵐ _)
      ((μ.prod α).prod β) (μ.prod ν) := by
    rw [← hν]
    exact measurePreserving_prodAssoc μ α β
  exact (installedTrials_join_preserving hV s q).comp
    ((measurePreserving_swap (μ := μ) (ν := ν)).comp hAssoc)

private def installedModesPerm {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Modes m ≃ᵐ Modes m :=
  (shellPermHomeomorph e).toMeasurableEquiv.prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Component) e.symm)

private theorem installedModesPerm_apply {m : ℕ} (e : Equiv.Perm (Fin m)) (z : Modes m) :
    installedModesPerm e z = (z.1 ∘ e,z.2 ∘ e) := by
  apply Prod.ext
  · exact shellPermHomeomorph_apply e z.1
  · funext i
    change Equiv.piCongrLeft (fun _ => Component) e.symm z.2 i = _
    simp [Equiv.piCongrLeft_apply_eq_cast]

private theorem installedModesPerm_preserving {m : ℕ} (e : Equiv.Perm (Fin m)) :
    MeasurePreserving (installedModesPerm e) (dm m) (dm m) := by
  let E := MeasurableEquiv.piCongrLeft (fun _ => Component) e.symm
  have hCount : MeasurePreserving E (count : Measure (Spins m)) count := by
    refine ⟨E.measurable, ?_⟩
    apply Measure.ext_of_singleton
    intro i
    rw [E.measurableEmbedding.map_apply, show E ⁻¹' {i} = {E.symm i} by
      ext z
      change E z = i ↔ z = E.symm i
      exact ⟨fun h => E.injective (h.trans (E.apply_symm_apply i).symm),
        fun h => (congrArg E h).trans (E.apply_symm_apply i)⟩]
    simp
  have hShell : MeasurePreserving (shellPermHomeomorph e).toMeasurableEquiv volume volume := by
    change MeasurePreserving (shellPermHomeomorph e) volume volume
    rw [funext (shellPermHomeomorph_apply e)]
    exact shell_perm_preserving e
  exact hShell.prod hCount

private theorem installedSpectator_pattern_integral_perm {m : ℕ} {V : Set Space3}
    (hV : MeasurableSet V) (I : Finset (Fin m)) (e : Equiv.Perm (Fin m))
    {f : Modes m → ℂ} (he : ∀ᵐ z ∂dm m, f (z.1 ∘ e,z.2 ∘ e) = f z) :
    (∫ z in installedSpectatorPattern V I, f z ∂dm m) =
      ∫ z in installedSpectatorPattern V (I.map e.toEmbedding), f z ∂dm m := by
  have hp : installedModesPerm e ⁻¹' installedSpectatorPattern V I =
      installedSpectatorPattern V (I.map e.toEmbedding) := by
    ext z
    change (installedModesPerm e z).1 ∈ trialActivePattern V I ↔ _
    rw [installedModesPerm_apply]
    exact trialActivePattern_perm V I e z.1
  have h := (installedModesPerm_preserving e).restrict_preimage
    (installedSpectatorPattern_measurable hV I)
  rw [hp] at h
  rw [← h.integral_comp (installedModesPerm e).measurableEmbedding f]
  apply integral_congr_ae
  filter_upwards [ae_mono Measure.restrict_le_self he] with z hz
  rwa [installedModesPerm_apply]

/-- All raw survivor lists with exactly `s` active momenta carry exactly the binomial
multiplicity of the one labelled split. Spectator permutations act on both momenta and
spins, and the integrability premise is confined to this count class. -/
theorem installedSpectator_count_integral {V : Set Space3} (hV : MeasurableSet V)
    (s q : ℕ) {f : Modes (s+q) → ℂ}
    (hf : IntegrableOn f (installedSpectatorCount V s (s+q)) (dm (s+q)))
    (hSymm : ∀ e : Equiv.Perm (Fin (s+q)), ∀ᵐ z ∂dm (s+q),
      f (z.1 ∘ e,z.2 ∘ e) = f z) :
    (∫ z in installedSpectatorCount V s (s+q), f z ∂dm (s+q)) =
      ((s+q).choose s : ℂ) *
        ∫ z in installedSpectatorCut V s q, f (installedSpectatorJoin s q z)
          ∂spectatorMeasure V s q := by
  let F := (Finset.univ : Finset (Fin (s+q))).powersetCard s
  let P := installedSpectatorPattern V (m := s+q)
  have hSet : installedSpectatorCount V s (s+q) = ⋃ I ∈ F, P I := by
    ext z
    simp only [P, mem_iUnion, installedSpectatorPattern, mem_preimage]
    constructor
    · intro hz
      exact ⟨trialActiveLegs V z.1, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hz⟩, rfl⟩
    · rintro ⟨I,hI,hz⟩
      exact (congrArg Finset.card hz).trans (Finset.mem_powersetCard.mp hI).2
  have hInt (I : Finset (Fin (s+q))) (hI : I ∈ F) : IntegrableOn f (P I) (dm (s+q)) :=
    hf.mono_set fun z hz => (congrArg Finset.card hz).trans (Finset.mem_powersetCard.mp hI).2
  have hDisj : (↑F : Set (Finset (Fin (s+q)))).PairwiseDisjoint P := by
    intro I _ J _ hIJ
    exact disjoint_left.mpr fun z (hI : trialActiveLegs V z.1 = I) hJ => hIJ (hI.symm.trans hJ)
  have hSame (I : Finset (Fin (s+q))) (hI : I ∈ F) :
      (∫ z in P I, f z ∂dm (s+q)) = ∫ z in P (trialAnnularPattern s q), f z ∂dm (s+q) := by
    obtain ⟨e, he⟩ := exists_trialPattern_perm I (trialAnnularPattern s q)
      (by rw [card_trialAnnularPattern]; exact (Finset.mem_powersetCard.mp hI).2)
    rw [← he]
    exact installedSpectator_pattern_integral_perm hV I e (hSymm e)
  rw [hSet, integral_biUnion_finset F (fun I _ => installedSpectatorPattern_measurable hV I) hDisj hInt,
    Finset.sum_congr rfl hSame, Finset.sum_const, nsmul_eq_mul]
  have hJoin := (installedSpectatorJoin_preserving hV s q).integral_comp
    (installedSpectatorJoin s q).measurableEmbedding f
  rw [hJoin]
  simp [F, P]

end QG.Scalar.Scattering.ParticleCalibration
