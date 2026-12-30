import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInput
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSpinFlatten

/-! Zero extension of the active annulus and the measured spectator
coordinates for the localized Wick row. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

section ZeroExtension

variable {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {μ : Measure X} {A : Set X} (hA : MeasurableSet A)

omit [InnerProductSpace ℂ E] in
include hA in
private theorem zeroExtension_memLp (u : Lp E 2 (μ.restrict A)) :
    MemLp (A.indicator u) 2 μ :=
  (memLp_indicator_iff_restrict hA.nullMeasurableSet).2 (Lp.memLp u)

/-- Extension by zero on a measurable subset, preserving the restricted L² norm. -/
def trialLpZeroExtension : Lp E 2 (μ.restrict A) →ₗᵢ[ℂ] Lp E 2 μ where
  toFun u := (zeroExtension_memLp hA u).toLp _
  map_add' u v := by
    apply Lp.ext
    have hAdd := (ae_restrict_iff' hA).mp (Lp.coeFn_add u v)
    filter_upwards [(zeroExtension_memLp hA (u+v)).coeFn_toLp, hAdd,
      (zeroExtension_memLp hA u).coeFn_toLp, (zeroExtension_memLp hA v).coeFn_toLp,
      Lp.coeFn_add ((zeroExtension_memLp hA u).toLp _) ((zeroExtension_memLp hA v).toLp _)]
      with x huv hAdd hu hv hsum
    rw [huv, hsum, Pi.add_apply, hu, hv]
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx, Pi.add_apply] using hAdd hx
    · simp [indicator_of_notMem hx]
  map_smul' a u := by
    apply Lp.ext
    have ha := (ae_restrict_iff' hA).mp (Lp.coeFn_smul a u)
    filter_upwards [(zeroExtension_memLp hA (a • u)).coeFn_toLp, ha,
      (zeroExtension_memLp hA u).coeFn_toLp, Lp.coeFn_smul a ((zeroExtension_memLp hA u).toLp _)]
      with x hau ha hu hsmul
    rw [RingHom.id_apply, hau, hsmul, Pi.smul_apply, hu]
    by_cases hx : x ∈ A
    · simpa only [indicator_of_mem hx, Pi.smul_apply] using ha hx
    · simp [indicator_of_notMem hx]
  norm_map' u := by
    change ‖(zeroExtension_memLp hA u).toLp _‖ = ‖u‖
    rw [Lp.norm_toLp, eLpNorm_indicator_eq_eLpNorm_restrict hA.nullMeasurableSet, Lp.norm_def]

theorem trialLpZeroExtension_ae_eq (u : Lp E 2 (μ.restrict A)) :
    (trialLpZeroExtension hA u : X → E) =ᵐ[μ] A.indicator u :=
  (zeroExtension_memLp hA u).coeFn_toLp

/-- The Hilbert adjoint of zero extension is the original restricted function. -/
theorem trialLpZeroExtension_adjoint [CompleteSpace E] (v : Lp E 2 μ) :
    (trialLpZeroExtension (E := E) hA).toContinuousLinearMap.adjoint v =
      ((Lp.memLp v).restrict A).toLp v := by
  apply ext_inner_right ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_left, L2.inner_def, L2.inner_def]
  rw [← integral_indicator hA]
  have hv := (ae_restrict_iff' hA).mp (((Lp.memLp v).restrict A).coeFn_toLp)
  apply integral_congr_ae
  filter_upwards [trialLpZeroExtension_ae_eq hA u, hv] with x hx hvx
  show ⟪v x, (trialLpZeroExtension hA u) x⟫_ℂ =
    A.indicator (fun x => ⟪(((Lp.memLp v).restrict A).toLp v) x, u x⟫_ℂ) x
  rw [hx]
  by_cases h : x ∈ A
  · rw [indicator_of_mem h, indicator_of_mem h, hvx h]
  · simp [indicator_of_notMem h]

end ZeroExtension

/-- The spectator measure keeps each inactive momentum and its spin unchanged. -/
def trialAnnularSpectators (V : Set Space3) (q : ℕ) : Measure (Shell q × Spins q) :=
  (volume.restrict (trialLegSet Vᶜ q)).prod count

instance (V : Set Space3) (q : ℕ) : SFinite (trialAnnularSpectators V q) := by
  unfold trialAnnularSpectators
  infer_instance

private def spectatorChart (p q : ℕ) : ((Shell q × Spins q) × Shell p) ≃ᵐ (Shell p × Shell q) × Spins q :=
  MeasurableEquiv.prodComm.trans MeasurableEquiv.prodAssoc.symm

private theorem spectatorChart_preserving (V : Set Space3) (p q : ℕ) :
    MeasurePreserving (spectatorChart p q)
      ((trialAnnularSpectators V q).prod (volume.restrict (trialLegSet V p)))
      ((trialAnnularMeasure V p q).prod (count : Measure (Spins q))) :=
  ((measurePreserving_prodAssoc (volume.restrict (trialLegSet V p))
    (volume.restrict (trialLegSet Vᶜ q)) (count : Measure (Spins q))).symm
      MeasurableEquiv.prodAssoc).comp measurePreserving_swap

private def trialLpReindex {X Y E : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure X} {ν : Measure Y}
    (e : X ≃ᵐ Y) (he : MeasurePreserving e μ ν) :
    Lp E 2 ν ≃ₗᵢ[ℂ] Lp E 2 μ where
  __ := Lp.compMeasurePreservingₗᵢ ℂ e he
  invFun := Lp.compMeasurePreserving e.symm (he.symm e)
  left_inv u := by
    let hei := he.symm e
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e he u) hei,
      hei.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u he)] with z hz hz'
    exact hz.trans (hz'.trans (congrArg (fun z => u z) (e.apply_symm_apply z)))
  right_inv u := by
    let hei := he.symm e
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving e.symm hei u) he,
      he.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving u hei)] with z hz hz'
    exact hz.trans (hz'.trans (congrArg (fun z => u z) (e.symm_apply_apply z)))

private def spectatorChartEquiv (V : Set Space3) (p q : ℕ) :
    Lp (EuclideanSpace ℂ (Spins p)) 2 ((trialAnnularMeasure V p q).prod (count : Measure (Spins q)))
      ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Spins p)) 2
        ((trialAnnularSpectators V q).prod (volume.restrict (trialLegSet V p))) :=
  trialLpReindex (spectatorChart p q) (spectatorChart_preserving V p q)

private theorem annularSpectator_restrict (V : Set Space3) (p q : ℕ) :
    ((trialAnnularSpectators V q).prod (volume : Measure (Shell p))).restrict
      (Prod.snd ⁻¹' trialLegSet V p) =
      (trialAnnularSpectators V q).prod (volume.restrict (trialLegSet V p)) := by
  rw [show Prod.snd ⁻¹' trialLegSet V p =
    (univ : Set (Shell q × Spins q)) ×ˢ trialLegSet V p by ext; simp, ← Measure.prod_restrict,
    Measure.restrict_univ]

private theorem annularSpectatorRestriction_preserving (V : Set Space3) (p q : ℕ) :
    MeasurePreserving (id : (Shell q × Spins q) × Shell p → (Shell q × Spins q) × Shell p)
      (((trialAnnularSpectators V q).prod (volume : Measure (Shell p))).restrict
        (Prod.snd ⁻¹' trialLegSet V p))
      ((trialAnnularSpectators V q).prod (volume.restrict (trialLegSet V p))) :=
  ⟨measurable_id, Measure.map_id.trans (annularSpectator_restrict V p q)⟩

private def annularSpectatorRestriction (V : Set Space3) (p q : ℕ) :
    Lp (EuclideanSpace ℂ (Spins p)) 2 ((trialAnnularSpectators V q).prod (volume.restrict (trialLegSet V p)))
      ≃ₗᵢ[ℂ] Lp (EuclideanSpace ℂ (Spins p)) 2
        (((trialAnnularSpectators V q).prod (volume : Measure (Shell p))).restrict
          (Prod.snd ⁻¹' trialLegSet V p)) :=
  trialLpReindex (MeasurableEquiv.refl _) (annularSpectatorRestriction_preserving V p q)

/-- The active annular input sits isometrically in the actual Cartesian
row space. Inactive spins use counting measure, and the active tuple
has zero amplitude whenever any active momentum leaves the annulus. -/
def trialAnnularCarrier {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ) :
    Lp (EuclideanSpace ℂ (Spins p × Spins q)) 2 (trialAnnularMeasure V p q) →ₗᵢ[ℂ]
      TrialActiveSpinL2 (trialAnnularSpectators V q) p :=
  (trialLpZeroExtension (measurable_snd (trialLegSet_measurable hV p))).comp
    ((annularSpectatorRestriction V p q).toLinearIsometry.comp
      ((spectatorChartEquiv V p q).toLinearIsometry.comp
        (trialSpinFlattenEquiv (trialAnnularMeasure V p q)).toLinearIsometry))

theorem trialAnnularCarrier_norm_sq {V : Set Space3} (hV : MeasurableSet V) {p q : ℕ}
    {w : Sector (p+q)} (hw : SymmetricSector w) :
    ‖trialAnnularCarrier hV p q (trialAnnularInput hw)‖ ^ 2 =
      (Boson.sectorMass w).real (trialActiveCountEvent V (p+q) p) := by
  rw [LinearIsometry.norm_map, trialAnnularInput_norm_sq hV hw]

end QG.Scalar.Scattering
