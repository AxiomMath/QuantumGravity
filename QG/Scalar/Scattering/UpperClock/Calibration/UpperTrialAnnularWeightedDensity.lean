import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegMomentum
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialActiveRemoval

/-! An energy weight on the removed legs survives both measured
labelled-carrier maps exactly. -/

noncomputable section
open Filter MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel
open private spectatorChart spectatorChart_preserving annularSpectator_restrict
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularCarrier
open private changedLegAppend changedLegAppend_preserving changedLegChart changedLegChart_preserving
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegCarrier
open private trialAnnularChangedLegMap from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialChangedLegRow
open private trialAnnularSpinAppend from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularExtension
open private trialAnnularVector trialAnnularVector_density
  trialAnnularVector_memLp from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialAnnularInput

private theorem trialWeightedSpinCount {X I J : Type*} [MeasurableSpace X]
    [MeasurableSpace J] [MeasurableSingletonClass J] [Fintype I] [Fintype J]
    (ρ : Measure X) (p : X → ℝ≥0∞) (hp : Measurable p)
    (v : X → I → J → ℂ) (hv : ∀ i j, Measurable (fun x => v x i j)) :
    (∫⁻ z : X × J, p z.1 * ∑ i, ‖v z.1 i z.2‖ₑ ^ (2 : ℕ) ∂ρ.prod count) =
      ∫⁻ x, p x * ∑ j, ∑ i, ‖v x i j‖ₑ ^ (2 : ℕ) ∂ρ := by
  have hm : Measurable (fun z : X × J => p z.1 * ∑ i, ‖v z.1 i z.2‖ₑ ^ (2 : ℕ)) :=
    measurable_from_prod_countable_left fun j =>
      hp.mul (Finset.measurable_sum _ fun i _ => (hv i j).enorm.pow_const _)
  rw [lintegral_prod _ hm.aemeasurable]
  apply lintegral_congr
  intro x
  simp only [lintegral_count, tsum_fintype, Finset.mul_sum]

/-- Moving the unchanged active legs into the measured spectator
factor preserves any nonnegative measurable weight on the changed legs. -/
theorem trialChangedLegCarrier_weighted (S : Type*) [MeasurableSpace S]
    (τ : Measure S) [SFinite τ] (s j : ℕ) (w : Shell j → ℝ≥0∞) (hw : Measurable w)
    (v : TrialActiveSpinL2 τ (s+j)) :
    (∫⁻ z, w z.2 * ∑ i : Spins j, ‖trialChangedLegCarrier τ s j v z i‖ₑ ^ (2 : ℕ)
      ∂(trialChangedLegSpectators τ s).prod volume) =
      ∫⁻ z : S × Shell (s+j), w (fun i => z.2 (i.natAdd s)) * ∑ i : Spins (s+j), ‖v z i‖ₑ ^ (2 : ℕ)
        ∂τ.prod volume := by
  let X := S × Shell (s+j)
  let e := (changedLegChart (S := S) s j).trans
    ((changedLegAppend (S := S) s j).prodCongr (MeasurableEquiv.refl (Spins s)))
  have he := ((changedLegAppend_preserving τ s j).prod
    (MeasurePreserving.id (count : Measure (Spins s)))).comp (changedLegChart_preserving τ s j)
  let p (z : X) := w (fun i => z.2 (i.natAdd s))
  have hp : Measurable p :=
    hw.comp (measurable_pi_iff.mpr fun i => (measurable_pi_apply (i.natAdd s)).comp measurable_snd)
  let F (z : X × Spins s) := p z.1 * ∑ i : Spins j, ‖v z.1 (Fin.append z.2 i)‖ₑ ^ (2 : ℕ)
  have hv (i : Spins (s+j)) : Measurable (fun z : X => v z i) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp (Lp.stronglyMeasurable v).measurable
  calc
    _ = ∫⁻ z, F (e z) ∂(trialChangedLegSpectators τ s).prod volume := by
      apply lintegral_congr_ae
      filter_upwards [trialChangedLegCarrier_ae_eq τ s j v] with z hz
      have heq : e z = ((z.1.1.1, trialAnnularAppend s j (z.1.1.2,z.2)), z.1.2) := rfl
      simp only [F, p, heq, trialAnnularAppend_apply, Fin.append_right, hz]
    _ = ∫⁻ z, F z ∂(τ.prod volume).prod count :=
      he.lintegral_comp_emb e.measurableEmbedding F
    _ = ∫⁻ z, p z * ∑ a : Spins s, ∑ d : Spins j, ‖v z (Fin.append a d)‖ₑ ^ (2 : ℕ)
        ∂τ.prod volume :=
      trialWeightedSpinCount _ p hp (fun z (d : Spins j) (a : Spins s) => v z (Fin.append a d))
        (fun _ _ => hv _)
    _ = _ := by
      apply lintegral_congr
      intro z
      apply congrArg (fun D : ℝ≥0∞ => p z * D)
      exact (Fintype.sum_prod_type (fun i : Spins s × Spins j =>
        ‖v z (Fin.append i.1 i.2)‖ₑ ^ (2 : ℕ))).symm.trans
        ((trialAnnularSpinAppend s j).sum_comp (fun i => ‖v z i‖ₑ ^ (2 : ℕ)))

/-- The zero extension into the full Cartesian product preserves the
weighted active density, with all inactive spins integrated by counting. -/
theorem trialAnnularCarrier_weighted {V : Set Space3} (hV : MeasurableSet V)
    (p q : ℕ) (w : Shell p → ℝ≥0∞) (hw : Measurable w)
    (u : TrialAnnularLabels V p q) :
    (∫⁻ z, w z.2 * ∑ i : Spins p, ‖trialAnnularCarrier hV p q u z i‖ₑ ^ (2 : ℕ)
      ∂(trialAnnularSpectators V q).prod volume) =
      ∫⁻ z, w z.1 * ∑ i : Spins p × Spins q, ‖u z i‖ₑ ^ (2 : ℕ) ∂trialAnnularMeasure V p q := by
  let X := (Shell q × Spins q) × Shell p
  let m : Measure X := (trialAnnularSpectators V q).prod volume
  let A : Set X := Prod.snd ⁻¹' trialLegSet V p
  let e := spectatorChart p q
  let F (z : (Shell p × Shell q) × Spins q) :=
    w z.1.1 * ∑ i : Spins p, ‖u z.1 (i,z.2)‖ₑ ^ (2 : ℕ)
  have hA : MeasurableSet A := measurable_snd (trialLegSet_measurable hV p)
  have hu (i : Spins p × Spins q) : Measurable (fun z : Shell p × Shell q => u z i) :=
    (EuclideanSpace.proj (𝕜 := ℂ) i).continuous.measurable.comp (Lp.stronglyMeasurable u).measurable
  calc
    _ = ∫⁻ z, A.indicator (F ∘ e) z ∂m := by
      apply lintegral_congr_ae
      filter_upwards [trialAnnularCarrier_ae_eq hV p q u] with z hz
      by_cases h : z ∈ A
      · rw [indicator_of_mem h]
        have hp : z ∈ Prod.snd ⁻¹' trialLegSet V p := h
        simp only [hz, indicator_of_mem hp]
        rfl
      · rw [indicator_of_notMem h]
        have hp : z ∉ Prod.snd ⁻¹' trialLegSet V p := h
        simp only [hz, indicator_of_notMem hp, enorm_zero, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]
    _ = ∫⁻ z in A, F (e z) ∂m := lintegral_indicator hA _
    _ = ∫⁻ z, F z ∂(trialAnnularMeasure V p q).prod count := by
      rw [show m.restrict A = (trialAnnularSpectators V q).prod
        (volume.restrict (trialLegSet V p)) from annularSpectator_restrict V p q]
      exact (spectatorChart_preserving V p q).lintegral_comp_emb e.measurableEmbedding F
    _ = ∫⁻ z, w z.1 * ∑ a : Spins q, ∑ d : Spins p, ‖u z (d,a)‖ₑ ^ (2 : ℕ)
        ∂trialAnnularMeasure V p q :=
      trialWeightedSpinCount _ (fun z : Shell p × Shell q => w z.1) (hw.comp measurable_fst)
        (fun z (d : Spins p) (a : Spins q) => u z (d,a)) (fun _ _ => hu _)
    _ = _ := by
      apply lintegral_congr
      intro z
      rw [Fintype.sum_prod_type]
      congr 1
      exact Finset.sum_comm

/-- The two labelled carrier maps leave a weighted removed-leg density
on the single original annular pattern. -/
theorem trialAnnularChangedLegMap_weighted {V : Set Space3} (hV : MeasurableSet V)
    (s d j : ℕ) (w : Shell j → ℝ≥0∞) (hw : Measurable w)
    (u : TrialAnnularLabels V (s+j) d) :
    (∫⁻ z, w z.2 * ∑ i : Spins j, ‖trialAnnularChangedLegMap s d hV j u z i‖ₑ ^ (2 : ℕ)
      ∂(trialChangedLegSpectators (trialAnnularSpectators V d) s).prod volume) =
      ∫⁻ z, w (fun i => z.1 (i.natAdd s)) * ∑ i : Spins (s+j) × Spins d, ‖u z i‖ₑ ^ (2 : ℕ)
        ∂trialAnnularMeasure V (s+j) d := by
  change (∫⁻ z, w z.2 * ∑ i : Spins j,
    ‖trialChangedLegCarrier (trialAnnularSpectators V d) s j
      (trialAnnularCarrier hV (s+j) d u) z i‖ₑ ^ (2 : ℕ) ∂_) = _
  rw [trialChangedLegCarrier_weighted _ _ _ _ w hw]
  exact trialAnnularCarrier_weighted hV (s+j) d _
    (hw.comp (measurable_pi_iff.mpr fun i => measurable_pi_apply (i.natAdd s))) u

/-- The labelled physical input has exactly the Bose binomial weighting
of a single pattern, also for a weight on a fixed ordered choice of legs. -/
theorem trialAnnularFockLabelledInput_weighted {H : Hilbert} {hbar : ℝ} (F : Fock H hbar)
    {V : Set Space3} (hV : MeasurableSet V) (p q : ℕ) (v : H.E)
    (w : Shell (p+q) → ℝ≥0∞) :
    (∫⁻ z, w (Fin.append z.1 z.2) *
      ∑ i : Spins p × Spins q, ‖trialAnnularFockLabelledInput F hV p q v z i‖ₑ ^ (2 : ℕ)
        ∂trialAnnularMeasure V p q) =
      ∫⁻ k in trialActivePattern V (trialAnnularPattern p q),
        w k * trialSectorDensity (fun z i =>
          (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * F.wave (p+q) v z i) k := by
  let u := trialAnnularVector (F.wave (p+q) v)
  let A := trialActivePattern V (trialAnnularPattern p q)
  let ρ := trialSectorDensity (fun z i =>
    (Real.sqrt ((p+q).choose p : ℝ) : ℂ) * F.wave (p+q) v z i)
  let f (k : Shell (p+q)) := w k * ρ k
  have hu : trialAnnularFockLabelledInput F hV p q v =ᵐ[trialAnnularMeasure V p q] u := by
    rw [trialAnnularFockLabelledInput_apply]
    exact (trialAnnularVector_memLp (F.valid (p+q) v)).coeFn_toLp
  calc
    _ = ∫⁻ z, f (trialAnnularAppend p q z) ∂trialAnnularMeasure V p q := by
      apply lintegral_congr_ae
      filter_upwards [hu] with z hz
      rw [hz, trialAnnularAppend_apply]
      change _ = w (Fin.append z.1 z.2) * ρ (Fin.append z.1 z.2)
      have hd := trialAnnularVector_density (F.wave (p+q) v) z
      change ENNReal.ofReal (‖u z‖^2) = ρ (Fin.append z.1 z.2) at hd
      rw [← hd,
        PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
      congr 1
      exact Finset.sum_congr rfl fun i _ => by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    _ = _ := (trialAnnularAppend_measurePreserving hV p q).lintegral_comp_emb
      (trialAnnularAppend p q).measurableEmbedding f

end QG.Scalar.Scattering
