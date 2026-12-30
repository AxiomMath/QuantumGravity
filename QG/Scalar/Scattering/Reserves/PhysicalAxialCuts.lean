import QG.Scalar.Scattering.Reserves.PhysicalAxialAction
import QG.Scalar.Scattering.AnnularFrames.FittedTargetSymmetry
import QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseShellTrial
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialSpatialCarrier
import QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute

/-! Reduction of the fitted Cartesian cut and transport of the same class
projection through the coarse trial energy decision and its rounding. -/

noncomputable section
open Set MeasureTheory MeasureTheory.Measure Filter QG.ScalarModel QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Scattering

open RadialDelay CellFrame UpperClock
open BindingSourceBundle (InternalFibre OccupationFibre)
open BindingSourceRotation (spinMix)
open BindingSourceFubini (indicatorL2 indicatorL2_ae)
open BindingInternalRotation (representation spatial representation_ae)
open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum_commutes)
open private indicator_norm_le from QG.Scalar.BlackHoles.Binding.Vacancies.BindingSourceBundle
open private fittedRegion_measurable fittedRegion_perm from QG.Scalar.Scattering.UpperClock.Operators.UpperFittedProjection
open private atSpatial_rotate from QG.Scalar.Scattering.Reserves.FourReserveCartesianSymmetry
open private trialStep from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialRounding
open private coarseLower coarseMiddle from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseEnds
open private coarseTrialEnergy_selfAdjoint trialEnergyClamp_bounded from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial

private def indicatorL2Linear {X : Type*} [MeasurableSpace X] {V : Set X}
    {μ : Measure X} (hV : MeasurableSet V) : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ where
  toFun v := indicatorL2 hV v
  map_add' v w := by
    apply Lp.ext
    filter_upwards [indicatorL2_ae hV (v + w), indicatorL2_ae hV v, indicatorL2_ae hV w,
      Lp.coeFn_add v w, Lp.coeFn_add (indicatorL2 hV v) (indicatorL2 hV w)]
      with q h₁ h₂ h₃ h₄ h₅
    rw [h₁, h₅]
    change V.indicator _ q = (indicatorL2 hV v) q + (indicatorL2 hV w) q
    rw [h₂, h₃]
    by_cases hq : q ∈ V
    · simpa only [indicator_of_mem hq, Pi.add_apply] using h₄
    · simp only [indicator_of_notMem hq, add_zero]
  map_smul' z v := by
    apply Lp.ext
    filter_upwards [indicatorL2_ae hV (z • v), indicatorL2_ae hV v,
      Lp.coeFn_smul z v, Lp.coeFn_smul z (indicatorL2 hV v)] with q h₁ h₂ h₃ h₄
    simp only [RingHom.id_apply]
    rw [h₁, h₄]
    change V.indicator _ q = z • (indicatorL2 hV v) q
    rw [h₂]
    by_cases hq : q ∈ V
    · simpa only [indicator_of_mem hq, Pi.smul_apply] using h₃
    · simp only [indicator_of_notMem hq, smul_zero]

private def maskOccupation {n : ℕ} {S : Set (Shell n)} (hS : MeasurableSet S) :
    OccupationFibre n →ₗ[ℂ] OccupationFibre n where
  toFun f := ⟨fun σ => indicatorL2Linear hS (f σ), Memℓp.all _⟩
  map_add' f g := lp.ext (funext fun σ => (indicatorL2Linear hS).map_add (f σ) (g σ))
  map_smul' z f := lp.ext (funext fun σ => (indicatorL2Linear hS).map_smul z (f σ))

private theorem maskOccupation_norm_le {n : ℕ} {S : Set (Shell n)} (hS : MeasurableSet S)
    (f : OccupationFibre n) : ‖maskOccupation hS f‖ ≤ ‖f‖ :=
  lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0) fun σ => indicator_norm_le hS (f σ)

private def fibreMaskLinear (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n)) :
    InternalFibre →ₗ[ℂ] InternalFibre where
  toFun f := ⟨fun n => maskOccupation (hS n) (f n),
    (lp.memℓp f).mono' (fun n => maskOccupation_norm_le (hS n) (f n))⟩
  map_add' f g := lp.ext (funext fun n => (maskOccupation (hS n)).map_add (f n) (g n))
  map_smul' z f := lp.ext (funext fun n => (maskOccupation (hS n)).map_smul z (f n))

private def fibreMask (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n)) :
    InternalFibre →L[ℂ] InternalFibre :=
  (fibreMaskLinear S hS).mkContinuous 1 fun f => by
    rw [one_mul]
    exact lp.norm_mono (by norm_num : (2 : ℝ≥0∞) ≠ 0)
      (fun n => maskOccupation_norm_le (hS n) (f n))

private theorem fibreMask_ae (S : ∀ n, Set (Shell n)) (hS : ∀ n, MeasurableSet (S n))
    (f : InternalFibre) (n : ℕ) (σ : Spins (n+1)) :
    fibreMask S hS f n σ =ᵐ[volume] (S n).indicator (f n σ) :=
  indicatorL2_ae (hS n) (f n σ)

private theorem fibreMask_isStarProjection (S : ∀ n, Set (Shell n))
    (hS : ∀ n, MeasurableSet (S n)) : IsStarProjection (fibreMask S hS) := by
  let T := fibreMask S hS
  refine ⟨?_, ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr ?_⟩
  · show T * T = T
    apply ContinuousLinearMap.ext
    intro f
    apply lp.ext
    funext n
    apply lp.ext
    funext σ
    apply Lp.ext
    change T (T f) n σ =ᵐ[volume] T f n σ
    filter_upwards [fibreMask_ae S hS (T f) n σ, fibreMask_ae S hS f n σ] with q h₁ h₂
    rw [h₁]
    by_cases hq : q ∈ S n
    · rw [indicator_of_mem hq]
    · rw [indicator_of_notMem hq, h₂, indicator_of_notMem hq]
  · intro f g
    have h : ⟪T f, g⟫_ℂ = ⟪f, T g⟫_ℂ := by
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro n
      rw [lp.inner_eq_tsum, lp.inner_eq_tsum]
      apply tsum_congr
      intro σ
      rw [L2.inner_def, L2.inner_def]
      apply integral_congr_ae
      filter_upwards [fibreMask_ae S hS f n σ, fibreMask_ae S hS g n σ] with q h₁ h₂
      rw [h₁, h₂]
      by_cases hq : q ∈ S n
      · rw [indicator_of_mem hq, indicator_of_mem hq]
      · rw [indicator_of_notMem hq, indicator_of_notMem hq, inner_zero_left, inner_zero_right]
    exact h

private theorem fibreMask_commutes_rotation (S : ∀ n, Set (Shell n))
    (hS : ∀ n, MeasurableSet (S n)) (g : VacancySO3)
    (hinv : ∀ n (q : Shell n), vacancyShellIsometry (spatial g).symm n q ∈ S n ↔ q ∈ S n)
    (f : InternalFibre) : fibreMask S hS (representation g f) =
      representation g (fibreMask S hS f) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  apply Lp.ext
  let J := vacancyShellIsometry (spatial g).symm n
  have hJ := (vacancyShellIsometry_measurePreserving (spatial g).symm n).quasiMeasurePreserving
  have hin (τ : Spins (n+1)) := hJ.ae (fibreMask_ae S hS f n τ)
  filter_upwards [fibreMask_ae S hS (representation g f) n σ, representation_ae g f n σ,
    representation_ae g (fibreMask S hS f) n σ, ae_all_iff.mpr hin] with q h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  change (S n).indicator _ q = spinMix (spatial g) (fun τ => fibreMask S hS f n τ (J q)) σ
  change ∀ τ : Spins (n+1), fibreMask S hS f n τ (J q) =
    (S n).indicator (f n τ) (J q) at h₄
  rw [funext h₄]
  by_cases hq : q ∈ S n
  · rw [indicator_of_mem hq, h₂]
    simp only [indicator_of_mem ((hinv n q).mpr hq), J]
  · have hj : J q ∉ S n := fun h => hq ((hinv n q).mp h)
    simp only [indicator_of_notMem hq, indicator_of_notMem hj, spinMix, mul_zero,
      Finset.sum_const_zero]

private theorem fibreMask_commutes_sign (S : ∀ n, Set (Shell n))
    (hS : ∀ n, MeasurableSet (S n)) (f : InternalFibre) :
    fibreMask S hS (internalScalarSign f) = internalScalarSign (fibreMask S hS f) := by
  apply lp.ext
  funext n
  apply lp.ext
  funext σ
  rw [internalScalarSign_apply]
  apply Lp.ext
  filter_upwards [fibreMask_ae S hS (internalScalarSign f) n σ, fibreMask_ae S hS f n σ,
    Lp.coeFn_smul (RowSign.weight σ) (fibreMask S hS f n σ),
    Lp.coeFn_smul (RowSign.weight σ) (f n σ)] with q h₁ h₂ h₃ h₄
  rw [h₁, h₃]
  change (S n).indicator _ q = RowSign.weight σ • fibreMask S hS f n σ q
  rw [h₂]
  by_cases hq : q ∈ S n
  · simpa only [indicator_of_mem hq, internalScalarSign_apply, Pi.smul_apply] using h₄
  · simp only [indicator_of_notMem hq, smul_zero]

variable {c : Constants} {x : Realized c} {M : UpperMesh} {ϑ : LogMass.Cutoff}

/-- The actual fitted shell indicator in the positive-occupation Cartesian
coordinates at a fixed physical spatial momentum. -/
def fittedInternalCut (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (P : Space3) :
    InternalFibre →L[ℂ] InternalFibre :=
  fibreMask (fun n => atSpatial c P ⁻¹' fittedRegion d V A (n+1))
    (fun n => (fittedRegion_measurable d V A _).preimage ((measurable_atSpatial c n).comp (measurable_const.prodMk measurable_id)))

theorem fittedInternalCut_isStarProjection (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (P : Space3) :
    IsStarProjection (fittedInternalCut d V A P) :=
  fibreMask_isStarProjection _ _

theorem fittedInternalCut_ae (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (P : Space3)
    (f : InternalFibre) (n : ℕ) (σ : Spins (n+1)) :
    fittedInternalCut d V A P f n σ =ᵐ[volume]
      (atSpatial c P ⁻¹' fittedRegion d V A (n+1)).indicator (f n σ) :=
  fibreMask_ae _ _ f n σ

/-- The global fitted projector is exactly this indicator on the Cartesian
fibres, for almost every total, in every positive occupation at once. -/
theorem ae_fittedProjection_fibreWave (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (v : x.H.E) :
    ∀ᵐ P : Space3 ∂volume, ∀ n : ℕ, ∀ᵐ q : Shell n ∂volume,
      fibreWave x (fittedProjection d V A v) P n q =
        if atSpatial c P q ∈ fittedRegion d V A (n+1) then fibreWave x v P n q else 0 := by
  apply ae_all_iff.mpr
  intro n
  have hW := CellRegion.shellSetProjection_wave x (fittedRegion d V A)
    (fittedRegion_measurable d V A) (fittedRegion_perm d V A) (n+1) v
  have hp := (trialSpatialChart_measurePreserving c n).quasiMeasurePreserving.ae hW
  have hc := ae_ae_of_ae_prod hp
  have hm : ae (trialSpatialMeasure c) = ae (volume : Measure Space3) :=
    Measure.ae_ennreal_smul_measure_eq
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (pow_pos c.quantum 3))).ne' _
  rw [hm] at hc
  exact hc

theorem fittedInternalCut_commutes_class (d : Design c M) (V : CellReserve.Data x M ϑ)
    (A : CellRegion.Data x d.windows V.blocks.a V.blocks.trialPower) (P : Space3)
    (s : ℤ) (odd : Bool) :
    Commute (fittedInternalCut d V A P) ((physicalAxialAction P).classProjection s odd) := by
  let U := physicalAxialAction P
  let T := fittedInternalCut d V A P
  apply ContinuousLinearMap.ext
  intro f
  change T (U.classProjection s odd f) = U.classProjection s odd (T f)
  apply U.classProjection_commutes
  · intro a u
    let g := physicalAxial P a
    let R := spatial g
    have hR : R.symm P = P := (R.symm_apply_eq.mpr (physicalAxial_fixes P a).symm)
    change T (representation g u) = representation g (T u)
    apply fibreMask_commutes_rotation
    intro n q
    change atSpatial c P (vacancyShellIsometry R.symm n q) ∈ fittedRegion d V A (n+1) ↔ _
    rw [show vacancyShellIsometry R.symm n q = R.symm ∘ q by rfl, ← hR,
      atSpatial_rotate, hR]
    exact fittedRegion_rotate d V A R.symm (atSpatial c P q)
  · exact fibreMask_commutes_sign _ _

/-- The continuous rounding preserves commutation with every reducing map. -/
theorem roundedTrialCut_commutes {H : Hilbert} (T Q : Op H) (hTQ : Commute T Q) :
    Commute (roundedTrialCut T) Q :=
  hTQ.cfc_real trialStep

/-- An orthogonal class projection commutes with the actual rounded trial
cut once the compressed interaction and the free and spatial cuts reduce
the same class. -/
theorem coarseRoundedTrialCut_commutes_class (x : Realized c) {b : ℝ} (hb : 0 < b)
    {C : Op x.H} (hC : IsSelfAdjoint C) (s : ℝ) (Q : Op x.H)
    (hQ : IsStarProjection Q) (hInteraction : Commute C Q)
    (hEnergyClamp : Commute (coarseFreeEnergy x b) Q)
    (hLower : Commute (x.F.energy.P (Iio (b/2))) Q)
    (hMiddle : Commute (x.F.energy.P (Ico (b/2) (2*b))) Q)
    (hSpatial : Commute (coarseSpatialCut x b) Q) :
    Commute (coarseRoundedTrialCut x hb hC s) Q := by
  have hEnergy : Commute (coarseTrialEnergy x b C s) Q :=
    (hEnergyClamp.add_left hInteraction).add_left
      ((hInteraction.mul_left hInteraction).smul_left _)
  have hCut : Commute (coarseTrialEnergyCut x hb hC s) Q :=
    boundedSpectrum_commutes _ (coarseTrialEnergy_selfAdjoint x hb hC s) Q hQ
      hEnergy measurableSet_Iio
  exact roundedTrialCut_commutes _ _
    (hLower.add_left ((hMiddle.mul_left (hCut.mul_left hSpatial)).mul_left hMiddle))

/-- The physical shell sum can be checked row by row before the exact energy
compression and both spectral decisions. -/
theorem coarseRoundedShellTrialCut_commutes (x : Realized c) {a ζ b : ℝ}
    {C : ℕ → Op x.H} (D : TrialShellBounds x.F.energy C a ζ) (hb : 0 < b)
    (s : ℝ) (Q : Op x.H) (hQ : IsStarProjection Q)
    (hShell : ∀ j, Commute (C j) Q)
    (hEnergy : ∀ B : Set ℝ, MeasurableSet B → Commute Q (x.F.energy.P B))
    (hSpatial : Commute (coarseSpatialCut x b) Q) :
    Commute (coarseRoundedTrialCut x hb (D.compression_selfAdjoint (32*b)) s) Q := by
  have hClamp : Commute (coarseFreeEnergy x b) Q :=
    (QG.Scalar.Fields.bounded_commutes_of_events x.F.energy Q hEnergy
      (trialEnergyClamp_bounded hb)).symm
  exact coarseRoundedTrialCut_commutes_class x hb _ s Q hQ
    (D.compression_commutes (32*b) (hEnergy _ measurableSet_Iic).symm hShell) hClamp
    (hEnergy _ measurableSet_Iio).symm (hEnergy _ measurableSet_Ico).symm hSpatial

end QG.Scalar.Scattering
