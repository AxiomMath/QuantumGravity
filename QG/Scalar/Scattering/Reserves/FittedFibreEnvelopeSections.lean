import QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
import QG.Scalar.Scattering.Reserves.FittedReserveClassTransport
import QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityTransport

/-! Localizing an installed column in momentum preserves its exact
radial profile, including its prescribed axial phase. -/

noncomputable section
open Set Filter MeasureTheory QG.ScalarModel QG.Recognition QG.Canonical QG.Scalar.Binding
open scoped Classical ENNReal

namespace QG.Scalar.Scattering

open CellFrame (atSpatial)
open CellReserve RadialDelay LogMass CellProfiles
open BindingSourceBundle (InternalFibre MomentumBundle)
open private cartesian_reserveProfile_cut from QG.Scalar.Scattering.Reserves.FittedFibreEnvelopeRange
open private trialNormalization trialJacobian_pos trialSpatialChart_quasi
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialPhysicalBundle
open private cutReserveWave cutReserveWave_valid cutReserveWave_atSpatial
  from QG.Scalar.Scattering.Reserves.FourReservePhysicalSection
open private cutLargeReserveWave from QG.Scalar.Scattering.Reserves.LargeReservePhysicalSection
open private ae_prod_iff_ae_ae_null from QG.Scalar.Scattering.AnnularFrames.CellAnnularLabVelocityTransport
open private measurableSet_eligible from QG.Scalar.Scattering.Reserves.CellProfile

private theorem fourSection_wave {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) (v : trialPositive x)
    (hBundle : ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
      B.indicator (fourReserveInternalColumn c M ϑ j right s odd k) P) :
    x.F.wave 4 (v : x.H.E) =ᵐ[volume] cutReserveWave (c := c) M ϑ j right s odd k B := by
  let J := trialSpatialChart c 3
  let W := x.F.wave 4 (v : x.H.E)
  let V := cutReserveWave (c := c) M ϑ j right s odd k B
  have hValid : SymmetricSector V := cutReserveWave_valid x M ϑ j right s odd k hB hEligible hFin
  have hNorm : (trialNormalization c : ℂ) ≠ 0 := by
    exact_mod_cast (Real.rpow_pos_of_pos (trialJacobian_pos c) _).ne'
  have hEach (σ : Spins 4) : ∀ᵐ q ∂volume, W q σ = V q σ := by
    have hEq : ∀ᵐ P ∂volume, ∀ᵐ q ∂volume, W (atSpatial c P q) σ = V (atSpatial c P q) σ := by
      filter_upwards [hBundle, trialPositiveBundle_ae x v 3 σ,
        ae_fourReserveInternalColumn_wave c M ϑ j right s odd] with P h₁ h₂ h₃
      by_cases hp : P ∈ B
      · rw [h₁, indicator_of_mem hp] at h₂
        filter_upwards [h₂, h₃ (hEligible hp) k] with q hq hcol
        apply mul_left_cancel₀ hNorm
        rw [← hq, hcol σ, show V (atSpatial c P q) σ =
          cutReserveWave (c := c) M ϑ j right s odd k B (atSpatial c P q) σ from rfl,
          cutReserveWave_atSpatial x, ite_eq_left hp]
      · rw [h₁, indicator_of_notMem hp] at h₂
        filter_upwards [h₂, Lp.coeFn_zero (E := ℂ) (p := 2) (μ := volume)] with q hq hz
        apply mul_left_cancel₀ hNorm
        rw [← hq, show V (atSpatial c P q) σ =
          cutReserveWave (c := c) M ϑ j right s odd k B (atSpatial c P q) σ from rfl,
          cutReserveWave_atSpatial x, ite_eq_right hp]
        exact hz
    have hQuasi := trialSpatialChart_quasi c 3
    have hW : AEStronglyMeasurable (fun z : Space3 × Shell 3 => W (J z) σ)
        ((volume : Measure Space3).prod (volume : Measure (Shell 3))) :=
      ((x.F.valid 4 (v : x.H.E)).1 σ).aestronglyMeasurable.comp_quasiMeasurePreserving hQuasi
    have hV : AEStronglyMeasurable (fun z : Space3 × Shell 3 => V (J z) σ)
        ((volume : Measure Space3).prod (volume : Measure (Shell 3))) :=
      (hValid.1 σ).aestronglyMeasurable.comp_quasiMeasurePreserving hQuasi
    have hProd : ∀ᵐ z ∂(volume : Measure Space3).prod (volume : Measure (Shell 3)), W (J z) σ = V (J z) σ :=
      (ae_prod_iff_ae_ae_null (hW.nullMeasurableSet_eq_fun hV)).mpr hEq
    have hScaled : ∀ᵐ z ∂(trialSpatialMeasure c).prod (volume : Measure (Shell 3)), W (J z) σ = V (J z) σ := by
      rw [trialSpatialMeasure, Measure.prod_smul_left]
      exact Measure.ae_smul_measure hProd _
    have hShell := ((trialSpatialChart_measurePreserving c 3).symm J).quasiMeasurePreserving.ae hScaled
    exact hShell.mono fun q hq => by
      change W (J (J.symm q)) σ = V (J (J.symm q)) σ at hq
      rwa [J.apply_symm_apply] at hq
  exact (ae_all_iff.mpr hEach).mono fun _ h => funext h

/-- Both four-particle reserve sequences have their localized sections in
the full radial range for the four-particle profile. -/
theorem exists_fourReserveEnvelopeSection {c : Constants} (x : Realized c) (M : UpperMesh) (ϑ : Cutoff)
    (j : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ) {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    ∃ v : trialPositive x, tensorRange (n := 4) x (fourProfile c M ϑ j) (fun _ => univ) v.val ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (fourReserveInternalColumn c M ϑ j right s odd k) P := by
  obtain ⟨v, hFour, hBundle⟩ := exists_fourReservePhysicalSection x M ϑ j right s odd k hB hEligible hFin
  have hWave := fourSection_wave x M ϑ j right s odd k hB hEligible hFin v hBundle
  have hN : x.F.number.P {(4 : ℝ)} v.val = v.val := congrArg Subtype.val hFour
  refine ⟨v, ⟨?_, ?_⟩, hBundle⟩
  · intro l hl
    have hne : (l : ℝ) ≠ 4 := by exact_mod_cast hl
    have hw := x.F.count {(4 : ℝ)} (measurableSet_singleton _) l v.val
    rw [hN] at hw
    exact hw.mono fun q hq => by
      change x.F.wave l v.val q = (0 : Spins l → ℂ)
      simpa only [mem_singleton_iff, hne, ite_false] using hq
  · let u := fourReserveShapeColumn right s odd k
    refine ⟨fun P q => if P ∈ B then (Complex.I ^ s) • u P q else 0, (fun _ _ h => (h (mem_univ _)).elim), ?_⟩
    refine hWave.trans (ae_of_all _ fun q => ?_)
    rw [cartesian_reserveProfile_cut (n := 2)]
    rfl

/-- Both large-count reserve sequences retain the exact profile associated
to their frozen count after a localized physical section is taken. -/
theorem exists_largeReserveEnvelopeSection {c : Constants} {M : UpperMesh} (x : Realized c)
    (C : Blocks M) (ϑ : Cutoff) (j m : ℕ) (right : Bool) (s : ℤ) (odd : Bool) (k : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) {B : Set Space3} (hB : MeasurableSet B)
    (hEligible : B ⊆ {P | eligible c M j P}) (hFin : volume B < ⊤) :
    ∃ v : trialPositive x, tensorRange (n := (2 + (m + 1)) + 1) x (largeProfile c M ϑ j m)
        (fun _ => univ) v.val ∧
      ∀ᵐ P : Space3 ∂volume, trialPositiveBundle x v P =
        B.indicator (largeReserveInternalColumn (c := c) C ϑ j m right s odd k) P := by
  obtain ⟨v, hw, hz, hBundle⟩ := exists_largeReservePhysicalSection x C ϑ j m right s odd k hfloor hB hEligible hFin
  let u : Space3 → Shell ((2 + (m + 1)) + 1) → Spins ((2 + (m + 1)) + 1) → ℂ :=
    reserveHalfOccupationColumn (c := c) C ϑ j m right s odd k
  refine ⟨v, ⟨hz, fun P q => if P ∈ B then (Complex.I ^ s) • u P q else 0,
    (fun _ _ h => (h (mem_univ _)).elim), ?_⟩, hBundle⟩
  refine hw.trans (ae_of_all _ fun q => ?_)
  exact (cartesian_reserveProfile_cut (n := (m + 1) + 1) (largeProfile c M ϑ j m) u B (Complex.I ^ s) q).symm

end QG.Scalar.Scattering
