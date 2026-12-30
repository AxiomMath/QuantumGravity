import QG.Scalar.Fields.Flight.Optics.FlightAffineClock
import QG.Scalar.Fields.Flight.Optics.FlightEvenModes
import QG.Scalar.Fields.Flight.Optics.FlightLowModes
import QG.Scalar.Fields.Flight.Optics.FlightOddModes
import QG.Scalar.Fields.Flight.Optics.FlightPolarRead
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterTrace
import QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

/-! Smooth affine representatives of every mode of a single signed Green pair. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open private seedPhysicalAffineRead_eval from QG.Scalar.Measurements.NullFaces.MasterFields.SeedPhysicalPolarRead
open private stationFluxAffine_image from QG.Scalar.Measurements.NullFaces.Flux.StationFluxAffine

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}

private theorem signed_radial_jets (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D →
    ∀ {K R A : Source}, Green c D.g D.field D.slab K R true →
      Green c D.g D.field D.slab K A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
      ∃ L ≥ (0:ℝ), ∀ j, ∃ f : ℝ → ℝ,
        EqOn f (fun r => V.read H j (D.affine r)) (Ioc 0 D.rim) ∧
        ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 f r ∧
          ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ L / ((j.degree:ℝ)+1)^9 := by
  intro D hStrict hCert K R A hR hA V H
  let v := movePoints D.g D.field (A-R) V.ξ
  let Y := seedTraceRawEven P V.K V.E H
  have hY (j : ModeIndex) (r : ℝ) (hr : r ∈ Icc 0 D.rim) (m : ℕ) : ContDiffAt ℝ m (Y j) r :=
    P.traceRawEven_smoothAt V.metricSmooth V.onCut H j hr m
  obtain ⟨L₀,hL₀,hLow⟩ := flight_low_modes P hχ hz hStrict H (A-R) v Y
    (fun j _ => hY j)
    (fun j _ _ _ hr => P.traceRawEven_agrees hχ hz v V.K V.E V.metric V.scalar H j hr)
  obtain ⟨L₁,hL₁,hOdd⟩ := flight_odd_modes P hχ hz hR hA H v Y
  obtain ⟨M,hM,hEven⟩ := flight_even_modes P V.metricSmooth V.onCut H
  obtain ⟨B,hB,hHigh⟩ := flight_polar_read P hχ hz hCert
  let L := max (max L₀ L₁) (B*M)
  refine ⟨L,hL₀.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro j
  let d := ((j.degree:ℝ)+1)^9
  have hd : 0 < d := by dsimp [d]; positivity
  have enlarge {f : ℝ → ℝ} {Q : ℝ} (hQ : Q ≤ L)
      (hf : ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 f r ∧
        ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ Q / d) :
      ∀ r ∈ Icc 0 D.rim, ContDiffAt ℝ 6 f r ∧
        ∀ m : ℕ, m ≤ 6 → |iteratedDeriv m f r| ≤ L / d :=
    fun r hr => ⟨(hf r hr).1,fun m hm => ((hf r hr).2 m hm).trans
      (div_le_div_of_nonneg_right hQ hd.le)⟩
  by_cases hj : j.type = .odd
  · obtain ⟨f,he,hf⟩ := hOdd j hj
    exact ⟨f,he,enlarge ((le_max_right _ _).trans (le_max_left _ _)) hf⟩
  by_cases hdeg : 2 ≤ j.degree
  · obtain ⟨f,he,hf⟩ := hHigh j hdeg (Y j) (M/d) (div_nonneg hM hd.le) (hY j) (hEven j)
    refine ⟨f,?_,enlarge (le_max_right _ _) ?_⟩
    · intro r hr
      change f r = seedPhysicalAffineRead D H (A-R) v Y j (D.affine r)
      rw [seedPhysicalAffineRead_eval D H (A-R) v Y j hr,ite_eq_right hj,ite_eq_left hdeg]
      exact he hr
    · simpa only [← mul_div_assoc] using hf
  · obtain ⟨f,he,hf⟩ := hLow j hj (Nat.lt_of_not_ge hdeg)
    exact ⟨f,he,enlarge ((le_max_left _ _).trans (le_max_left _ _)) hf⟩

/-- The second-slot read can have a nonzero rim value. Its derivative
has a fifth-order Taylor bound all the way to both affine endpoints. -/
theorem flight_modal_read (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) :
    let D := P.realize hχ hz
    Strict D C true → FacePolarCertified D →
    ∀ {K R A : Source}, Green c D.g D.field D.slab K R true →
      Green c D.g D.field D.slab K A false →
      ∀ (V : SeedMasterMove P hχ hz (A-R)) (H : Harmonics),
      ∃ (g : Profile) (M : ℝ), 0 ≤ M ∧ (∀ j, EqOn (V.read H j) (g j) (Ioo 0 D.B)) ∧
        (∀ j t, t ∈ Icc 0 D.B → ContDiffAt ℝ 1 (g j) t) ∧
        ∀ j t, t ∈ Icc 0 D.B → ContDiffAt ℝ 5 (deriv (g j)) t ∧
          |deriv (g j) t| ≤ M / ((j.degree:ℝ)+1)^9 ∧
          |iteratedDeriv 5 (deriv (g j)) t| ≤ M / ((j.degree:ℝ)+1)^9 := by
  intro D hStrict hCert K R A hR hA V H
  obtain ⟨M,hM,h⟩ := signed_radial_jets P hχ hz hStrict hCert hR hA V H
  choose f hf hJet using h
  obtain ⟨L,hL,hClock⟩ := flight_affine_clock P hχ hz
  choose g hEq hg using fun j => hClock (by positivity) (hJet j)
  refine ⟨g,L*M,mul_nonneg hL hM,?_,fun j t ht => (hg j t ht).1.of_le (by norm_num),?_⟩
  · intro j
    rw [← stationFluxAffine_image D]
    rintro _ ⟨r,hr,rfl⟩
    exact (hf j (Ioo_subset_Ioc_self hr)).symm.trans (hEq j r (Ioo_subset_Icc_self hr)).symm
  · intro j t ht
    obtain ⟨hSmooth,h₁,h₅⟩ := hg j t ht
    rw [mul_div_assoc]
    exact ⟨(hSmooth.fderiv_right (m := 5) (by norm_num)).clm_apply contDiffAt_const,h₁,h₅⟩

end QG.Scalar.Fields
