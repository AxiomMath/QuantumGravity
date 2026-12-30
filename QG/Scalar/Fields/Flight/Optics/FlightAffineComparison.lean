import QG.Scalar.Fields.Flight.Optics.FlightAffineLimits
import QG.Scalar.Fields.Flight.Optics.FlightPhysicalTests
import QG.Scalar.Measurements.NullFaces.Flux.StationProbeInverse

/-! Compact-source comparisons from finite angular tests on a single
positive affine cone. No extension of the inverse is used. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical.Null QG.Scalar.Laboratory QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096

private theorem probe_reading {B M : ℝ} {T : Amp → FaceAffineL2 B}
    {a : FaceAffineL2 B} {d y : ℝ} (hM : 0 ≤ M) (hd : 0 ≤ d) (hy : 0 ≤ y)
    (h : FlightProbeBounds M T a d)
    (hTest : ∀ r ≥ (0:ℝ), y ≤ r ↔ ∀ f, Annular f → |⟪a,T f⟫_ℝ| ≤ r * normAmp f) :
    d ≤ M*y ∧ y ≤ M*d :=
  ⟨h.2 y hy ((hTest y hy).mp le_rfl), (hTest _ (mul_nonneg hM hd)).mpr h.1⟩

private theorem probe_prices (c : Constants) {M C x u v : ℝ}
    (hM : 1 ≤ M) (hC : 18*M^2 ≤ C) (hx : 0 ≤ x) (hu : 0 ≤ u)
    (h₁ : u ≤ v) (h₂ : v ≤ 9*u)
    (h : Real.sqrt (c.hbar/2*u) ≤ M*x ∧ x ≤ M * Real.sqrt (c.hbar/2*u))
    : M ≤ C ∧ c.hbar*v/C ≤ x^2 ∧ x^2 ≤ C*(c.hbar*v) := by
  have hq := c.quantum
  have hMC : M ≤ C := le_trans (by nlinarith only [hM]) hC
  have hmul := mul_nonneg (half_pos hq).le hu
  have hLow := pow_le_pow_left₀ (Real.sqrt_nonneg _) h.1 2
  have hHigh := pow_le_pow_left₀ hx h.2 2
  rw [Real.sq_sqrt hmul,mul_pow] at hLow
  rw [mul_pow,Real.sq_sqrt hmul] at hHigh
  refine ⟨hMC,(div_le_iff₀ (zero_lt_one.trans_le (hM.trans hMC))).mpr ?_,hHigh.trans ?_⟩
  · calc
      _ ≤ c.hbar * (9*u) := mul_le_mul_of_nonneg_left h₂ hq.le
      _ = 18 * (c.hbar/2*u) := by ring
      _ ≤ 18 * (M^2 * x^2) := mul_le_mul_of_nonneg_left hLow (by norm_num)
      _ = x^2 * (18*M^2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hC (sq_nonneg _)
  · exact mul_le_mul (le_trans (by nlinarith only [sq_nonneg M]) hC)
      (mul_le_mul (half_le_self hq.le) h₁ hu hq.le) hmul
      (zero_le_one.trans (hM.trans hMC))

/-- The two finite estimates use the same response density and the same
flat comparison at the actual length. The constant includes the low-mode
Hardy loss and the factor of two in the restored-energy normalization. -/
theorem flight_affine_comparison {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {τ b C : ℝ} {z : Label} {χ : Test} {θ : Param}
    (P : SeedDiamondRawInputs e z τ b) (hχ : Completion χ) (hz : Seed c χ θ z)
    (hd : Canonical.Regular e (stripHistory z τ)) :
    let D := P.realize hχ hz
    let hb := D.regular.2.2.2.2.2.2.1
    Strict D C true → FacePolarCertified D → StationConeControl D →
    ∀ W : StationEnergyFamily D true,
    (∀ J : StationCompactSource D, ∃ U : SeedMasterMove P hχ hz (W.A J.slab-W.R J.slab),
      W.read modes J.val = U.read modes) →
    ∃ T : Amp → FaceAffineL2 D.B, FlightWardRead P hχ hz T ∧
      ∀ (I : Band) (M : ℝ), 1 ≤ M →
      (∀ (G : Profile) (s : Finset ModeIndex) (hG : smoothList G (Ioo 0 D.B)),
        Function.support G ⊆ ↑s →
        let a := facePosition hb (faceEnergyDomain_smooth (positive := true) hb hG)
        let g := stationFlatSum c I s G
        FlightProbeBounds M T a (normAmp g) ∧
          FlightProbeBounds M (T ∘ toEnergy c) a (normAmp (toEnergy c g))) →
      ∀ K ≥ 18*M^2, W.comparison K := by
  intro D hb hStrict hCert hc W hMaster
  obtain ⟨T,hT,hDual⟩ := flight_physical_tests P hχ hz hd hStrict hCert hc W hMaster
  refine ⟨T,hT,?_⟩
  intro I M hM hTest K hK J F d
  have hM₀ := zero_le_one.trans hM
  have hF := W.read_energy modes J
  obtain ⟨hHalf,hEnergy⟩ := flight_affine_limits c I hb hM₀ T hTest hF
  obtain ⟨hl,hu⟩ := probe_reading hM₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hHalf
    (fun r hr => (hDual J r hr).1)
  have hRest := probe_reading hM₀ (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) hEnergy
    (fun r hr => (hDual J r hr).2)
  obtain ⟨_,h₁,h₂⟩ := flight_low_orders hb hF
  obtain ⟨hMK,hRest'⟩ := probe_prices c hM hK (Real.sqrt_nonneg _) ENNReal.toReal_nonneg
    h₁ h₂ hRest
  refine ⟨⟨(div_le_iff₀ (zero_lt_one.trans_le (hM.trans hMK))).mpr ?_,
    hu.trans (mul_le_mul_of_nonneg_right hMK (Real.sqrt_nonneg _))⟩,hRest'⟩
  rw [mul_comm]
  exact hl.trans (mul_le_mul_of_nonneg_right hMK (Real.sqrt_nonneg _))

end QG.Scalar.Fields
