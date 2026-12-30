import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadLabels
import QG.Scalar.Dynamics.Radiation.JointGraphs.LargeBroadBand
import QG.Scalar.Dynamics.Radiation.Shares.LargeBroadDensity
import QG.Scalar.Dynamics.Radiation.SoftModes.PulseGraphClock

/-! Physical total-energy and interval tests on a single displaced band projection. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral
open Scattering.RadialRegistration (base)
open QG.Canonical.RadialDelay (energy legEnergy)

open private mass_pos from QG.Scalar.Fields.Occupation.SpatialEnergy

set_option autoImplicit false

/-- The total-energy lower band and all interval upper bands hold on one
approximating column, with a uniform cost per band. -/
theorem broad_physical_bands (c : Constants) (m : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ (I : Finset (Set ℝ)), (∀ s ∈ I, MeasurableSet s) →
      ∀ {L b R D : ℝ}, 1 ≤ L → 0 < b →
      ∀ {y : Amp}, SmoothEnergy y → Amplitude (toAmp c y) →
      ∀ {v : completedHilbert.E}, (base c).F.energy.graphBound m v (2*D*R^m) →
      let f := toAmp c y
      let u : completedHilbert.E := pulseLabFrame (base c) completedSectors L (L • f) v
      let z := normAmp (weightAmp (fun k => (1 + ‖k‖)^(m+1)) f)
      ∃ x : completedHilbert.E,
        ‖u - x‖ ≤ ((I.card : ℝ) + 1) * (((L*b)^m)⁻¹ * ((c.mass⁻¹ + K*z)^m * (2*D*R^m))) ∧
        ∀ n, ∀ᵐ k ∂volume, completedSectors.wave n x k ≠ 0 →
          L * (normAmp y^2 / c.mass - b) ≤ energy c k ∧
          ∀ s ∈ I, (∑ i, s.indicator id (legEnergy c (L • k i))) ≤
            L^2 * (normAmp (((legEnergy c) ⁻¹' s).indicator y)^2 / c.mass + b) := by
  classical
  have hc := mass_pos c
  have hκ : 0 ≤ c.mass⁻¹ := inv_nonneg.mpr hc.le
  obtain ⟨K, hK, hCut⟩ := broad_band_intersection_finite (c := c) completedSectors hκ m
  refine ⟨K, hK, ?_⟩
  intro I hI L b R D hL hb y hy hf v hGraph f u z
  let T : Option ↥I → Set ℝ
    | none => univ
    | some i => i.val
  have hT (i : Option ↥I) : MeasurableSet (T i) := by
    cases i with
    | none => exact MeasurableSet.univ
    | some s => exact hI s.val s.property
  let w (i : Option ↥I) (p : Space3) := (T i).indicator id (legEnergy c p)
  have hLeg : Measurable (legEnergy c) := (measurable_const.mul measurable_norm).div_const _
  have hw (i : Option ↥I) : Measurable (w i) :=
    (measurable_id.indicator (hT i)).comp hLeg
  have hWeight (i : Option ↥I) (p : Space3) : |w i p| ≤ c.mass⁻¹ * (c.hbar * ‖p‖) := by
    have hω : 0 ≤ c.hbar * ‖p‖ := mul_nonneg c.quantum.le (norm_nonneg p)
    change |(T i).indicator id (legEnergy c p)| ≤ _
    by_cases hp : legEnergy c p ∈ T i
    · rw [indicator_of_mem hp, id_eq, legEnergy, abs_of_nonneg (div_nonneg hω hc.le),
        div_eq_mul_inv, mul_comm (c.hbar * ‖p‖) c.mass⁻¹]
    · rw [indicator_of_notMem hp, abs_zero]
      exact mul_nonneg hκ hω
  have hCenter (i : Option ↥I) :
      (pairAmp f (weightAmp (w i) f)).re =
        normAmp (((legEnergy c) ⁻¹' T i).indicator y)^2 / c.mass :=
    broad_interval_center c hy (hT i)
  obtain ⟨q, hq, hqN⟩ := hGraph
  have hq' : Graph ((completedSectors.fock c.hbar).energy.power m) v q := hq
  obtain ⟨x, hClose, hSupport⟩ := hCut (Option ↥I) w hw hWeight hL hf
    (broad_positive_valid c hy hf) hq' b hb
  have hCard : (Fintype.card (Option ↥I) : ℝ) = (I.card : ℝ) + 1 := by
    rw [Fintype.card_option, Fintype.card_coe, Nat.cast_succ]
  change ‖u - x‖ ≤ (Fintype.card (Option ↥I) : ℝ) *
    (((L*b)^m)⁻¹ * ((c.mass⁻¹ + K*z)^m * ‖q‖)) at hClose
  rw [hCard] at hClose
  have hLpos := zero_lt_one.trans_le hL
  refine ⟨x, hClose.trans ?_, fun n => ?_⟩
  · have hPrice : 0 ≤ (c.mass⁻¹ + K*z)^m :=
      pow_nonneg (add_nonneg hκ (mul_nonneg hK (Real.sqrt_nonneg _))) m
    have hTail : 0 ≤ ((L*b)^m)⁻¹ := inv_nonneg.mpr (pow_nonneg (mul_nonneg hLpos.le hb.le) m)
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqN hPrice) hTail) (by positivity)
  · filter_upwards [hSupport n] with k hk
    intro hne
    constructor
    · have hCenterNone : (pairAmp f (weightAmp (w none) f)).re = normAmp y^2 / c.mass := by
        simpa only [T, preimage_univ, indicator_univ] using hCenter none
      have hScale (p : Space3) : legEnergy c (L • p) = L * legEnergy c p := by
        simp only [legEnergy, norm_smul, Real.norm_of_nonneg hLpos.le]
        ring
      have hEnergy : energy c k = ∑ i, legEnergy c (k i) := by
        simp only [energy, Boson.freeTotal_time, legEnergy, Finset.sum_div]
      have hSum : (∑ i, w none (L • k i)) = L * energy c k := by
        simp only [w, T, indicator_univ, id_eq, hScale, hEnergy, Finset.mul_sum]
      have hlo := (hk hne none).1
      change L^2 * ((pairAmp f (weightAmp (w none) f)).re - b) ≤
        ∑ i, w none (L • k i) at hlo
      rw [hCenterNone, hSum] at hlo
      apply le_of_mul_le_mul_left _ hLpos
      calc
        L * (L * (normAmp y^2 / c.mass - b)) = L^2 * (normAmp y^2 / c.mass - b) := by ring
        _ ≤ _ := hlo
    · intro s hs
      let i : Option ↥I := some ⟨s, hs⟩
      have hhi := (hk hne i).2
      change (∑ j, w i (L • k j)) ≤ L^2 * ((pairAmp f (weightAmp (w i) f)).re + b) at hhi
      rw [hCenter i] at hhi
      exact hhi

end QG.Scalar.Dynamics.Radiation
