import QG.Canonical.BlackHoles.AbsoluteMean
import QG.Boson.AmpSpace
import QG.Scalar.Geometry.Normalization.CalibrationReadings
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! Fixed-stage bounds for transported calibration readings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Canonical Canonical.BH.Calibration Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The signed contraction uses the absolute weights of precisely the
chosen covariance difference. -/
theorem covariance_contract_bound {p : Prior} {n : ℕ} {S : Tangent} (D : Difference p n S)
    (f : Amp → ℝ) {F : ℝ} (hF : ∀ i, |f (D.dir i)| ≤ F) :
    |D.contract f| ≤ (∑ i, |D.weight i|) * F := by
  unfold Difference.contract
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hF i) (abs_nonneg _)

/-- The transported second reading has the same quadratic cost in all
regular directions of the chosen control at a fixed compact stage. -/
theorem relative_reading_bound {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : ScalarModel.Field x} (A : Canonical.BH.Continuation g J) (p : Prior)
    {K : Set ℝ} (hK : IsCompact K) (n : ℕ)
    (T : ∀ a ∈ K, Control p w A a n) {M V W E : ℝ}
    (hM : 0 ≤ M)
    (hMass : ∀ a (ha : a ∈ K), |multiplier (T a ha).diff (T a ha).mass| ≤ M)
    (hVel : ∀ a (ha : a ∈ K), Amplitude (T a ha).velocity ∧ normAmp (T a ha).velocity ≤ V)
    (hWeight : ∀ a (ha : a ∈ K), ∑ i, |(T a ha).diff.weight i| ≤ W)
    (hRay : ∀ a (ha : a ∈ K), ∀ i, xNorm 6 (toEnergy units ((T a ha).diff.dir i)) ≤ E) :
    ∃ L > 0, ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ a (ha : a ∈ K), ∀ t ∈ K, ∀ b, Annular b →
        |relative (T a ha) t b| ≤ M * (2 * (L * V) * normAmp b) + W * (C b * E ^ 2) / 2 := by
  obtain ⟨_, _, _, _, L, hL, _, _, _, _, _, _, _, _, _, hmove⟩ := A.moves K hK
  obtain ⟨C, hC, hreading⟩ := EinsteinFlow.continuation_readings_on_compact_dates A hK
  refine ⟨L, hL, C, hC, fun a ha t ht b hb => ?_⟩
  obtain ⟨B, hB, _, hrelative⟩ := hreading ha ht b hb
  let D := (T a ha).diff
  let v := (A.tangent a t).direct (T a ha).velocity
  have hv : Amplitude v := ((A.tangent a t).continuous.1.choose_spec _ (hVel a ha).1).1
  have hvn : normAmp v ≤ L * V := by
    have h := ((hmove a ha).2.1 t ht).1 _ (hVel a ha).1
    exact ((le_add_of_nonneg_right (Real.sqrt_nonneg _)).trans h).trans
      (mul_le_mul_of_nonneg_left (hVel a ha).2 hL.le)
  have hsig : |signal v b| ≤ 2 * (L * V) * normAmp b := by
    rw [signal, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_assoc]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans
      ((Boson.pair_bound hv hb.1).trans (mul_le_mul_of_nonneg_right hvn (Real.sqrt_nonneg _)))) zero_le_two
  let f (u : Amp) := B (coordinates 6 (toEnergy units u)) (coordinates 6 (toEnergy units u))
  have hdiag (i : Fin D.size) : |f (D.dir i)| ≤ C b * E ^ 2 := by
    let z := coordinates 6 (toEnergy units (D.dir i))
    have hz : ‖z‖ ≤ E := (coordinates_norm_le_xNorm ((D.regular i).2 6)).trans (hRay a ha i)
    calc
      _ = ‖B z z‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖B z‖ * ‖z‖ := (B z).le_opNorm z
      _ ≤ (‖B‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (B.le_opNorm z) (norm_nonneg _)
      _ = ‖B‖ * ‖z‖ ^ 2 := by ring
      _ ≤ C b * E ^ 2 := mul_le_mul hB (pow_le_pow_left₀ (norm_nonneg _) hz 2)
        (sq_nonneg _) (hC b)
  have hterm := (covariance_contract_bound D f hdiag).trans
    (mul_le_mul_of_nonneg_right (hWeight a ha) (mul_nonneg (hC b) (sq_nonneg E)))
  rw [hrelative (T a ha)]
  change |multiplier D (T a ha).mass * signal v b + D.contract f / 2| ≤ _
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_mul (hMass a ha) hsig (abs_nonneg _) hM
  · rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right hterm zero_le_two

/-- Once the fresh trial has its scaled mean bound, the relative
comparison and a bounded classical correction give the same subpower
absolute estimate for the actual transported control. -/
theorem absolute_of_incoming_and_relative {c : Constants} {x : Realized c}
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    {w : ScalarModel.Field x} {A : Canonical.BH.Continuation g J} {p : Prior} {n : ℕ}
    {K I : Set ℝ} (T : ∀ a ∈ K, Control p w A a n) (b : Amp) (y : ℝ → ℝ → ℝ → Amp)
    {C : ℝ}
    (hrel : ∀ a (ha : a ∈ K), ∀ t ∈ I, |relative (T a ha) t b| ≤ C)
    (hcomp : ∀ᶠ R in atTop, ∀ a (ha : a ∈ K), ∀ t ∈ I, comparison (T a ha) R t b 1)
    (hincoming : ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K, ∀ t ∈ I,
      |meanDeviation (incoming w A a R t) R (y a R t) b| ≤ R ^ ε) :
    ∀ ε > (0 : ℝ), ∀ᶠ R in atTop, ∀ a (ha : a ∈ K), ∀ t ∈ I,
      Absolute (T a ha) R t (y a R t) b ε := by
  intro ε hε
  have hε₂ := half_pos hε
  filter_upwards [hcomp, hincoming (ε / 2) hε₂, eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop hε₂).eventually_ge_atTop (max 2 (C + 1))] with R hcom hin hR hl a ha t ht
  let e := R * (mean (controlLaw (T a ha) R t) b - mean (incoming w A a R t) b)
  have he : |e| ≤ C + 1 := by
    have hC' : |e - relative (T a ha) t b| ≤ 1 := (hcom a ha t ht).1
    have hsplit : e = (e - relative (T a ha) t b) + relative (T a ha) t b := by abel
    calc
      |e| = |(e - relative (T a ha) t b) + relative (T a ha) t b| := congrArg abs hsplit
      _ ≤ |e - relative (T a ha) t b| + |relative (T a ha) t b| := abs_add_le _ _
      _ ≤ C + 1 := by linarith only [hC', hrel a ha t ht]
  let q := R ^ (ε / 2)
  have hq₂ : 2 ≤ q := (le_max_left _ _).trans hl
  have hCq : C + 1 ≤ q := (le_max_right _ _).trans hl
  have hqeps : q ^ 2 = R ^ ε := by
    rw [pow_two, ← Real.rpow_add (zero_lt_one.trans_le hR)]
    congr 1
    ring
  have hin' := hin a ha t ht
  have hsum : q + q ≤ R ^ ε := by rw [← hqeps]; nlinarith only [hq₂, mul_nonneg (show 0 ≤ q by linarith) (sub_nonneg.mpr hq₂)]
  have hsplit : meanChangeAt (T a ha) R t (y a R t) b =
      meanDeviation (incoming w A a R t) R (y a R t) b + e := by
    unfold meanChangeAt meanDeviation e
    ring
  constructor
  · rw [hsplit]
    exact (abs_add_le _ _).trans ((add_le_add hin' (he.trans hCq)).trans hsum)
  · exact hin'.trans ((le_add_of_nonneg_right (zero_le_two.trans hq₂)).trans hsum)

end QG.Scalar.Geometry
