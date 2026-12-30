import QG.Scalar.Geometry.Normalization.CalibrationPhysicalBlank
import QG.Scalar.Geometry.Normalization.CalibrationPriorReading

/-! Approximation of the waited physical blank by the saved prior modes. -/

noncomputable section
open Filter Set

namespace QG.Scalar.Geometry
open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Canonical.BH.Calibration

open private part_pythagorean from QG.Scalar.Geometry.Normalization.RecenterBlank

/-- At a fixed stage the variance of the waited physical blank is
approximated by the saved prior projection, with an additional explicit
tail bound when its complementary component is returned by the actual
inverse tangent. The inverse bound is common on compact entrance dates. -/
theorem calibration_physicalBlank_prior_variance {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) (p : Prior) {K : Set ℝ} (hK : IsCompact K) :
    ∃ L > (0 : ℝ), ∀ a ∈ K, ∀ n, ∀ R > (0 : ℝ), ∀ f, Amplitude f →
      let S := A.tangent a p.date
      let e := calibrationBlankRootError E b f R
      let r := f - part p n f
      let V := centred (column w a R p.date x.o) f
      |V - normAmp (part p n f) ^ 2| ≤ e * (2 * normAmp f + e) + normAmp r ^ 2 ∧
      |V - gaussian p n S (S.inverse f)| ≤
        e * (2 * normAmp f + e) + (1 + L ^ 2) * normAmp r ^ 2 := by
  obtain ⟨_, _, _, _, L, hL, _, _, _, _, _, _, _, _, _, hMove⟩ :=
    A.moves (insert p.date K) (hK.insert _)
  refine ⟨L, hL, fun a ha n R hR f hf => ?_⟩
  let S := A.tangent a p.date
  let e := calibrationBlankRootError E b f R
  let r := f - part p n f
  let V := centred (column w a R p.date x.o) f
  have hInverse (q : Amp) (hq : Amplitude q) : normAmp (S.inverse q) ≤ L * normAmp q := by
    have h := ((hMove a (mem_insert_of_mem _ ha)).2.1 p.date (mem_insert _ _)).1 q hq
    exact (le_add_of_nonneg_left (Real.sqrt_nonneg _)).trans h
  have hBlank : |V - normAmp f ^ 2| ≤ e * (2 * normAmp f + e) :=
    calibration_physicalBlank_variance_bound w hAssigned E F b hx p a p.date hR hf
  refine ⟨(abs_sub_le _ (normAmp f ^ 2) _).trans (add_le_add hBlank ?_),
    (abs_sub_le _ (normAmp f ^ 2) _).trans (add_le_add hBlank ?_)⟩
  · rw [← part_pythagorean p n hf, add_sub_cancel_left, abs_of_nonneg (sq_nonneg _)]
  · rw [abs_sub_comm]
    exact gaussian_inverse_error_bound p n S hInverse hf

/-- Polarized covariance of the physical blank and the finite prior
Gaussian agree up to the two physical probe errors and the two
complementary tails, with the original plus and minus tests. -/
theorem calibration_physicalBlank_prior_covariance {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) (p : Prior) {K : Set ℝ} (hK : IsCompact K) :
    ∃ L > (0 : ℝ), ∀ a ∈ K, ∀ n, ∀ R > (0 : ℝ), ∀ f h,
      Amplitude f → Amplitude h →
      let S := A.tangent a p.date
      let μ := column w a R p.date x.o
      let V (q : Amp) := gaussian p n S (S.inverse q)
      let err (q : Amp) :=
        let e := calibrationBlankRootError E b q R
        e * (2 * normAmp q + e) + (1 + L ^ 2) * normAmp (q - part p n q) ^ 2
      |(centred μ (f + h) - centred μ (f - h)) / 4 - (V (f + h) - V (f - h)) / 4| ≤
        (err (f + h) + err (f - h)) / 4 := by
  obtain ⟨L, hL, H⟩ := calibration_physicalBlank_prior_variance w hAssigned E F b hx A p hK
  refine ⟨L, hL, fun a ha n R hR f h hf hh => ?_⟩
  intro S μ V err
  have hp : |centred μ (f + h) - V (f + h)| ≤ err (f + h) :=
    (H a ha n R hR (f + h) (amplitude_add hf hh)).2
  have hm : |centred μ (f - h) - V (f - h)| ≤ err (f - h) :=
    (H a ha n R hR (f - h) (amplitude_sub hf hh)).2
  rw [← sub_div, show
    centred μ (f + h) - centred μ (f - h) - (V (f + h) - V (f - h)) =
      (centred μ (f + h) - V (f + h)) - (centred μ (f - h) - V (f - h)) by ring,
    abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hp hm)) (by norm_num)

/-- For the actual physical blank the prior net clause needs only the
transported variance comparison of the loaded control law. -/
theorem calibration_prior_net_of_control_variance {c : Constants} {x : Realized c}
    (w : Field x) {factors : Factors x} (hAssigned : Assigned x factors)
    (E : Shear c) (F : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = E.boundary F b)
    {P : ScalarModel.BH.Shape} {width J : ℝ} {g : ScalarModel.BH.Geometry P width}
    (A : Canonical.BH.Continuation g J) (p : Prior) (l : Ladder)
    (T : ∀ a, ∀ n, Control p w A a n) {K : Set ℝ} (hK : IsCompact K)
    (hVariance : ∀ q, Annular q → ∀ η > (0 : ℝ), ∀ᶠ R in atTop, ∀ a ∈ K,
      let S := A.tangent a p.date
      |centred (controlLaw (T a (l.index R)) R p.date) q -
        gaussian p (l.index R) S (S.inverse q)| ≤ η) :
    ∀ f h, Annular f → Annular h → ∀ ε > (0 : ℝ),
      ∀ᶠ R in atTop, ∀ a ∈ K,
        |net (controlLaw (T a (l.index R)) R p.date) (column w a R p.date x.o) f h| ≤ ε := by
  apply calibration_prior_net_of_variance A p l T hK
  intro q hq η hη
  filter_upwards [hVariance q hq η hη,
    calibration_physicalBlank_variance_eventually w hAssigned E F b hx p hq hη]
    with R hControl hBlank a ha
  exact ⟨hControl a ha, hBlank a p.date⟩

end QG.Scalar.Geometry
