import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalPrices
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGraph
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalCopyTrueMarker

/-! The hard-price localized Bose isometry in the pure filling sector. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Scalar.Laboratory
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice

open QG.Canonical.BodyPlacement (Supported RotationSinglet nearestScale)
open PhysicalCopyTrueMarker (dilation dilation_bounds referenceRadius referenceScale_eq)
open PhysicalFillingGeometry (scale)
open PhysicalLargeFilling (target)
open QG.Scalar.Binding.PressureFillingBinMenu (RadialProfile)
open QG.Scalar.Binding.PressureFillingPhysicalBoseMenu (radialBands rounded_degree_le)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open QG.Scalar.Binding.PressureFillingPhysicalPrices (oneDate_localized_physical_prices)
open QG.Scalar.Binding.PressureFillingPriceChart
open private nearestScale_div_tendsto from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateEquatorNativeLower

variable {c : Constants} {x : Realized c} {radius : Radius}

/-- Both spectral widths leave room on the original physical scale for the marker. -/
def windowWidth (m τ : ℝ) : ℝ := m ^ (-1 + 2 * (τ / 4) : ℝ)

/-- Half of the radius on which the flat marker density is constant. -/
def momentumBudget (q : ℕ) (τ : ℝ) : ℝ := dilation q * referenceRadius q τ / 4

theorem eventually_width_lt_budget {τ : ℝ} (hτ : 0 < τ) (hupper : τ ≤ 1) :
    ∀ᶠ m : ℝ in atTop, ∀ q : ℕ, 0 < q → scale q = nearestScale m →
      windowWidth m τ < momentumBudget q τ := by
  let L : ℝ := (32 : ℝ) ^ (-1 + τ : ℝ)
  have hL : 0 < L := Real.rpow_pos_of_pos (by norm_num) _
  have he : 0 < τ/2 := by positivity
  filter_upwards [nearestScale_div_tendsto.eventually_lt_const (show (1 : ℝ) < 2 by norm_num),
    (tendsto_rpow_atTop he).eventually_gt_atTop L⁻¹, eventually_gt_atTop (0 : ℝ)]
    with m hnear hpow hm q hq hq'
  have hs : 0 < scale q := pow_pos (Nat.cast_pos.mpr hq) _
  have href : 0 < PhysicalCopyTrueMarker.referenceScale q := by rw [referenceScale_eq]; positivity
  have hbig : PhysicalCopyTrueMarker.referenceScale q ≤ 32*m := by
    rw [referenceScale_eq, hq']
    have hnear' := (div_lt_iff₀ hm).mp hnear
    linarith
  have hlt : 1 < L * m^(τ/2:ℝ) := (inv_mul_cancel₀ hL.ne').symm.trans_lt <|
    by simpa only [mul_comm L] using mul_lt_mul_of_pos_left hpow hL
  have hw : windowWidth m τ < L * m^(-1+τ:ℝ) := calc
    _ < (L * m^(τ/2:ℝ)) * windowWidth m τ := by
      simpa only [windowWidth, one_mul] using mul_lt_mul_of_pos_right hlt (Real.rpow_pos_of_pos hm _)
    _ = _ := by
      rw [windowWidth, mul_assoc, ← Real.rpow_add hm]
      congr 2
      ring
  have hrad : L * m^(-1+τ:ℝ) ≤ referenceRadius q τ := by
    rw [← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 32) hm.le]
    exact Real.rpow_le_rpow_of_nonpos href hbig (by linarith)
  have hbud : referenceRadius q τ ≤ momentumBudget q τ := by
    have hfactor := mul_le_mul_of_nonneg_right (dilation_bounds hq).1
      (Real.rpow_nonneg href.le (-1+τ))
    unfold momentumBudget referenceRadius
    linarith
  exact hw.trans_le (hrad.trans hbud)

theorem eventually_width_le_allowance {τ C : ℝ} (hτ : 0 < τ) (hC : 0 < C) :
    ∀ᶠ m : ℝ in atTop, 2 * windowWidth m τ ≤ C * m ^ (-1 + 2 * τ : ℝ) := by
  have he : 0 < 3 * τ / 2 := by positivity
  filter_upwards [(tendsto_rpow_atTop he).eventually_ge_atTop (2/C),
    eventually_gt_atTop (0 : ℝ)] with m hr hm
  have h := (div_le_iff₀ hC).mp hr
  calc
    _ ≤ (m ^ (3 * τ / 2 : ℝ) * C) * windowWidth m τ :=
      mul_le_mul_of_nonneg_right h (Real.rpow_nonneg hm.le _)
    _ = _ := by
      rw [windowWidth, mul_comm _ C, mul_assoc, ← Real.rpow_add hm]
      congr 2
      ring

/-- The common rotation-singlet isometry has one rounded Bose occupation,
the original hard price and an exterior estimate on its whole coefficient space. -/
structure FillingShell (x : Realized c) (p : Body.Calibration radius)
    (m τ rate count exteriorRadius : ℝ) (bound : ℕ → ℝ) where
  coefficients : Submodule ℂ x.H.E
  finite : FiniteDimensional ℂ coefficients
  install : coefficients →ₗᵢ[ℂ] x.H.E
  degree : ℕ
  bins : ℕ
  binBand : Fin bins → Set ℝ
  population : Fin bins → ℕ
  momentumScale : ℝ
  momentumScale_pos : 0 < momentumScale
  chartLength : ℝ
  chartLength_pos : 0 < chartLength
  chartLength_le : chartLength ≤ nearestScale m * c.length
  charge : Body.charge p true (nearestScale m * target p m) = m
  rank : rate * m ^ 2 ≤ Real.log (Module.finrank ℂ install.toLinearMap.range : ℝ)
  count_with_marker : (degree : ℝ) + 3 ≤ count * m ^ 2
  rotations : ∀ u, RotationSinglet x (install u)
  rounded_support : ∀ u, Supported x (install u) (fun n k _ =>
    RadialProfile c binBand population n (momentumScale⁻¹ • k))
  support : ∀ u, Supported x (install u) (fun n k _ =>
    n = degree ∧ (∀ j, frequency c (k j) ∈ Body.filling (nearestScale m)) ∧
    |Body.energy c k - target p m| < windowWidth m τ ∧
    ‖Body.momentum c k‖ < windowWidth m τ)
  exterior : ∀ (j : ℕ) u,
    ‖test x chartLength_pos exteriorRadius degree (install u)‖ ≤ bound j / m ^ (2*j) * ‖u‖

theorem FillingShell.wave_off {p : Body.Calibration radius} {m τ rate count ext : ℝ}
    {bound : ℕ → ℝ} (W : FillingShell x p m τ rate count ext bound)
    (u : W.coefficients) (n : ℕ) (hn : n ≠ W.degree) :
    x.F.wave n (W.install u) =ᵐ[volume] 0 :=
  PhysicalFillingWindowTransfer.wave_off_of_supported x (W.support u) (fun _ _ _ h => h.1) n hn

/-- The pure shell can also be read through the literal canonical filling-band
energy and momentum sums. -/
theorem FillingShell.band_support {p : Body.Calibration radius} {m τ rate count ext : ℝ}
    {bound : ℕ → ℝ} (W : FillingShell x p m τ rate count ext bound)
    (u : W.coefficients) :
    Supported x (W.install u) (fun n k _ =>
      n = W.degree ∧ (∀ j, frequency c (k j) ∈ Body.filling (nearestScale m)) ∧
      |Body.bandSum c k (Body.filling (nearestScale m)) - target p m| < windowWidth m τ ∧
      ‖QG.Canonical.BodyPlacement.bandMomentum c k (Body.filling (nearestScale m))‖ <
        windowWidth m τ) := by
  intro n
  refine (W.support u n).mono fun k h σ hnz => ?_
  obtain ⟨hn, hLegs, hE, hP⟩ := h σ hnz
  refine ⟨hn, hLegs, ?_, ?_⟩
  · simpa only [Body.energy, Body.bandSum, ite_eq_left (hLegs _)] using hE
  · simpa only [Body.momentum, QG.Canonical.BodyPlacement.bandMomentum,
      QG.Canonical.BodyPlacement.bandLegs, Finset.filter_true_of_mem (fun j _ => hLegs j)] using hP

set_option maxHeartbeats 1200000 in
/-- Use one physical Bose shell per mass and one envelope for every order.
The log rank is measured at the hard price in the actual physical mass. -/
theorem eventually_hard_price (x : Realized c) (p : Body.Calibration radius)
    {b exteriorRadius slack τ : ℝ} (hb : 0 < b) (hExterior : b < exteriorRadius)
    (hSlack : 0 < slack) (hτ : 0 < τ) :
    ∃ count > 0, ∃ bound : ℕ → ℝ, (∀ j, 0 ≤ bound j) ∧
      ∀ᶠ m : ℝ in atTop, Nonempty (FillingShell x p m τ
        (4 * Body.boseScale b / (3 * (Body.kappa p true) ^ 2) - slack)
        count exteriorRadius bound) := by
  let κ := Body.kappa p true
  have hκ : 0 < κ := price_kappa_pos p true
  obtain ⟨_, _, β, hβ, _, D, ξ, hξ, time, displacement, mass, tail, r, η, penalty, q, pull,
    B, hB, hShell⟩ := oneDate_localized_physical_prices x p hb
      (lower := 1/2) (by norm_num) (by norm_num) hSlack (ε := 1) one_pos
      (δ := τ/2) (τ := τ/4) (by positivity) (by linarith) hExterior (widthFactor := 1) one_pos
  have hβ₀ : 0 < Body.boseScale b := by unfold Body.boseScale; positivity
  have hz (i : Fin D.size) : 0 ≤ oneDateBosePopulation β (D.tag i) := by
    have he := Real.one_lt_exp_iff.mpr
      (mul_pos (hβ₀.trans hβ) ((D.lo_pos i).trans (D.tag_inside i).1))
    exact div_nonneg zero_le_one (sub_nonneg.mpr he.le)
  let Q := ∑ i, 2 * (oneDatePrefilterDensity D ξ i * oneDateBosePopulation β (D.tag i))
  have hQ : 0 ≤ Q := by
    have h := rounded_degree_le D (K := 1) hξ.2.le (by positivity) zero_le_one hz
    exact (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (Nat.cast_nonneg _)).trans
      (by simpa only [Q, one_pow, mul_one] using h)
  let count := Q / κ^2 + 3
  let bound (j : ℕ) := B (3*j) * κ ^ (2*j)
  refine ⟨count, by dsimp [count]; positivity, bound,
    fun j => mul_nonneg (hB _) (pow_nonneg hκ.le _), ?_⟩
  filter_upwards [hShell, eventually_ge_atTop (1 : ℝ)] with m hShellm hm
  have hm₀ : 0 < m := zero_lt_one.trans_le hm
  let A := priceChart p true m
  let K := oneDatePrefilterScale p A
  have hK3 : K ^ 3 = (m / κ) ^ 2 := by
    rw [(oneDate_prefilterScale_normalization p (priceChart_pos p true hm₀)).1,
      priceChart_div_kappa]
  obtain ⟨O, W, hWidth, hCharge, hScale, hRank⟩ := hShellm true
  let degree : ℕ := 2 * ∑ i, oneDatePrefilterPopulation D ξ K i
  have hDegree : (degree : ℝ) ≤ Q * K ^ 3 :=
    by simpa only [degree, Nat.cast_mul, Nat.cast_ofNat, Q] using
      rounded_degree_le D hξ.2.le (by positivity) O.scale_pos.le hz
  let chartLength := (A * c.length) / W.attained.scale
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  have hChart : 0 < chartLength := div_pos (mul_pos O.chart_pos hc) W.attained.scale_positive
  have hChartLe : chartLength ≤ nearestScale m * c.length := by
    rw [show chartLength = (A / W.attained.scale) * c.length by dsimp [chartLength]; ring]
    exact mul_le_mul_of_nonneg_right hScale hc.le
  refine ⟨{
    coefficients := O.selection.range
    finite := O.selection.finite
    install := W.attained.install
    degree := degree
    bins := D.size
    binBand := radialBands D K A
    population := oneDatePrefilterPopulation D ξ K
    momentumScale := W.attained.scale
    momentumScale_pos := W.attained.scale_positive
    chartLength := chartLength
    chartLength_pos := hChart
    chartLength_le := hChartLe
    charge := hCharge
    rank := hRank
    count_with_marker := ?_
    rotations := fun u => (W.attained.supported u).1
    rounded_support := ?_
    support := ?_
    exterior := ?_ }⟩
  · rw [hK3, div_pow] at hDegree
    calc
      _ ≤ Q * (m^2 / κ^2) + 3 := add_le_add hDegree le_rfl
      _ ≤ Q * (m^2 / κ^2) + 3 * m^2 := by
        exact add_le_add le_rfl (by
          simpa only [mul_one] using mul_le_mul_of_nonneg_left
            (one_le_pow₀ hm (n := 2)) (by norm_num : (0 : ℝ) ≤ 3))
      _ = count * m^2 := by unfold count; ring
  · intro u n
    exact ((W.attained.supported u).2 n).mono fun _ h σ hne => (h σ hne).1
  · intro u n
    filter_upwards [W.filling u n, (W.attained.supported u).2 n] with k hk hs σ hne
    obtain ⟨hprof, he, hp⟩ := hs σ hne
    exact ⟨hprof.1, hk σ hne, by simpa only [one_mul, windowWidth, target, priceTarget] using he,
      by simpa only [one_mul, windowWidth] using hp⟩
  · intro j u
    refine (W.exterior (3*j) u).trans_eq ?_
    have hpow : K ^ (3*j) = m ^ (2*j) / κ ^ (2*j) := by
      rw [pow_mul, hK3, ← pow_mul, div_pow]
    rw [hpow, div_div_eq_mul_div]

end QG.Scalar.Microscopic.PhysicalLocalizedFillingPrice
