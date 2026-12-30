import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularPolar
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularSignedVolume

/-! The literal raw TT columns on a single finite odd band. -/

noncomputable section
open MeasureTheory
open scoped Classical SchwartzMap

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Boson.Labels Canonical.StationSources
open QG.Scalar.Barriers (modes)
open private complexify from QG.Boson.Labels.Fourier
open private positionSlice_valid momentumSlice_valid from QG.Boson.Labels
open private tensorCoeff tensorBandProjection grazingBandModes from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularProjection
open private grazingOddIndexMode from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingTensorAngularTail
open private grazingTensorAngularCoefficient_mul from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingScreenAdjoint
open private grazingDirection_polar from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAngularPolar

set_option autoImplicit false
set_option maxHeartbeats 3500000

local instance : IsFiniteMeasure solid := by unfold solid; infer_instance
local instance : CompactSpace Angle :=
  isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Space3) 1)

def grazingOddAnnulus (Q μ M : ℝ) : Annulus where
  low := max 2 ⌊Q*μ/2⌋₊
  high := max (max 2 ⌊Q*μ/2⌋₊) ⌈2*Q*M⌉₊
  degrees := ⟨le_max_left _ _, le_max_left _ _⟩

private theorem grazingOddAnnulus_outside {Q μ M : ℝ} (hQ : 0 < Q) (hμ : 0 < μ)
    (i : GrazingOddIndex) (hi : i.val.1 ∉ (grazingOddAnnulus Q μ M).band) :
    (i.val.1 : ℝ) + 1 ≤ Q*μ/2 ∨ 2*Q*M ≤ i.val.1 := by
  let l := i.val.1
  have hl : 2 ≤ l := i.property
  have hm : ¬ (max 2 ⌊Q*μ/2⌋₊ ≤ l ∧ l ≤ max (max 2 ⌊Q*μ/2⌋₊) ⌈2*Q*M⌉₊) :=
    fun h => hi (Finset.mem_Icc.mpr h)
  by_cases hlo : max 2 ⌊Q*μ/2⌋₊ ≤ l
  · right
    have hh : ⌈2*Q*M⌉₊ ≤ l := by omega
    exact (Nat.le_ceil _).trans (by exact_mod_cast hh)
  · left
    have hh : l + 1 ≤ ⌊Q*μ/2⌋₊ := by omega
    have hcast : ((l + 1 : ℕ) : ℝ) ≤ (⌊Q*μ/2⌋₊ : ℝ) := by exact_mod_cast hh
    simpa only [Nat.cast_add, Nat.cast_one] using hcast.trans (Nat.floor_le (by positivity))

private def grazingRawWeight (position : Bool) (k : Space3) : ℝ :=
  if position then positionWeight k else momentumWeight k

private def grazingRawRadialPower (position : Bool) : ℕ := if position then 3 else 1

private def grazingRawRadiusWeight (position : Bool) (r : ℝ) : ℝ :=
  if position then Real.sqrt r else (Real.sqrt r)⁻¹

private theorem grazingRawWeight_measurable (position : Bool) :
    Measurable (grazingRawWeight position) := by
  have h : Measurable positionWeight := Real.continuous_sqrt.measurable.comp measurable_id.norm
  cases position
  · exact h.inv
  · exact h

private theorem grazingRadiusWeight_square (position : Bool) {r : ℝ} (hr : 0 < r) :
    (grazingRawRadiusWeight position r)^2 * r^2 = r ^ grazingRawRadialPower position := by
  cases position
  · change ((Real.sqrt r)⁻¹)^2 * r^2 = r^1
    rw [inv_pow, Real.sq_sqrt hr.le, pow_one]
    field_simp
  · change (Real.sqrt r)^2 * r^2 = r^3
    rw [Real.sq_sqrt hr.le]
    ring

private theorem grazingRawAngularTail_of_moment
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3}
    (hH : IsCompact H) (hb : ∀ y ∉ H, b y = 0)
    (z ξ : Space3) {d : ℝ} (hd : 0 < d) (K w : ℝ) (sine position : Bool)
    (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖)
    {Q μ M u : ℝ} (hQ : 0 < Q) (hμ : 0 < μ) (hMin : μ ≤ u) (hMax : u ≤ M) (m : ℕ)
    {J : ℝ} (hJ : 0 ≤ J) :
    let η := min (μ^2) 1 / 4
    let f := complexify (grazingLiteralScalarTest b hH hb z ξ hd sine)
    let F := grazingComplexFourier ((grazingSchwartzCentered (Q^2*u^2))^[m+1] f)
    let G := fun k : Space3 => ‖k‖^grazingRawRadialPower position * ‖F k‖^2
    let C := |(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * (3/η) / (η * Q^2)^m
    Integrable G → (∫ k, G k) ≤ J →
    angularTail modes (Real.sqrt (C^2 * J)) (grazingOddAnnulus Q μ M)
      (weightedAmp (fourierSlice ((grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0) : Slice))
        (grazingRawWeight position)) := by
  intro η f F G C hGI hBound
  let A := grazingOddAnnulus Q μ M
  let s : Slice := (grazingLiteralTT χ b hH hb z ξ hd K w sine hann, 0)
  let a : Amp := weightedAmp (fourierSlice s) (grazingRawWeight position)
  have hValid : Amplitude a := by
    cases position
    · exact momentumSlice_valid s
    · exact positionSlice_valid s
  have hc (i : Component) : Continuous (fun k => fourierSlice s k i) := by
    simp_rw [fourierSlice_component]
    exact (transformSchwartz (sliceComponent i s)).continuous
  have hm (i : Component) : Measurable (fun k => a k i) :=
    (Complex.ofRealCLM.continuous.measurable.comp (grazingRawWeight_measurable position)).mul
      (hc i).measurable
  have hW {r : ℝ} (hr : 0 < r) (n : Angle) :
      grazingRawWeight position (r • n.val) = grazingRawRadiusWeight position r := by
    cases position <;> simp [grazingRawWeight, grazingRawRadiusWeight, momentumWeight, positionWeight,
      (grazingDirection_polar hr n).1]
  have hCont (r : ℝ) (hr : 0 < r) (i j : Axis) :
      Continuous (fun n : Angle => a (r • n.val) (tt i j)) := by
    change Continuous (fun n : Angle => (grazingRawWeight position (r • n.val) : ℂ) *
      fourierSlice s (r • n.val) (tt i j))
    simp_rw [hW hr]
    exact continuous_const.mul ((hc _).comp (continuous_subtype_val.const_smul r))
  have hScalar (k : Space3) : a k sc = 0 := by
    change (grazingRawWeight position k : ℂ) * fourierSlice s k sc = 0
    rw [fourierSlice_component, show sliceComponent sc s = 0 from rfl, map_zero]
    simp
  let g : Space3 → ℝ := fun k => C^2 * G k
  have hG : Continuous G := ((continuous_norm : Continuous (fun k : Space3 => ‖k‖)).pow _).mul
    (F.continuous.norm.pow 2)
  have hg : Continuous g := continuous_const.mul hG
  have hg0 (k : Space3) : 0 ≤ g k := by dsimp only [g, G]; positivity
  have hgI : Integrable g := hGI.const_mul _
  have hgS (r : ℝ) (_hr : 0 < r) : Integrable (fun n : Angle => g (r • n.val)) solid :=
    (hg.comp (continuous_subtype_val.const_smul r)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hPrice : (∫ k, g k) ≤ (Real.sqrt (C^2*J))^2 := by
    rw [Real.sq_sqrt (mul_nonneg (sq_nonneg _) hJ)]
    change (∫ k, C^2 * G k) ≤ _
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hBound (sq_nonneg _)
  apply grazingAngularTail_of_sphere_bound A hValid hm hCont hScalar hg.measurable hg0 hgI hgS
    _ (Real.sqrt_nonneg _) hPrice
  intro r hr
  let T : Angle → Fibre := fun n => fourierSlice s (r • n.val)
  let U : Angle → Fibre := fun n => a (r • n.val)
  let W := grazingRawRadiusWeight position r
  let outside (i : GrazingOddIndex) : Prop :=
    (i.val.1 : ℝ) + 1 ≤ Q*μ/2 ∨ 2*Q*M ≤ i.val.1
  let tail := fun i : GrazingOddIndex => if outside i then ‖tensorCoeff (grazingOddIndexMode i) T‖^2 else 0
  have hTail := grazingLiteralTT_oddTail_sphere_outsideDegreeBand χ b hH hb z ξ hd K w sine hann
    hr hQ hμ hMin hMax m
  have hTailS : Summable tail := hTail.1
  have hTailBound : (∑' i, tail i) ≤ (C*r)^2 * ∫ n : Angle, ‖F (r • n.val)‖^2 ∂solid := by
    have he : (|(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * r * (3/η) / (η*Q^2)^m) = C*r := by
      dsimp only [C]
      ring
    rw [← he]
    exact hTail.2
  have hCoeff (j : ModeIndex) : tensorCoeff j U = (W : ℂ) * tensorCoeff j T := by
    change grazingTensorAngularCoefficient j
      (fun n x y => (grazingRawWeight position (r • n.val) : ℂ) * T n (tt x y)) = _
    simp_rw [hW hr]
    exact grazingTensorAngularCoefficient_mul _ _ _
  have hPolar (j : ModeIndex) (hj : j.type = .polar) : tensorCoeff j U = 0 := by
    have ht := grazingLiteralTT_fourierSphere_coefficient χ b hH hb z ξ hd K w sine hann j
      (by simp [hj]) hr
    have he : tensorCoeff j T = 0 := by
      dsimp only at ht
      simpa [grazingTensorAngularGain, hj, tensorCoeff, T, s] using ht
    rw [hCoeff, he, mul_zero]
  have hS (n : Angle) : Screen n.val (U n) := by
    change Screen n.val ((grazingRawWeight position (r • n.val) : ℂ) • fourierSlice s (r • n.val))
    exact screen_smul _ (QG.Scalar.Scattering.screen_of_smul hr.ne' (fourierSlice_screen s _))
  have hD (i : GrazingOddIndex) :
      (if i.val.1 ∈ A.band then 0 else ‖tensorCoeff (grazingOddIndexMode i) U‖^2) ≤ W^2 * tail i := by
    by_cases hi : i.val.1 ∈ A.band
    · rw [ite_eq_left hi]
      unfold tail
      split <;> positivity
    · have ho : outside i := grazingOddAnnulus_outside hQ hμ i hi
      simp [hi, tail, ho, hCoeff, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  have hEnergy := grazingOddProjection_energy A (hCont r hr) hS hPolar (hTailS.mul_left (W^2)) hD
  refine hEnergy.trans ?_
  rw [tsum_mul_left]
  refine (mul_le_mul_of_nonneg_left hTailBound (sq_nonneg W)).trans ?_
  have he : W^2 * (C*r)^2 = C^2 * r^grazingRawRadialPower position := by
    rw [mul_pow, mul_left_comm, grazingRadiusWeight_square position hr]
  rw [← mul_assoc, he, ← integral_const_mul]
  apply integral_mono_of_nonneg
  · exact ae_of_all _ fun _ => by positivity
  · exact hgS r hr
  · exact ae_of_all _ fun n => by
      dsimp only [g,G]
      rw [(grazingDirection_polar hr n).1, mul_assoc]

/-- At the literal physical scales, the same finite odd band is used for
both real modulation phases and both raw field columns. -/
theorem grazingLiteralRawAngularTail
    (χ : ContDiffBump (0 : Space3)) (b : Test) {H : Set Space3} (hH : IsCompact H)
    (hb : ∀ y ∉ H, b y = 0) {A : Set GrazingAngularParameters} (hA : IsCompact A)
    {V μ M : ℝ} (hV : 0 ≤ V) (hμ : 0 < μ) (m : ℕ) :
    ∃ B ≥ 0, ∀ (z v q : Space3) {δ ε κ : ℝ},
      (hδ : 0 < δ) → (hε : 0 < ε) → 0 < κ →
      (z, v, q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (z, -v, -q, δ, ε, (κ*δ)⁻¹) ∈ A →
      (∀ a, grazingCross z q a = ε^2 * v a) → ‖q‖ ≤ V → μ ≤ ‖v‖ → ‖v‖ ≤ M →
      let d := δ * ε^4
      let K := κ * (ε^9)⁻¹
      let ξ := K • q
      let w := ε^4
      let Q := K*ε^2
      let η := min (μ^2) 1 / 4
      let C := |(d * Real.sqrt d)⁻¹ * w⁻¹ * (K^3)⁻¹| * (3/η) / (η * Q^2)^m
      let hd : 0 < d := by dsimp only [d]; positivity
      1 ≤ K*d →
      (hann : ∀ y ∈ grazingDilatedSupport H z d, χ.rOut < ‖y‖) →
      ∀ sine : Bool,
        let T := grazingLiteralTT χ b hH hb z ξ hd K w sine hann
        let J := B*d^3 * ((K^2*ε^6)^(m+1))^2
        angularTail modes (Real.sqrt (C^2 * (K^3 * J))) (grazingOddAnnulus Q μ M)
          (weightedAmp (fourierSlice ((T, 0) : Slice)) positionWeight) ∧
        angularTail modes (Real.sqrt (C^2 * (K * J))) (grazingOddAnnulus Q μ M)
          (weightedAmp (fourierSlice ((T, 0) : Slice)) momentumWeight) := by
  obtain ⟨B, hB, bound⟩ := grazingLiteralScalarCentered_fourier_radialMoments b hH hb hA hV (m+1)
  refine ⟨B, hB, ?_⟩
  intro z v q δ ε κ hδ hε hκ hp hm hc hq hMin hMax d K ξ w Q η C hd hKd hann sine T J
  have hK : 0 < K := by dsimp only [K]; positivity
  have hQ : 0 < Q := by dsimp only [Q]; positivity
  have hj : 0 ≤ J := by dsimp only [J]; positivity
  have hpw := bound z v q hδ hε hκ hp hm hc hq hKd sine 3 (by decide)
  have hmw := bound z v q hδ hε hκ hp hm hc hq hKd sine 1 (by decide)
  have hqTail := grazingRawAngularTail_of_moment χ b hH hb z ξ hd K w sine true hann
    hQ hμ hMin hMax m (J := K^3*J) (by positivity) hpw.1 hpw.2
  have hpTail := grazingRawAngularTail_of_moment χ b hH hb z ξ hd K w sine false hann
    hQ hμ hMin hMax m (J := K*J) (by positivity) hmw.1 (by simpa only [grazingRawRadialPower, Bool.false_eq_true, ite_false, pow_one] using hmw.2)
  exact ⟨hqTail, hpTail⟩

end QG.Scalar.Laboratory.NativePilotAdmission
