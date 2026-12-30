import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingGeometry
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysicalChart
import QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerBall

/-! A smooth scalar marker with the original copy-true support. The use of
a tighter annulus lets a single dilation preserve the exact normalized
three-leg wave and its radial symmetries. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Scalar.Binding QG.Scalar.Laboratory
open scoped Classical Topology

namespace QG.Scalar.Microscopic.PhysicalCopyTrueMarker

open PhysicalFillingGeometry (scale markerWindow)
open scoped InnerProductSpace
open private exists_singleOccupation from QG.Scalar.Scattering.Radial.Injections
open private markerPhysicalValue markerLength_pos from QG.Scalar.Measurements.NullFaces.SingleDate.FaceOneDateMarkerPhysical
open QG.Scalar.Binding.PressureFillingMomentumBump (momentumBump_radial)

def dilation (q : ℕ) : ℝ := 4 + 2 / (q : ℝ)

def referenceScale (q : ℕ) : ℝ := ((2 : ℝ) * q)^4

def referenceRadius (q : ℕ) (τ : ℝ) : ℝ := referenceScale q ^ (-1 + τ)

theorem dilation_pos {q : ℕ} (hq : 0 < q) : 0 < dilation q := by
  unfold dilation
  have : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  positivity

theorem dilation_bounds {q : ℕ} (hq : 0 < q) : 4 ≤ dilation q ∧ dilation q ≤ 6 := by
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp : 0 < (q : ℝ) := zero_lt_one.trans_le hq'
  have hd : 2 / (q : ℝ) ≤ 2 := (div_le_iff₀ hp).mpr (by linarith)
  unfold dilation
  constructor <;> linarith [div_nonneg (show 0 ≤ (2 : ℝ) by norm_num) hp.le]

theorem referenceScale_eq (q : ℕ) : referenceScale q = 16 * scale q := by
  unfold referenceScale scale
  ring

/-- An auxiliary length for evaluating the profile. Physical frequencies
and position transforms continue to use the original constants. -/
def rescaleLength (c : Constants) {d : ℝ} (hd : 0 < d) : Constants :=
  { G := c.G
    hbar := c.hbar / d ^ 2
    gravity := c.gravity
    quantum := div_pos c.quantum (pow_pos hd 2) }

theorem rescaleLength_length (c : Constants) {d : ℝ} (hd : 0 < d) :
    (rescaleLength c hd).length = c.length / d := by
  unfold Constants.length rescaleLength
  rw [← mul_div_assoc, Real.sqrt_div (mul_nonneg c.gravity.le c.quantum.le),
    Real.sqrt_sq hd.le]

def profileConstants (c : Constants) {q : ℕ} (hq : 0 < q) : Constants :=
  rescaleLength c (dilation_pos hq)

theorem profileLength (c : Constants) {q : ℕ} (hq : 0 < q) :
    (profileConstants c hq).length = c.length / dilation q :=
  rescaleLength_length c (dilation_pos hq)

def coefficient (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ) : Sector 3 :=
  oneDateMarkerPhysical (profileConstants c hq) (referenceScale q) (referenceRadius q τ)

theorem coefficient_support (c : Constants) {q : ℕ} (hq : 0 < q) {τ C : ℝ}
    (hτ : τ ≤ 1 / 8) (hC : 1 ≤ C)
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹)
    {k : Shell 3} {σ : Spins 3} (h : coefficient c hq τ k σ ≠ 0) :
    σ = (fun _ => sc) ∧
      ‖c.length • ∑ i, k i‖ < C * (scale q)^(-1+τ:ℝ) ∧
      ∀ i, frequency c (k i) ∈ markerWindow q := by
  have hq₀ : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hs : 0 < scale q := by unfold scale; positivity
  have ha : 0 < referenceScale q := by unfold referenceScale; positivity
  have hρ : 0 < referenceRadius q τ := Real.rpow_pos_of_pos ha _
  have hD := dilation_pos hq
  have hD' := (dilation_bounds hq).2
  obtain ⟨hσ, hM, hL⟩ := oneDateMarkerPhysical_support (profileConstants c hq) ha hρ hw h
  refine ⟨hσ, ?_, fun i => ?_⟩
  · have hM' : ‖c.length • ∑ i, k i‖ < dilation q * referenceRadius q τ := by
      rw [profileLength, div_eq_inv_mul, ← smul_smul, norm_smul,
        Real.norm_of_nonneg (inv_nonneg.mpr hD.le)] at hM
      exact (inv_mul_lt_iff₀ hD).mp hM
    apply hM'.trans_le
    rw [referenceRadius, referenceScale_eq, Real.mul_rpow (by norm_num : 0 ≤ (16 : ℝ)) hs.le,
      ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hs.le _)
    have h16 : (16 : ℝ)^(-1+τ:ℝ) ≤ 1/8 := calc
      _ ≤ (16 : ℝ)^(-3/4:ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = _ := by
        rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num [Real.rpow_neg, Real.rpow_natCast]
    calc
      _ ≤ 6 * (1 / 8 : ℝ) := mul_le_mul hD' h16 (by positivity) (by norm_num)
      _ ≤ C := by linarith
  · have hi := (marker_ne_zero_iff (mul_pos (by norm_num : 0 < (2 : ℝ)) hq₀) false).mp (hL i)
    simp only [Bool.false_eq_true, ite_false, sub_zero] at hi
    have hfreq : frequency c (k i) = dilation q * frequency (profileConstants c hq) (k i) := by
      simp only [frequency, profileLength]
      field_simp [hD.ne']
    change Body.marker ((q : ℝ)^4) true (frequency c (k i)) ≠ 0
    apply (marker_ne_zero_iff hq₀ true).mpr
    simp only [ite_true]
    have hcentre : dilation q * (1 / (2 * (q : ℝ))^2) =
        1 / (q : ℝ)^2 + 1 / (2 * (q : ℝ)^3) := by
      unfold dilation
      field_simp [hq₀.ne']
      ring
    rw [hfreq, ← sub_add_eq_sub_sub, ← hcentre, ← mul_sub, abs_mul, abs_of_pos hD]
    apply (mul_lt_mul_of_pos_left hi hD).trans_le
    calc
      _ ≤ 6 * (1 / (20 * (2 * (q : ℝ)) ^ 3)) :=
        mul_le_mul_of_nonneg_right hD' (by positivity)
      _ ≤ _ := by
        have hden : 0 < (20 : ℝ) * (q : ℝ)^3 := by positivity
        rw [show (20 : ℝ) * (2 * q)^3 = 8 * (20 * q^3) by ring]
        field_simp [hden.ne']
        linarith

/-- Rotation invariance includes simultaneous momentum inversion. -/
theorem coefficient_rotation (c : Constants) {q : ℕ} (hq : 0 < q) (τ : ℝ)
    (k : Shell 3) (σ : Spins 3) (R : Space3 ≃ₗᵢ[ℝ] Space3) :
    coefficient c hq τ (R ∘ k) σ = coefficient c hq τ k σ := by
  unfold coefficient oneDateMarkerPhysical
  by_cases hσ : σ = fun _ => sc
  · rw [ite_eq_left hσ, ite_eq_left hσ]
    unfold markerPhysicalValue
    have hR : ((profileConstants c hq).length • (R ∘ k) : Shell 3) =
        R ∘ ((profileConstants c hq).length • k : Shell 3) := by
      ext i j
      change (((profileConstants c hq).length • R (k i) : Space3) j) =
        (R ((profileConstants c hq).length • k i)) j
      rw [map_smul]
    rw [hR, oneDateMarkerWave_rotation _ _ (fun _ _ he => by
      unfold oneDateMarkerEnvelope
      rw [momentumBump_radial _ he])]
  · rw [ite_eq_right hσ, ite_eq_right hσ]

theorem exists_marker {c : Constants} (x : Realized c) {q : ℕ} (hq : 0 < q) {τ : ℝ}
    (hw : referenceRadius q τ ≤ (20 * referenceScale q ^ (3 / 4 : ℝ))⁻¹) :
    ∃ v : x.H.E, ‖v‖ = 1 ∧
      (x.F.wave 3 v =ᵐ[volume] coefficient c hq τ) ∧
      ∀ n, 3 ≠ n → x.F.wave n v =ᵐ[volume] 0 := by
  have ha : 0 < referenceScale q := by
    have : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
    unfold referenceScale
    positivity
  obtain ⟨hSym, hNorm⟩ := oneDateMarkerPhysical_unit (profileConstants c hq) ha
    (Real.rpow_pos_of_pos ha _) hw
  obtain ⟨v, hv, hOther⟩ := exists_singleOccupation x hSym
  refine ⟨v, ?_, hv, hOther⟩
  have hSum := x.F.inner v v
  have hZero (n : ℕ) (hn : n ≠ 3) : sectorInner (x.F.wave n v) (x.F.wave n v) = 0 := by
    rw [QG.Boson.sectorInner_congr (hOther n hn.symm) (hOther n hn.symm)]
    simp [sectorInner]
  have hMain := (QG.Boson.sectorInner_congr hv hv).trans hNorm
  have hOne : HasSum (fun n => sectorInner (x.F.wave n v) (x.F.wave n v)) 1 := by
    simpa only [hMain] using hasSum_single (b := 3) hZero
  have he := congrArg Complex.re (hSum.unique hOne)
  rw [inner_self_eq_norm_sq_to_K] at he
  change ((‖v‖ : ℂ) ^ 2).re = 1 at he
  rw [← Complex.ofReal_pow, Complex.ofReal_re] at he
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (he.trans (one_pow 2).symm)

end QG.Scalar.Microscopic.PhysicalCopyTrueMarker
