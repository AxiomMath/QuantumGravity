import QG.Scalar.Measurements.Stations.Ward.StationWardSample
import QG.Scalar.Measurements.Stations.Ward.StationWardRepresent

/-! Recovery of rapid decay for a single Ward reading from two signed samples. -/

noncomputable section

open Filter Metric MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Scalar.Laboratory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson QG.Canonical.Null QG.Scalar.Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {τ b a : ℝ} {p θ : Param}
  {D : StationLowDomain e χ τ a} {B : SeedBox e hχ b τ p}
  {H : Amp → FaceAffineL2 (B.D θ).B}
  {u v : QuotientPoint → ℝ}

open private wardSignal_conj from QG.Scalar.Measurements.Stations.Ward.StationWardRepresent

/-- At each fixed frequency both signs are eventually excluded. The two
conjugate bounds then control the first reading at that frequency. -/
theorem StationRankCone.wardSampleRapid {C : StationRankCone D B θ u v H}
    {T : ℝ} (ht : 0 < T) (hb : T < b)
    {ψ : QuotientPoint → ℝ} (cut : StationWaveWindow 0 T b ψ)
    (sample : ∀ N : ℕ, ∃ (F : Tangent) (R A : ℝ), 0 ≤ A ∧
      StationWardRegular F ∧ C.WardSample T ψ F R A N) :
    C.WardRapid T ψ := by
  intro i y hy j m
  obtain ⟨F, R, A, hA, hRegular, hSample⟩ := sample (m + 2)
  let n : ℝ := 1 + |(i.2 : ℝ)|
  let q : ℝ := 1 + 1 + (i.1.degree : ℝ) + |(i.2 : ℝ)|
  let weight := Real.sqrt b * ‖y‖
  have hWeight : 0 ≤ weight := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  refine ⟨F, hRegular, weight * A, mul_nonneg hWeight hA, ?_⟩
  filter_upwards [eventually_ge_atTop (max (2 : ℝ) (R * n))] with s hs
  have hs₂ : 2 ≤ s := (le_max_left _ _).trans hs
  have hs₁ : 1 ≤ s := (by norm_num : (1 : ℝ) ≤ 2).trans hs₂
  have hsSq : s ≤ s^2 := by
    simpa only [mul_one, pow_two] using
      mul_le_mul_of_nonneg_left hs₁ (zero_le_one.trans hs₁)
  have hOff : R * n < 1 + s^2 :=
    ((le_max_right _ _).trans hs).trans_lt (hsSq.trans_lt (by linarith))
  intro p₀ hp z hz hzNorm hzSupport ε hε
  let δ := ε / (1 + weight)
  have hDen : 0 < 1 + weight := by linarith
  have hδ : 0 < δ := div_pos hε hDen
  have hδLe : δ ≤ ε := (div_le_iff₀ hDen).2
    (le_mul_of_one_le_right hε.le (by linarith))
  have hTolerance : weight * δ ≤ ε := by
    calc
      weight * δ = δ * weight := mul_comm _ _
      _ ≤ δ * (1 + weight) := mul_le_mul_of_nonneg_left (by linarith) hδ.le
      _ = ε := div_mul_cancel₀ _ hDen.ne'
  obtain ⟨f, g, hf, hg, hfNear, hgNear, Z, W, hZ, hW, hSize⟩ :=
    hSample i s hs₂ p₀ hp z hz hzNorm hzSupport j δ hδ
  refine ⟨f, hf, hfNear.trans hδLe, Z, hZ, ?_⟩
  have hBase : 0 < 1 + s^2 := by positivity
  have hOrder : 1 + s^2 ≤ q + s^2 := by
    dsimp only [q]
    linarith only [Nat.cast_nonneg (α := ℝ) i.1.degree, abs_nonneg (i.2 : ℝ)]
  let bound := A / (q + s^2)^(m + 2) + δ
  have hBound : 0 ≤ bound :=
    add_nonneg (div_nonneg hA (pow_nonneg (hBase.le.trans hOrder) _)) hδ.le
  have hPositive := hZ.combined hW ht hb cut i hBound
    (hSize i.2 (by simp) (Or.inr (Or.inr hOff))) hy
  have hNegative := hZ.combined hW ht hb cut (i.1, -i.2) hBound
    (hSize (-i.2) (by simp) (Or.inr (Or.inr hOff))) hy.conj
  rw [LinearIsometry.norm_map, wardSignal_conj, wardSignal_conj] at hNegative
  let U := stationWaveSignal T ψ (Z i.1) i.2 y
  let V := stationWaveSignal T ψ (W i.1) i.2 y
  have hSubtract : ‖U - Complex.I * V‖ ≤ Real.sqrt b * bound * ‖y‖ := by
    rw [← Complex.norm_conj, map_sub, map_mul, Complex.conj_I, neg_mul, sub_neg_eq_add]
    exact hNegative
  have hSingle : ‖U‖ ≤ Real.sqrt b * bound * ‖y‖ := by
    have hSum := (norm_add_le (U + Complex.I * V) (U - Complex.I * V)).trans
      (add_le_add hPositive hSubtract)
    rw [show (U + Complex.I * V) + (U - Complex.I * V) = 2 * U by ring, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num] at hSum
    linarith only [hSum]
  have hRate : A / (q + s^2)^(m + 2) ≤ A / (1 + s^2)^(m + 2) :=
    div_le_div_of_nonneg_left hA (pow_pos hBase _) (pow_le_pow_left₀ hBase.le hOrder _)
  calc
    ‖U‖ ≤ Real.sqrt b * bound * ‖y‖ := hSingle
    _ = weight * (A / (q + s^2)^(m + 2) + δ) := by dsimp only [bound, weight]; ring
    _ ≤ weight * (A / (1 + s^2)^(m + 2) + δ) :=
      mul_le_mul_of_nonneg_left (add_le_add hRate le_rfl) hWeight
    _ = (weight * A) / (1 + s^2)^(m + 2) + weight * δ := by rw [mul_add, mul_div_assoc]
    _ ≤ _ := add_le_add le_rfl hTolerance

end QG.Scalar.Measurements.Stations
