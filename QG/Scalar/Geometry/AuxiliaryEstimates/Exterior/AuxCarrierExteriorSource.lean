import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation
import QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout

/-! Pointwise commuted wave prices for the exterior carrier energy. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge
open private exists_nearZero_differential_bound from
  QG.Scalar.Geometry.AuxiliaryEstimates.Evolution.AuxCarrierUndividedCoefficientReadout
open private reducedMetric_carrierField from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorEquation

private theorem analyticWaveCoefficients_bound {ι : Type*} [Fintype ι]
    (f : ι → (ReducedComponent → ℝ) → ℝ) (hf : ∀ i, AnalyticAt ℝ (f i) 0) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ z, ‖z‖ < ε → ∀ i,
      ‖f i z‖ ≤ C ∧ DifferentiableAt ℝ (f i) z ∧ ‖fderiv ℝ (f i) z‖ ≤ C := by
  choose r K hr hK hBound using fun i => exists_nearZero_differential_bound (f i) (hf i)
  let C := ∑ i, (K i + ‖f i 0‖)
  have hC (i : ι) : K i + ‖f i 0‖ ≤ C :=
    Finset.single_le_sum (f := fun j => K j + ‖f j 0‖)
      (fun j _ => add_nonneg (hK j) (norm_nonneg _)) (Finset.mem_univ i)
  have hNear : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0, ‖z‖ < 1 ∧ ∀ i, ‖z‖ < r i := by
    refine ((continuous_norm.tendsto (0 : ReducedComponent → ℝ)).eventually
      (gt_mem_nhds (by simp))).and (eventually_all.mpr fun i => ?_)
    exact ((continuous_norm.tendsto (0 : ReducedComponent → ℝ))).eventually
      (gt_mem_nhds (by simpa using hr i))
  obtain ⟨ε,hε,hεB⟩ := Metric.mem_nhds_iff.mp hNear
  refine ⟨ε,hε,C,Finset.sum_nonneg (fun i _ => add_nonneg (hK i) (norm_nonneg _)),?_⟩
  intro z hz i
  obtain ⟨hUnit,hRad⟩ := hεB (by simpa only [mem_ball,dist_zero_right] using hz)
  obtain ⟨hd,hD,hVal⟩ := hBound i z (hRad i)
  refine ⟨?_,hd.differentiableAt,hD.trans ((le_add_of_nonneg_right (norm_nonneg _)).trans (hC i))⟩
  calc
    ‖f i z‖ ≤ ‖f i z - f i 0‖ + ‖f i 0‖ := norm_le_norm_sub_add _ _
    _ ≤ K i + ‖f i 0‖ := add_le_add_left (hVal.trans (mul_le_of_le_one_right (hK i) hUnit.le)) _
    _ ≤ C := hC i

private theorem d4_coefficient_le {f : (ReducedComponent → ℝ) → ℝ}
    {z : Four → ReducedComponent → ℝ} {p : Four} (k : Index)
    (hz : ∀ j, DifferentiableAt ℝ (fun q => z q j) p)
    (hf : DifferentiableAt ℝ f (z p)) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B)
    (hD : ‖fderiv ℝ f (z p)‖ ≤ C) (hJet : ∀ j, ‖d4 (fun q => z q j) k p‖ ≤ B) :
    ‖d4 (f ∘ z) k p‖ ≤ C * B := by
  have hzDiff : DifferentiableAt ℝ z p := differentiableAt_pi.mpr hz
  have hD_z : ‖fderiv ℝ z p (unit4 k)‖ ≤ B := by
    rw [fderiv_pi hz]
    exact (pi_norm_le_iff_of_nonneg hB).mpr hJet
  rw [d4, fderiv_comp p hf hzDiff, ContinuousLinearMap.comp_apply]
  exact ((fderiv ℝ f (z p)).le_opNorm _).trans (mul_le_mul hD hD_z (norm_nonneg _) hC)

/-- The quadratic source and the once-commuted wave have a common bound
on a fixed near-flat chart. The mixed term in the commuted bound uses
only first and second coordinate jets. -/
theorem exists_carrierExterior_box_jet_bounds (c : Constants) :
    ∃ ε > 0, ∃ C ≥ 0, ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ i j, ContDiffOn ℝ 3 (fun p => Z.1 p i j) O) → ContDiffOn ℝ 3 Z.2 O →
      (∀ p ∈ O, (Z.1 p).det ≠ 0) → (∀ p ∈ O, (Z.1 p)⁻¹ 0 0 ≠ 0) →
      (∀ p ∈ O, waveGauge Z.1 p) → (∀ p ∈ O, ReducedEinsteinScalar c Z.1 Z.2 p) →
      ∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε →
      ∀ {B M : ℝ}, 0 ≤ B → 0 ≤ M →
        (∀ j k, ‖d4 (carrierField Z j) k p‖ ≤ B) →
        (∀ j k l, ‖d4 (d4 (carrierField Z j) k) l p‖ ≤ M) →
        (∀ j, ‖box Z.1 (carrierField Z j) p‖ ≤ C * B ^ 2) ∧
        ∀ j k, ‖box Z.1 (d4 (carrierField Z j) k) p‖ ≤ C * B * (B ^ 2 + M) := by
  let G : (Index × Index) → (ReducedComponent → ℝ) → ℝ :=
    fun i z => reducedInverse z i.1 i.2
  let F : (ReducedComponent × ReducedRate × ReducedRate) → (ReducedComponent → ℝ) → ℝ :=
    fun i z => exteriorWaveCoefficient c z i.1 i.2.1 i.2.2
  obtain ⟨εG,hεG,K,hK,hG⟩ := analyticWaveCoefficients_bound G (fun i => analyticAt_reducedInverse i.1 i.2)
  obtain ⟨εF,hεF,L,hL,hF⟩ := analyticWaveCoefficients_bound F
    (fun i => analyticAt_exteriorWaveCoefficient c i.1 i.2.1 i.2.2)
  let A : ℝ := (Fintype.card ReducedRate : ℝ) ^ 2 * L
  let D : ℝ := (Fintype.card Index : ℝ) ^ 2 * K
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hD : 0 ≤ D := by dsimp [D]; positivity
  refine ⟨min εG εF,lt_min hεG hεF,2 * A + D,by positivity,?_⟩
  intro Z O hO hMetric hScalar hInv hB₀ hGauge hEq p hp hChart B M hB hM hFirst hSecond
  let z (q : Four) (j : ReducedComponent) := carrierField Z j q
  let w (r : ReducedRate) := d4 (carrierField Z r.2) r.1
  have hu (j : ReducedComponent) : ContDiffOn ℝ 3 (carrierField Z j) O := by
    rcases j with ⟨i,j⟩ | ⟨⟩
    · exact (hMetric i j).sub contDiffOn_const
    · exact hScalar
  have hz (j : ReducedComponent) : DifferentiableAt ℝ (fun q => z q j) p :=
    ((hu j).contDiffAt (hO.mem_nhds hp)).differentiableAt (by decide)
  have hw (r : ReducedRate) : DifferentiableAt ℝ (w r) p :=
    ((QG.Scalar.Fields.contDiffOn_d4_of_succ (n := 2) hO (hu r.2) r.1).contDiffAt
      (hO.mem_nhds hp)).differentiableAt (by decide)
  have hSmallG := hChart.trans_le (min_le_left εG εF)
  have hSmallF := hChart.trans_le (min_le_right εG εF)
  have hCoeff (j : ReducedComponent) (a b : ReducedRate) :
      ‖F (j,a,b) (z p)‖ ≤ L ∧ DifferentiableAt ℝ (F (j,a,b) ∘ z) p ∧
      ∀ k, ‖d4 (F (j,a,b) ∘ z) k p‖ ≤ L * B := by
    obtain ⟨hV,hP,hP'⟩ := hF (z p) hSmallF (j,a,b)
    exact ⟨hV,hP.comp p (differentiableAt_pi.mpr hz),
      fun k => d4_coefficient_le k hz hP hL hB hP' (fun l => hFirst l k)⟩
  have hInverse (i l k : Index) : ‖d4 (fun q => (Z.1 q)⁻¹ i l) k p‖ ≤ K * B := by
    obtain ⟨_,hP,hP'⟩ := hG (z p) hSmallG (i,l)
    have he : (fun q => (Z.1 q)⁻¹ i l) = G (i,l) ∘ z := by
      funext q
      change (Z.1 q)⁻¹ i l = (reducedMetric (fun j => carrierField Z j q))⁻¹ i l
      rw [reducedMetric_carrierField]
    rw [he]
    exact d4_coefficient_le k hz hP hK hB hP' (fun j => hFirst j k)
  constructor
  · intro j
    rw [carrierExterior_box_eq (hB₀ p hp) (hGauge p hp) (hEq p hp)]
    calc
      _ ≤ ∑ a : ReducedRate, ∑ b : ReducedRate, L * (B * B) :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
            simp only [norm_mul]
            exact mul_le_mul (hCoeff j a b).1
              (mul_le_mul (hFirst a.2 a.1) (hFirst b.2 b.1) (norm_nonneg _) hB)
              (by positivity) hL))
      _ = A * B ^ 2 := by simp [A]; ring
      _ ≤ (2 * A + D) * B ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg B)
  · intro j k
    let P (a b : ReducedRate) (q : Four) := F (j,a,b) (z q) * (w a q * w b q)
    have hP (a b : ReducedRate) : DifferentiableAt ℝ (P a b) p :=
      (hCoeff j a b).2.1.mul ((hw a).mul (hw b))
    have hW (a b : ReducedRate) : ‖d4 (fun q => w a q * w b q) k p‖ ≤ 2 * B * M := by
      rw [d4_mul (hw a) (hw b) k]
      calc
        _ ≤ M * B + B * M := (norm_add_le _ _).trans (add_le_add
          (by rw [norm_mul]; exact mul_le_mul (hSecond a.2 a.1 k) (hFirst b.2 b.1) (norm_nonneg _) hM)
          (by rw [norm_mul]; exact mul_le_mul (hFirst a.2 a.1) (hSecond b.2 b.1 k) (norm_nonneg _) hB))
        _ = _ := by ring
    have hSource (a b : ReducedRate) : ‖d4 (P a b) k p‖ ≤ L * B * (B ^ 2 + 2 * M) := by
      change ‖d4 (fun q => (F (j,a,b) ∘ z) q * (w a q * w b q)) k p‖ ≤ _
      have hProd : DifferentiableAt ℝ (fun q => w a q * w b q) p := (hw a).mul (hw b)
      rw [d4_mul (hCoeff j a b).2.1 hProd k]
      calc
        _ ≤ L * B * (B * B) + L * (2 * B * M) := by
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_mul, norm_mul]
            exact mul_le_mul ((hCoeff j a b).2.2 k)
              (mul_le_mul (hFirst a.2 a.1) (hFirst b.2 b.1) (norm_nonneg _) hB) (by positivity) (by positivity)
          · rw [norm_mul]
            exact mul_le_mul (hCoeff j a b).1 (hW a b) (norm_nonneg _) hL
        _ = _ := by ring
    rw [carrierExterior_box_d4 hO hMetric hScalar hInv hB₀ hGauge hEq hp]
    change ‖d4 (fun q => ∑ a, ∑ b, P a b q) k p -
      ∑ i, ∑ l, d4 (fun q => (Z.1 q)⁻¹ i l) k p * d4 (d4 (carrierField Z j) l) i p‖ ≤ _
    rw [d4_sum Finset.univ (f := fun a q => ∑ b, P a b q)
      (fun a _ => DifferentiableAt.fun_sum fun b _ => hP a b) k]
    simp_rw [d4_sum Finset.univ (f := P _) (fun b _ => hP _ b) k]
    calc
      _ ≤ A * B * (B ^ 2 + 2 * M) + D * B * M :=
        (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      _ ≤ (2 * A + D) * B * (B ^ 2 + M) := by
        nlinarith [mul_nonneg (mul_nonneg (add_nonneg hA hD) hB) (sq_nonneg B)]
    · calc
        _ ≤ ∑ _a : ReducedRate, ∑ _b : ReducedRate, L * B * (B ^ 2 + 2 * M) :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hSource a b))
        _ = A * B * (B ^ 2 + 2 * M) := by simp [A]; ring
    · calc
        _ ≤ ∑ _i : Index, ∑ _l : Index, K * B * M :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => by
              rw [norm_mul]
              exact mul_le_mul (hInverse i l k) (hSecond j l i) (norm_nonneg _) (by positivity)))
        _ = D * B * M := by simp [D]; ring

end QG.Scalar.Geometry.AuxiliaryPrice
