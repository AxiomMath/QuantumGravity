import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackHarmonicRead
import QG.Scalar.Measurements.NullFaces.Curvature.SeedMasterBackSphere
import QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

/-! The reconstructed harmonic in the rotated areal chart. -/

noncomputable section

open Matrix QG.ScalarModel QG.Scalar.Laboratory
open QG.ScalarModel.Null (Completion Seed Param Harmonics ModeIndex QuotientPoint radialMap
  polarFrame oddCurl sphereGradient)
open QG.Scalar.Geometry.Gauge (pullMetric pullMetric_eq)
open scoped ContDiff InnerProductSpace Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations.SeedMasterAmplitude

open private base stereo stereoTangent stereo_norm from QG.Scalar.Measurements.NullFaces.Charts.FacePastAngularEinstein
open private flatRicci_chart flatRicci_chart_point flatRicci_directions flatRicci_tangent_zero
  flatBondiVariation from QG.Scalar.Measurements.NullFaces.Curvature.FlatRicciRadial
open private SeedDiamondRawInputs.seedRicci_chart_bondi
  from QG.Scalar.Measurements.NullFaces.Curvature.SeedRicciChart

set_option autoImplicit false
set_option maxHeartbeats 1700000

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {z : Label} {τ b : ℝ} {χ : Test} {θ : Param}

/-- All six Bondi coefficients and the scalar in one rotated chart, at every
point over the positive quotient patch. -/
theorem metric_chart (v : SeedMasterAmplitude) (P : SeedDiamondRawInputs e z τ b)
    (hχ : Completion χ) (hz : Seed c χ θ z) (H : Harmonics) (j : ModeIndex)
    (O : Space3 ≃ₗᵢ[ℝ] Space3) :
    let D := P.realize hχ hz
    let Y := flatRicci_chart D.q O
    let y := seedMasterSphereScalar H j O
    let F := seedMasterSphereVector H j O
    let B := seedMasterSphereTensor H j O
    let T (q : Four) :=
      (-D.k (base q) * (D.V (base q) * v.lapse (base q) + v.clock (base q)) / (base q).2) * y q
    let L (q : Four) := (-D.k (base q) * v.lapse (base q)) * y q
    let A₁ (q : Four) := (-(base q).2^2 * v.shift (base q)) * F 2 q
    let A₂ (q : Four) := (-(base q).2^2 * v.shift (base q)) * F 3 q
    let C (q : Four) := ((base q).2^2 * v.shear (base q)) * B 2 2 q
    let S (q : Four) := ((base q).2^2 * v.shear (base q)) * B 2 3 q
    ∀ {p : Four}, base p ∈ D.patch →
      pullMetric Y (v.metric P H j).1 p = flatBondiVariation T L A₁ A₂ C S p ∧
        (v.metric P H j).2 (Y p) = v.scalar (base p) * y p := by
  intro D Y y F B T L A₁ A₂ C S p hp
  let a := base p
  let n := O (stereo p)
  let t (i : Index) := O (stereoTangent i p)
  let d := flatRicci_directions
  let K := pullMetric Y (v.metric P H j).1
  let M := v.metricShift H j (a,n)
  let N := v.metricScreen H j (a,n)
  have hn : ‖n‖ = 1 := by simpa [n] using stereo_norm p
  have hY : Y p = radialMap D.q a n := flatRicci_chart_point D.q O p
  have ht₀ : t 0 = 0 := by
    rw [show t 0 = O (stereoTangent 0 p) from rfl,flatRicci_tangent_zero p 0 (.inl rfl),map_zero]
  have ht₁ : t 1 = 0 := by
    rw [show t 1 = O (stereoTangent 1 p) from rfl,flatRicci_tangent_zero p 1 (.inr rfl),map_zero]
  have hF (i : Index) : ⟪M,t i⟫_ℝ = (a.2^2 * v.shift a) * F i p := by
    let W := if j.type = .odd then oddCurl (H.atMode j) n else sphereGradient (H.atMode j) n
    have hW : F i p = ⟪t i,W⟫_ℝ := by
      by_cases hj : j.type = .odd <;> simp [F,seedMasterSphereVector,n,t,W,hj]
    change ⟪(a.2^2 * v.shift a) • W,t i⟫_ℝ = _
    rw [real_inner_smul_left,hW]
    exact congrArg ((a.2^2 * v.shift a) * ·) (real_inner_comm (t i) W)
  have hN : N = v.shear a • seedMasterSphereBlock H j n := by
    dsimp only [N,metricScreen,seedMasterSphereBlock]
    split_ifs with hj
    · rfl
    · rw [mul_comm (2 : ℝ) (v.shear a),mul_smul]
  have hB (i l : Index) :
      (∑ k : Axis, ∑ m : Axis, t i k * N k m * t l m) = v.shear a * B i l p := by
    rw [hN]
    simp only [B,seedMasterSphereTensor,flatRicciTensorChart,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro m _
    simp only [Matrix.smul_apply,smul_eq_mul]
    ring
  have hJ := seedRicci_chart_derivative O
    ((D.chart.2.2.1 3).1.contDiffAt (D.chart.1.mem_nhds hp))
  have hEntry (i l : Index) : K p i l =
      -D.k a * ((D.V a/a.2*(v.lapse a*y p)+(v.clock a*y p)/a.2)*(d i).1*(d l).1 +
        (v.lapse a*y p)*((d i).1*(d l).2+(d i).2*(d l).1)) -
        (d i).1*⟪M,t l⟫_ℝ-(d l).1*⟪M,t i⟫_ℝ +
        a.2^2*(∑ k : Axis, ∑ m : Axis, t i k*N k m*t l m) := by
    change pullMetric Y (v.metric P H j).1 p i l = _
    rw [pullMetric_eq,Matrix.of_apply,show Y = flatRicci_chart D.q O from rfl,hJ,hJ,
      flatRicci_chart_point]
    exact v.metric_frame P hχ hz H j hp hn (d i) (d l) (t i) (t l)
  have h00 : K p 0 0 = T p := by
    rw [hEntry]
    norm_num [d,flatRicci_directions,ht₀,T,a]
    ring
  have h01 : K p 0 1 = L p := by
    rw [hEntry]
    norm_num [d,flatRicci_directions,ht₀,ht₁,L,a]
    ring
  have hDir (i : Index) (hi : i = 2 ∨ i = 3) : d i = 0 := by
    rcases hi with rfl | rfl <;> rfl
  have h0A (i : Index) (hi : i = 2 ∨ i = 3) :
      K p 0 i = (-(base p).2^2 * v.shift (base p)) * F i p := by
    rw [hEntry,hDir i hi,hF]
    norm_num [d,flatRicci_directions,ht₀,a]
  have hAB (i l : Index) (hi : i = 2 ∨ i = 3) (hl : l = 2 ∨ l = 3) :
      K p i l = (a.2^2 * v.shear a) * B i l p := by
    rw [hEntry,hDir i hi,hDir l hl,hB]
    simp [mul_assoc]
  have hSym := v.metric_symmetric P hχ hz H j hp hn
  rw [← hY] at hSym
  obtain ⟨hK,h11,h12,h13,hTr⟩ :=
    SeedDiamondRawInputs.seedRicci_chart_bondi P hχ hz O (v.metric P H j).1 hp
      (v.metric_bondi P hχ hz H j) hSym
  have hK' : (K p).IsSymm := hK
  have h22 : K p 2 2 = C p := hAB 2 2 (.inl rfl) (.inl rfl)
  have h23 : K p 2 3 = S p := hAB 2 3 (.inl rfl) (.inr rfl)
  have h33 : K p 3 3 = -C p := by
    change K p 2 2 + K p 3 3 = 0 at hTr
    linarith
  refine ⟨?_,?_⟩
  · change K p = _
    ext i l
    fin_cases i <;> fin_cases l
    · exact h00
    · exact h01
    · exact h0A 2 (.inl rfl)
    · exact h0A 3 (.inr rfl)
    · exact (hK'.apply 0 1).trans h01
    · exact h11
    · exact h12
    · exact h13
    · exact (hK'.apply 0 2).trans (h0A 2 (.inl rfl))
    · exact (hK'.apply 1 2).trans h12
    · exact h22
    · exact h23
    · exact (hK'.apply 0 3).trans (h0A 3 (.inr rfl))
    · exact (hK'.apply 1 3).trans h13
    · exact (hK'.apply 2 3).trans h23
    · exact h33
  · rw [hY]
    exact (v.metric_reads P hχ hz H j hp hn).1

end QG.Scalar.Measurements.Stations.SeedMasterAmplitude
