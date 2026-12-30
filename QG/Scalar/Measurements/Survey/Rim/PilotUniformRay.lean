import QG.Scalar.Measurements.Survey.Rim.PilotUniformRayMargin
import QG.Scalar.Measurements.Survey.Rim.PilotUniformRaySpray

/-! Canonical grazing rays with one time and annulus for the entire closed prior. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Measurements.Stations

open Canonical QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open private short_interval from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingMargin

set_option autoImplicit false
set_option maxHeartbeats 1800000

/-- A common annulus and radial comparison constants suffice for literal
canonical launches at all points of the compact family and all five disks. -/
theorem pilotUniform_predictedRay {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {b : ℝ} {z : Param → Label} (G : ∀ θ, Canonical.Null.Diamond e b (z θ))
    {X : Set Param} (hX : IsCompact X) (D : PilotSettings.Design) (O : Fin 5 → Disk)
    {lo hi T A M radius : ℝ} (hlo : 0 < lo) (hb : b ∈ Ioo lo hi)
    (hT : 0 < T) (hM : 0 ≤ M) (hRadius : 0 < radius)
    (hDisk : ∀ i, radius ≤ (O i).radius)
    (R : Param → ℝ → ℝ)
    (J : ∀ θ ∈ X, PilotGrazingChart (G θ))
    (hJ : ∀ θ (hθ : θ ∈ X), let j := J θ hθ
      T ≤ j.T ∧ j.lo = lo ∧ j.hi = hi ∧ j.A = A ∧ j.M = M ∧ j.R = R θ)
    {U : Set PilotRayState} (hU : IsOpen U)
    (hRim : ∀ θ ∈ X, ∀ i, (θ,0,b • (O i).center,-(O i).center) ∈ U)
    (hSmooth : ContDiffOn ℝ 2 (fun a : PilotRayState =>
      ScalarModel.Stations.coneFrequency (G a.1).g a.2.1 a.2.2.1 a.2.2.2) U) :
    ∃ τ > 0, τ ≤ T ∧ ∀ᶠ N : ℕ in atTop,
      ∀ θ ∈ X, ∀ i, ∀ K > 0, ∃ y p : ℝ → Space3,
        ScalarModel.Stations.ray (G θ).g 0 τ y p ∧
        y 0 = (b - D.depth / N) • (O i).center ∧
        b - ‖y 0‖ = D.depth / N ∧ ‖p 0‖ = K ∧
        1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N ∧
        StationPlacement.direction (y 0) = (O i).center ∧
        ∀ t ∈ Icc 0 τ,
          ‖y t‖ ∈ Ioo lo hi ∧ K / 2 ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K ∧
          D.depth / (2 * N) ≤ R θ t - ‖y t‖ ∧ R θ t - ‖y t‖ ≤ 2 * D.depth / N ∧
          ⟪y t,p t⟫_ℝ < 0 ∧
          Metric.ball (StationPlacement.direction (y t)) ((O i).radius / 2) ⊆ (O i).region := by
  have hb' := hlo.trans hb.1
  obtain ⟨T₁,hT₁,hT₁T,ρ,hρ,hFlow⟩ :=
    pilotParam_normalizedFlow (g := fun θ => (G θ).g) hX O hb' hb hT hU hRim hSmooth
  let S := (b / (lo * (1 / 2))) ^ 2 * D.grazingSine ^ 2
  obtain ⟨τ,hτ,hτ₁,hτO,hτG⟩ := short_interval (A := A) (B := M * S)
    hT₁ hlo hM D.depthPositive hRadius
  refine ⟨τ,hτ,hτ₁.trans hT₁T,?_⟩
  have hBig : ∀ᶠ N : ℕ in atTop, max 1 (2 * S) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  have hNear := eventually_all.2
    (fun i => eventually_pilotGrazingLaunch_near D (O i) hb' hρ)
  filter_upwards [hNear,hBig] with N hNear hN
  intro θ hθ i K hK
  obtain ⟨hJT,hJlo,hJhi,hJA,hJM,hJR⟩ := hJ θ hθ
  have hSubChart : Icc (0 : ℝ) T₁ ⊆ Icc 0 (J θ hθ).T :=
    Icc_subset_Icc_right (hT₁T.trans hJT)
  let j : PilotGrazingChart (G θ) := { J θ hθ with
    T := T₁
    time_pos := hT₁
    face := fun t ht => (J θ hθ).face t (hSubChart ht)
    face_ode := fun t ht => (J θ hθ).face_ode t (hSubChart ht)
    radial_symbol := fun t ht => (J θ hθ).radial_symbol t (hSubChart ht)
    radial_smooth := fun t ht => (J θ hθ).radial_smooth t (hSubChart ht)
    speed := fun t ht => (J θ hθ).speed t (hSubChart ht)
    inward_lip := fun t ht => (J θ hθ).inward_lip t (hSubChart ht) }
  have hjAnn : j.lo = lo ∧ j.hi = hi := ⟨hJlo,hJhi⟩
  obtain ⟨y₀,q₀,hNear,hY₀,_,hDepth,hQ₀,hIn,hSine,hCenter⟩ := hNear i
  obtain ⟨y,q,hRay,hY,hQ,hAnn⟩ := hFlow θ hθ i y₀ q₀ hNear
  let p (t : ℝ) : Space3 := K • q t
  have hAnn' (t : ℝ) (ht : t ∈ Icc 0 T₁) : ‖y t‖ ∈ Ioo j.lo j.hi := by
    rw [hjAnn.1,hjAnn.2]
    exact (hAnn t ht).1
  have hRay' : ScalarModel.Stations.ray (G θ).g 0 T₁ y p :=
    pilotGrazing_ray_scale j le_rfl hK hRay hAnn'
  have hP (t : ℝ) : ‖p t‖ = K * ‖q t‖ := by
    dsimp only [p]
    rw [norm_smul, Real.norm_of_nonneg hK.le]
  have hP₀ : ‖p 0‖ = K := by rw [hP,hQ,hQ₀,mul_one]
  have hIn' : ⟪y 0,p 0⟫_ℝ < 0 := by
    dsimp only [p]
    rw [real_inner_smul_right,hY,hQ]
    exact mul_neg_of_pos_of_neg hK hIn
  have hSine' : 1 - (⟪y 0,p 0⟫_ℝ / (‖y 0‖ * K)) ^ 2 = D.grazingSine ^ 2 / N := by
    dsimp only [p]
    have he : K * ⟪y₀,q₀⟫_ℝ / (‖y₀‖ * K) = ⟪y₀,q₀⟫_ℝ / ‖y₀‖ := by field_simp
    rwa [real_inner_smul_right,hY,hQ,he]
  have hCompare (t : ℝ) (ht : t ∈ Icc 0 T₁) :
      (1 / 2 : ℝ) * K ≤ ‖p t‖ ∧ ‖p t‖ ≤ 2 * K := by
    have h := (hAnn t ht).2
    rw [hP,mul_comm (1 / 2 : ℝ),mul_comm (2 : ℝ)]
    exact ⟨mul_le_mul_of_nonneg_left h.1.le hK.le,mul_le_mul_of_nonneg_left h.2.le hK.le⟩
  have hTimeO : (j.M / j.lo) * τ ≤ (O i).radius / 2 := by
    rw [show j.M = M from hJM,hjAnn.1]
    exact hτO.trans (div_le_div_of_nonneg_right (hDisk i) (by norm_num))
  have hTimeG (t : ℝ) (ht : t ∈ Icc 0 τ) :
      gronwallBound 0 j.A
        (j.A * D.depth + j.M * ((b / (j.lo * (1 / 2))) ^ 2 * D.grazingSine ^ 2)) t ≤ D.depth / 2 := by
    rw [show j.A = A from hJA,show j.M = M from hJM,hjAnn.1]
    exact hτG t ht
  have hN' : max 1 (2 * ((b / (j.lo * (1 / 2))) ^ 2 * D.grazingSine ^ 2)) ≤ (N : ℝ) := by
    rw [hjAnn.1]
    exact hN
  have hReached := pilotGrazing_ray_margin_at j D (O i) (by norm_num : 0 < (1 : ℝ) / 2)
    hτ₁ hTimeO hTimeG hN' hK hRay' (fun t ht => ⟨hAnn' t ht,(hCompare t ht).1⟩)
    (hY ▸ hDepth) hP₀ hIn' hSine' (hY ▸ hCenter)
  have hSub : Icc (0 : ℝ) τ ⊆ Icc 0 T₁ := Icc_subset_Icc_right hτ₁
  refine ⟨y,p,fun t ht => hRay' t (hSub ht),hY.trans hY₀,hY ▸ hDepth,hP₀,hSine',hY ▸ hCenter,?_⟩
  intro t ht
  obtain ⟨hLower,hUpper⟩ := hCompare t (hSub ht)
  obtain ⟨hGap,hGap',hInward,_,hAngular⟩ := hReached t ht
  rw [show j.R = R θ from hJR] at hGap hGap'
  exact ⟨(hAnn t (hSub ht)).1,by linarith,hUpper,hGap,hGap',hInward,hAngular⟩

end QG.Scalar.Measurements.Stations
