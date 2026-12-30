import QG.Scalar.Geometry.Flow.SecondVariation
import QG.Scalar.Geometry.Flow.ReadingFirst

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff InnerProductSpace Topology

namespace QG.Scalar.Geometry
open ScalarModel Boson Canonical Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

private theorem xWeight_order_zero (y : Amp) : xWeight 0 y = y := by
  funext k
  simp [xWeight, weightedAmp]

private theorem coordinates_order_zero_ae {y : Amp} (hy : X 0 y) (i : Component) :
    ⇑(coordinates 0 y i) =ᵐ[volume] fun k => y k i := by
  simpa only [coordinates, dite_eq_left (hy.1 i), xWeight_order_zero] using (hy.1 i).coeFn_toLp

private theorem coordinates_pair {y v : Amp} (hy : X 0 y) (hv : X 0 v) :
    (∑ i, ⟪coordinates 0 y i, coordinates 0 v i⟫_ℂ) = pairAmp y v := by
  let F (i : Component) (k : Space3) := ⟪coordinates 0 y i k, coordinates 0 v i k⟫_ℂ
  have hF (i : Component) : Integrable (F i) := L2.integrable_inner (coordinates 0 y i) (coordinates 0 v i)
  calc
    _ = ∑ i, ∫ k, F i k := Finset.sum_congr rfl fun i _ => L2.inner_def _ _
    _ = ∫ k, ∑ i, F i k := (integral_finsetSum Finset.univ fun i _ => hF i).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [ae_all_iff.mpr (coordinates_order_zero_ae hy),
        ae_all_iff.mpr (coordinates_order_zero_ae hv)] with k hk hl
      exact Finset.sum_congr rfl fun i _ => by simp only [F, hk i, hl i, RCLike.inner_apply']

/-- The phase pairing for a fixed annular amplitude, as a continuous real-linear functional on coordinates. -/
def annularPhase (c : Constants) (b : Amp) : Phase →L[ℝ] ℝ :=
  let v := coordinates 0 (toAmp c b)
  (-2 : ℝ) • ∑ i : Component, Complex.imCLM ∘L
    ((innerSL ℂ (v i)).restrictScalars ℝ) ∘L ContinuousLinearMap.proj i

theorem annularPhase_coordinates (c : Constants) {b : Amp} (hb : Annular b) {y : Amp} (hy : X 0 y) :
    annularPhase c b (coordinates 0 y) = ell c b y := by
  let v := toAmp c b
  have hX : X 0 v := by simpa only [X, xWeight_order_zero, v] using annular_toAmp (c := c) hb
  simp only [annularPhase, smul_apply, smul_eq_mul, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, ell]
  change (-2 : ℝ) * (∑ i, Complex.imCLM ⟪coordinates 0 v i, coordinates 0 y i⟫_ℂ) =
    2 * (pairAmp y v).im
  rw [← map_sum Complex.imCLM, coordinates_pair hX hy, Complex.imCLM_apply, ← pair_conj v y, Complex.conj_im]
  ring

private theorem second_via_phase {f : ℝ → ℝ} {g : ℝ → Phase} {u : Phase}
    (L : Phase →L[ℝ] ℝ)
    (he : f =ᶠ[𝓝 0] L ∘ g)
    (h₁ : ∀ᶠ h in 𝓝 0, DifferentiableAt ℝ g h)
    (h₂ : HasDerivAt (deriv g) u 0) :
    HasDerivAt (deriv f) (L u) 0 ∧ iteratedDeriv 2 f 0 = L u := by
  have hder : deriv f =ᶠ[𝓝 0] fun h => L (deriv g h) := by
    filter_upwards [he.eventuallyEq_nhds, h₁] with h hh hd
    exact ((L.hasFDerivAt.comp_hasDerivAt h hd.hasDerivAt).congr_of_eventuallyEq hh).deriv
  have huv : HasDerivAt (deriv f) (L u) 0 :=
    (L.hasFDerivAt.comp_hasDerivAt 0 h₂).congr_of_eventuallyEq hder
  refine ⟨huv, ?_⟩
  change iteratedDeriv (1 + 1) f 0 = _
  rw [iteratedDeriv_succ, iteratedDeriv_one, huv.deriv]

namespace EinsteinFlow
variable {c : Constants} (F : EinsteinFlow c)

private theorem ray_coordinate_regular :
    ∃ E > 0, ∀ {δ : ℝ} {x a : Amp} {t : ℝ},
      δ ∈ Ioc 0 E → SmoothEnergy x → xNorm 6 x ≤ δ → SmoothEnergy a → |t| ≤ F.time / δ →
      (∀ᶠ h in 𝓝 (0 : ℝ), X 0 (F.flow (x + h • a) t)) ∧
      ∀ᶠ h in 𝓝 (0 : ℝ), DifferentiableAt ℝ (fun k : ℝ => coordinates 0 (F.flow (x + k • a) t)) h := by
  obtain ⟨E, hE, _, hfamily⟩ := F.family_c1_with_directions
  refine ⟨E, hE, ?_⟩
  intro δ x a t hδ hx hsize ha ht
  let z (h : ℝ) := x + h • a
  let g (h : ℝ) := coordinates 0 (F.flow (z h) t)
  have hz : TangentBuffer.SmoothFamily z univ := by
    simpa only [z, add_comm] using smoothFamily_kick (smoothFamily_ray ha) hx
  have hz0 : xNorm 6 (z 0) ≤ δ := by simpa only [z, zero_smul, add_zero] using hsize
  obtain ⟨ρ, hρ, _, T, hT, hsol, _, hD⟩ :=
    hfamily (P := ℝ) (z := z) (p := 0) (δ := δ) isOpen_univ (mem_univ (0 : ℝ)) hz hz0 hδ
  have htT : |t| < T := ht.trans_lt hT
  have hB := Metric.ball_mem_nhds (0 : ℝ) hρ
  obtain ⟨v, _, _, hv⟩ := hD 1
  have h₁ : ∀ᶠ h in 𝓝 0, DifferentiableAt ℝ g h := by
    filter_upwards [hB] with h hh
    have hd := (hv 0).2 (h,t) ⟨hh, abs_le.mp htT.le⟩
    have hd' : HasDerivAt g (coordinates 0 (v (h,t))) h := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd ⊢
      simpa only [g, smul_eq_mul, mul_one, zero_add, zero_smul, add_zero] using hd
    exact hd'.differentiableAt
  refine ⟨?_, h₁⟩
  filter_upwards [hB] with h hh
  exact (((hsol h hh).2.2 t (abs_le.mp htT.le)).2.1 0)

/-- A single second energy derivative gives the actual second derivative
for all annular scalar readings on the common closed time interval. -/
theorem second_reading :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
      ∀ {δ : ℝ} {x a : Amp} {t : ℝ}, δ ∈ Ioc 0 d → SmoothEnergy x → xNorm 6 x ≤ δ →
        SmoothEnergy a → |t| ≤ τ / δ → ∃ u, SmoothEnergy u ∧ ∀ b, Annular b →
          let f := fun h : ℝ => ell c b (F.flow (x + h • a) t);
          HasDerivAt (deriv f) (ell c b u) 0 ∧ iteratedDeriv 2 f 0 = ell c b u := by
  obtain ⟨D, hD, hDF, τ, hτ, hτF, hsecond⟩ := F.second_ray
  obtain ⟨E, hE, hregular⟩ := F.ray_coordinate_regular
  refine ⟨min D E, lt_min hD hE, (min_le_left ..).trans hDF, τ, hτ, hτF, ?_⟩
  intro δ x a t hδ hx hsize ha ht
  obtain ⟨u, hu, hsecond'⟩ := hsecond (δ := δ) (x := x) (a := a) (t := t)
    ⟨hδ.1, hδ.2.trans (min_le_left ..)⟩ hx hsize ha ht
  obtain ⟨hS, h₁⟩ := hregular (δ := δ) (x := x) (a := a) (t := t)
    ⟨hδ.1, hδ.2.trans (min_le_right ..)⟩ hx hsize ha
    (ht.trans (div_le_div_of_nonneg_right hτF hδ.1.le))
  let z (h : ℝ) := x + h • a
  let g (h : ℝ) := coordinates 0 (F.flow (z h) t)
  refine ⟨u, hu, fun b hb => ?_⟩
  let L := annularPhase c b
  let f (h : ℝ) := ell c b (F.flow (z h) t)
  have he : f =ᶠ[𝓝 0] L ∘ g := by
    filter_upwards [hS] with h hh
    exact (annularPhase_coordinates c hb hh).symm
  have h₂ : HasDerivAt (deriv g) (coordinates 0 u) 0 := (hsecond' 0).1
  have h := second_via_phase L he h₁ h₂
  change HasDerivAt (deriv f) (ell c b u) 0 ∧ iteratedDeriv 2 f 0 = ell c b u
  simpa only [L, annularPhase_coordinates c hb (hu 0)] using h

end EinsteinFlow
end QG.Scalar.Geometry
