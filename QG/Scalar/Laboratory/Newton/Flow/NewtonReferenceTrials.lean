import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability
import QG.Scalar.Laboratory.Newton.Flow.NewtonReferenceEquation
import QG.Scalar.Geometry.Dirichlet.SpatialSpeed

/-! A single speed bound and a common dilation margin for all seven
uncut reference orbits in the Newton timing tests. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X xNorm_nonneg phaseGradient_exists)
open Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000

variable {c : Constants} {C : Chart c} (e : Canonical.Evolution C)
  (T : History → Tangent) (δ : ℝ)

/-- When the sheared point is in the active mass window, the unsheared
point still fits inside the dilation ball with upper mass twice the
nominal mass. The radius can be prescribed before all seven trials. -/
theorem newton_trial_margin {R : ℝ} (hR : 0 < R) :
    NewtonTrialFits e T δ (fun z _ t => ∀ s, |s| ≤ t →
      let y := e.flow (energyData c z) s
      xNorm 2 y < R ∧ 7 * normAmp y ^ 2 ≤ 8 * normAmp (newtonStrongCentre c y) ^ 2) := by
  intro p q f V hCal
  obtain ⟨M,hM,centre⟩ := newton_strong_centre c
  have trial (z h : Label) (hz : Fields.NewtonTrial p q f V z h) :
      ∀ᶠ a : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), ∀ s, |s| ≤ a.2 →
        let y := e.flow (energyData c (a.1 • z)) s
        xNorm 2 y < R ∧ 7 * normAmp y ^ 2 ≤ 8 * normAmp (newtonStrongCentre c y) ^ 2 := by
    obtain ⟨K,_,b,hb,ray⟩ := newton_short_ray e (hz.ne_zero hCal)
    have small (D : ℝ) {r : ℝ} (hr : 0 < r) :
        ∀ᶠ a : ℝ in 𝓝[>] 0, D * a < r := by
      have hc : ContinuousAt (fun a : ℝ => D * a) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      exact hc.continuousWithinAt.eventually_lt_const (by simpa only [mul_zero] using hr)
    have pos : ∀ᶠ a : ℝ in 𝓝[>] 0, 0 < a := self_mem_nhdsWithin
    filter_upwards [ray, (pos.and ((small K hR).and (small (16*M*K^2) hb))).prod_mk pos]
      with a hRay hBounds s hs y
    obtain ⟨⟨ha,haR,hb'⟩,_⟩ := hBounds
    obtain ⟨hSmooth,hY,hFloor⟩ := hRay s (abs_le.mp hs)
    obtain ⟨hX,_,hDiff⟩ := centre (hSmooth 2)
    let x := newtonStrongCentre c y
    have hError : 16 * normAmp (x-y) ≤ normAmp y := calc
      _ ≤ 16 * (M * (K * a.1)^2) := mul_le_mul_of_nonneg_left
        ((amplitude_norm_of_X (x_sub hX (hSmooth 2))).2.trans (hDiff.trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (xNorm_nonneg _ _) hY 2) hM))) (by norm_num)
      _ = 16 * M * K^2 * a.1 * a.1 := by ring
      _ ≤ b * a.1 := mul_le_mul_of_nonneg_right hb'.le ha.le
      _ ≤ _ := hFloor
    have hx := (amplitude_norm_of_X hX).1
    have hy := (amplitude_norm_of_X (hSmooth 2)).1
    have hGap : |normAmp x - normAmp y| ≤ normAmp (x-y) := by
      rw [← ampLp_norm hx, ← ampLp_norm hy, ← ampLp_norm (amplitude_sub hx hy), ampLp_sub hx hy]
      exact abs_norm_sub_norm_le _ _
    have hSmall : 15 * normAmp y ≤ 16 * normAmp x := by
      linarith only [(abs_le.mp hGap).1, hError]
    refine ⟨hY.trans_lt haR,?_⟩
    change 7 * normAmp y ^ 2 ≤ 8 * normAmp x ^ 2
    have hn : 0 ≤ normAmp y := Real.sqrt_nonneg _
    have hsquared := pow_le_pow_left₀ (mul_nonneg (by norm_num) hn) hSmall 2
    rw [mul_pow, mul_pow] at hsquared
    linarith only [hsquared,sq_nonneg (normAmp y)]
  have pair (i j : Bool) := trial _ _ (.inl ⟨i,j,rfl,rfl⟩)
  have ref (j : Bool) := trial _ _ (.inr (.inl ⟨j,rfl,rfl⟩))
  have tensor := trial _ _ (.inr (.inr ⟨rfl,rfl⟩))
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (pair i),
    eventually_all.mpr ref,tensor] with a pairs refs tensor'
  intro _ _ z h hz _
  rcases hz with ⟨i,j,rfl,rfl⟩ | ⟨j,rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact pairs i j
  · exact refs j
  · exact tensor'

private theorem reference_speed :
    ∃ r > (0:ℝ), ∃ B ≥ (0:ℝ),
      ∀ {z : Label} {t : ℝ}, Geometry.ShortSignedEntrance e T z δ t →
      ∀ s, |s| ≤ t → xNorm 2 (e.flow (energyData c z) s) < r →
      let q := fun τ => newtonStrongCentre c (e.flow (energyData c z) τ)
      ‖deriv (fun τ => coordinates 2 (q τ)) s‖ ≤ B := by
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  obtain ⟨r,hr,hrG,K,hK,speed⟩ := G.hamiltonian_speed
  let H := trialEinsteinStrongShear c
  obtain ⟨A,hA,hH⟩ := H.isBoundedBilinearMap.bound
  let D := K * (e.bound * |δ|)
  have hB := zero_le_one.trans e.positive.2.2.2.1
  have hD : 0 ≤ D := by unfold D; positivity
  refine ⟨min r 1,lt_min hr one_pos,D+A*D*1+A*1*D,by positivity,?_⟩
  intro z t he s hs hSmall q
  let y := e.flow (energyData c z) s
  let v := coordinates 2 (vectorField (e.grad y))
  let p := coordinates 2 y
  obtain ⟨hy,hSmooth,hDeriv⟩ := he.solves.2 s (abs_le.mp (hs.trans he.horizon.2.le))
  have h₁ := lt_min_iff.mp hSmall
  have hp : ‖p‖ ≤ 1 := (coordinates_norm_le_xNorm hy.1).trans h₁.2.le
  obtain ⟨hg,hgBound⟩ := speed y ⟨hy.1,h₁.1⟩ hSmooth
  have hEq := newton_gradient_match e G hy ⟨hy.1,h₁.1.trans_le hrG⟩
  have hvEq : vectorField (e.grad y) =ᵐ[volume] vectorField (G.grad y) :=
    hEq.mono fun k hk => funext fun i => by simp only [vectorField,y,hk]
  have hv : ‖v‖ ≤ D := by
    rw [show v = coordinates 2 (vectorField (G.grad y)) from
      Canonical.SmallBranch.coordinates_congr (hDeriv 2).1 hg hvEq]
    refine (coordinates_norm_le_xNorm hg).trans (hgBound.trans ?_)
    exact mul_le_mul_of_nonneg_left (((lower_X (by decide : 3 ≤ 6) (hSmooth 6)).2.trans
      (he.charges s hs).1).trans (mul_le_mul_of_nonneg_left (le_abs_self _) hB)) hK.le
  rw [(newton_reference_derivative he hs).deriv]
  change ‖v + H v p + H p v‖ ≤ _
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add hv ((hH v p).trans ?_))) ((hH p v).trans ?_))
  · gcongr
  · gcongr

/-- At all dates of all seven trials the gradient of the corrected
energy has the actual reference derivative, with one speed ceiling. -/
theorem newton_reference_trials :
    ∃ B ≥ (0:ℝ), NewtonTrialFits e T δ (fun z _ t =>
      let x := fun τ => newtonStrongCentre c (e.flow (energyData c z) τ)
      let p := fun τ => newtonPoint (x τ)
      ∀ s, |s| ≤ t → X 2 (x s) ∧ ∃ g : Amp, X 2 g ∧
        newtonPoint g = (trialEinsteinPhysicalGradient c).gradient (p s) + p s ∧
        X 2 (vectorField g) ∧ HasDerivAt p (newtonPoint (vectorField g)) s ∧
        ‖deriv p s‖ ≤ B) := by
  obtain ⟨r,hr,equation⟩ := newton_reference_equation e
  obtain ⟨r',hr',B,hB,bound⟩ := reference_speed e T δ
  refine ⟨B,hB,?_⟩
  intro a q f V hCal
  filter_upwards [newton_trial_margin e T δ (lt_min hr hr') a q f V hCal] with y small
  intro hα ht z h hz he x p s hs
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp (small hα ht z h hz he s hs).1
  obtain ⟨hx,g,hg,hCoord,hv,hd,_⟩ := equation he s hs h₁
  have hp : HasDerivAt p (newtonPoint (vectorField g)) s := newton_point_derivative hd
  refine ⟨hx,g,hg,?_,hv,hp,?_⟩
  · change newtonPoint g = (trialEinsteinPhysicalGradient c).gradient (newtonPoint (x s)) +
      newtonPoint (x s)
    rw [newton_point_eq hg,newton_point_eq hx]
    exact Subtype.ext hCoord
  · have hSpeed : ‖deriv (fun τ => coordinates 2 (x τ)) s‖ ≤ B := bound he s hs h₂
    have hd' : HasDerivAt (fun τ => coordinates 2 (x τ)) (coordinates 2 (vectorField g)) s := hd
    rw [hd'.deriv] at hSpeed
    rw [hp.deriv,newton_point_eq hv]
    exact hSpeed

end QG.Scalar.Laboratory
