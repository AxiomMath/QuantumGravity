import QG.Scalar.Laboratory.Newton.Flow.NewtonCentreOrders
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyLimit
import QG.Scalar.Laboratory.Newton.Densities.NewtonTrialGradient
import QG.Scalar.Laboratory.Newton.Flow.NewtonVelocityAccuracy

/-! Realize the hypotheses of gradient consistency and stability on
the same signed orbit, with a common dyad interval for nearby data. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open Canonical.BH.RegularFlow
open QG.Scalar.Geometry (coordinates_norm_le_xNorm lower_X x_add xNorm_add_le xNorm_nonneg)
open private strongFree trialScreen
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- The exact orbit and its scalar and derivative tests in the
free phase. Both bounds apply at the two signed endpoints. -/
structure NewtonOrbit (c : Constants) (r T : ℝ) (q : ℝ → Amp) : Prop where
  time : 0 ≤ T
  smooth : ∀ s, |s| ≤ T → SmoothEnergy (q s)
  small : ∀ s, |s| ≤ T → xNorm 2 (q s) ≤ r/2
  high : ∃ B ≥ (0:ℝ), ∀ s, |s| ≤ T → xNorm 6 (q s) ≤ B
  equation : ∃ V ≥ (0:ℝ), ∀ s, |s| ≤ T →
    let p := fun t => newtonPoint (q t)
    let G := (trialEinsteinPhysicalGradient c).gradient
    ‖G (p s)‖ ≤ 1 ∧ ‖deriv p s‖ ≤ V ∧
    ∃ g : Amp, X 2 g ∧ newtonPoint g = G (p s) + p s ∧
      X 2 (vectorField g) ∧ HasDerivAt p (newtonPoint (vectorField g)) s

/-- A uniform analytic neighbourhood for the uncut nonlinear gradient. -/
private theorem gradient_near (c : Constants) :
    ∃ r > (0:ℝ), ∀ z : E, ‖z‖ ≤ r →
      let G := (trialEinsteinPhysicalGradient c).gradient
      ContinuousAt G z ∧ ‖G z‖ ≤ 1 := by
  let : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe
  let G := trialEinsteinPhysicalGradient c
  have h : ∀ᶠ z : E in 𝓝 0, ContinuousAt G.gradient z ∧ ‖G.gradient z‖ ≤ 1 := by
    filter_upwards [G.analytic.eventually_analyticAt,
      G.analytic.continuousAt.norm.eventually_lt_const
        (show ‖G.gradient 0‖ < 1 by rw [G.vacuum,norm_zero]; exact zero_lt_one)] with z hz hs
    exact ⟨hz.continuousAt,hs.le⟩
  obtain ⟨r,hr,near⟩ := Metric.eventually_nhds_iff.mp h
  exact ⟨r/2,half_pos hr,fun _ hz =>
    near (by rw [dist_zero_right]; exact hz.trans_lt (half_lt_self hr))⟩

theorem newton_point_norm_le {y : Amp} (hy : X 2 y) :
    ‖newtonPoint y‖ ≤ xNorm 2 y := by
  rw [newton_point_eq hy]
  exact coordinates_norm_le_xNorm hy

/-- A bound on the physical order-two norm gives the upper end of
the common dyad list, including on nearby solutions. -/
theorem newton_phase_energy_upper {c : Constants} {a : ℝ} (ha : 0 < a) {y : Amp}
    (hy : X 2 y) (hs : xNorm 2 y ≤ newtonPhaseRadius c a) :
    normAmp y ^ 2 ≤ c.mass*a/4 := by
  have hm : 0 < c.mass*a := mul_pos (Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)) ha
  have hr : newtonPhaseRadius c a ≤ Real.sqrt (c.mass*a)/4 :=
    div_le_self (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have h := pow_le_pow_left₀ (show 0 ≤ normAmp y from Real.sqrt_nonneg _)
    ((amplitude_norm_of_X hy).2.trans (hs.trans hr)) 2
  rw [div_pow,Real.sq_sqrt hm.le] at h
  linarith only [h,hm]

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

/-- Each of the seven signed experiments supplies one compact orbit
for the uncut equation and a positive energy interval for the entire
finite-scale comparison. The lower endpoint also covers close states. -/
theorem newton_orbit_trials
    (G : TrialShellBounds x.F.energy (P.rows d) (c.mass*a) (24*(c.mass/4800)/c.mass))
    (hP : P.controls) (hC : 0 < C₀) (ha : a ≤ 1)
    (hSmall : newtonOpeningBudget c * Real.sqrt a ≤ min 1 P.b₀)
    (hCap : 3 * Real.sqrt (c.mass*(2*a)) <
      min (einsteinStationary c).radius (newton_scaled_gradient c).choose)
    (hb : Tendsto b atTop atTop) (hslow : ∀ᶠ j in atTop, b j ≤ j)
    (hℓ : Tendsto ℓ atTop atTop) (S : Sectors x.H) (hFree : x.F = S.fock c.hbar)
    {C : Chart c} (e : Canonical.Evolution C) (T : History → Tangent) (δ : ℝ) :
    NewtonTrialFits e T δ (fun z _ t =>
      let q := fun u => newtonStrongCentre c (e.flow (energyData c z) u)
      let Q := newtonPoint '' newtonTrialCentres e z t
      NewtonOrbit c (newtonPhaseRadius c a) t q ∧ IsCompact Q ∧
        NewtonScaledReference c a (4 * Real.sqrt (c.mass*a)) (C.energy z) Q ∧
        ∃ lo > (0:ℝ), (∀ w ∈ Q, strongFree w ∈ Icc lo (c.mass*a/4)) ∧
          ∃ η > (0:ℝ), ∀ s, |s| ≤ t → ∀ y : Amp, X 2 y →
            normAmp (y - q s) ≤ η → lo ≤ normAmp y ^ 2) := by
  obtain ⟨r,hr,near⟩ := gradient_near c
  have hrad := newton_phase_radius_pos c A.a_pos
  have hma := Real.sqrt_pos.mpr G.scale_pos
  obtain ⟨V,hV,velocity⟩ := newton_reference_trials e T δ
  have centres := newton_trial_centres d P G hP hC ha hSmall hb hslow hℓ S hFree e T δ
    (lt_min (half_pos hrad) hr)
  intro p q₀ f E₀ hCal
  filter_upwards [centres p q₀ f E₀ hCal,velocity p q₀ f E₀ hCal,
    newton_trial_gradient e T δ A.a_pos hSmall hCap p q₀ f E₀ hCal]
    with y entry move scaleAt hα ht z h hz he q Q
  obtain ⟨positive,hc,small,_⟩ := entry hα ht z h hz he
  have mem (s : ℝ) (hs : |s| ≤ y.2) : q s ∈ newtonTrialCentres e (y.1 • z) y.2 :=
    ⟨s,abs_le.mp hs,rfl⟩
  have hy (s : ℝ) (hs : |s| ≤ y.2) := (small _ (mem s hs)).2
  have hNear (s : ℝ) (hs : |s| ≤ y.2) :=
    near (newtonPoint (q s)) ((newton_point_norm_le (hy s hs).1).trans
      ((hy s hs).2.trans (min_le_right _ _)))
  obtain ⟨B,hB,horder⟩ := newton_centre_orders he 6
  have smooth (s : ℝ) (hs : |s| ≤ y.2) : SmoothEnergy (q s) :=
    newton_centre_smooth c (he.solves.2 s (abs_le.mp (hs.trans he.horizon.2.le))).2.1
  refine ⟨⟨ht.le,smooth,fun s hs => (hy s hs).2.trans (min_le_left _ _),
    ⟨B,hB,fun s hs => horder _ (mem s hs)⟩,V,hV,?_⟩,?_,?_,?_⟩
  · intro s hs
    obtain ⟨_,g,hg,hrep,hv,hd,hbound⟩ := move hα ht z h hz he s hs
    exact ⟨(hNear s hs).2,hbound,g,hg,hrep,hv,hd⟩
  · have hCompact := (newton_reference_compact he).image trialScreen.continuous
    rw [image_image] at hCompact
    exact hCompact
  · rintro _ ⟨_,⟨s,hs,rfl⟩,rfl⟩
    have hs' := abs_le.mpr hs
    refine ⟨(hNear s hs').1,?_⟩
    intro u hu hRange D
    have hE : strongFree (newtonPoint (q s)) = normAmp (q s)^2 := by
      rw [newton_point_eq (hy s hs').1,strongFree_weakNorm,weakNorm_physical]
    change u * strongFree (newtonPoint (q s)) ∈ _ at hRange
    change ‖D (newtonPoint (q s))‖ < _ ∧ trialEinsteinPhysicalRemainder c
      (D (newtonPoint (q s))) = u * (C.energy (y.1 • z) - strongFree (newtonPoint (q s))) ∧ _
    rw [hE] at hRange ⊢
    obtain ⟨_,hBound,hValue,hGrad⟩ := scaleAt hα ht z h hz he s hs' u hu hRange.1 hRange.2
    exact ⟨hBound.trans_lt (by linarith only [hma]),hValue,hGrad⟩
  obtain ⟨lo,hlo,_,_,η,hη,bounds⟩ := newton_energy_range positive hc
  refine ⟨lo,hlo,?_,η,hη,fun s hs v hv hdist =>
    (bounds _ (mem s hs) (amplitude_norm_of_X hv).1 hdist).1⟩
  rintro _ ⟨w,hw,rfl⟩
  obtain ⟨hwX,hSize⟩ := (small _ hw).2
  rw [newton_point_eq hwX,strongFree_weakNorm,weakNorm_physical]
  have hNear : normAmp (w-w) ≤ η := by rw [sub_self,normAmp_zero]; exact hη.le
  exact ⟨(bounds _ hw (positive _ hw).1 hNear).1,newton_phase_energy_upper A.a_pos hwX
    (hSize.trans ((min_le_left _ _).trans (half_le_self hrad.le)))⟩

end QG.Scalar.Laboratory
