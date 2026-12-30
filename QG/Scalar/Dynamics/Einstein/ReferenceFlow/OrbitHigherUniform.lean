import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherGerm
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitHigherStrong
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitReferenceLive

/-! `sp:II:dy:fit-theorem`. Remove the physical activation on a germ at every point of a
sufficiently late tracked signed arc. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering QG.Scalar.Laboratory Geometry.Dirichlet
open Canonical.CellRegion (Profiles scale)
open Canonical.RadialDelay (UpperMesh Design)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- A moving finite point approaches the exact reference in the strong
chart, even when only the error in physical amplitude has been estimated. -/
theorem orbit_higher_point {c : Constants} {a r T : ℝ} {u : Amp} {q : ℝ → Amp}
    (ref : OrbitReference c a r T u q) {y : ℕ → ℝ → Amp}
    (hSize : ∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) ∧ xNorm 6 (y n s) ≤ r/2)
    (hTrack : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε)
    {t : ℕ → ℝ} {t₀ : ℝ} (ht : ∀ n, t n ∈ Icc (-T) T) (ht₀ : t₀ ∈ Icc (-T) T)
    (hTime : Tendsto t atTop (𝓝 t₀)) :
    Tendsto (fun n => newtonPoint (y n (t n))) atTop (𝓝 (newtonPoint (q t₀))) := by
  have hLimit := (ref.continuous.continuousWithinAt ht₀).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨hTime,.of_forall ht⟩)
  have hSmooth := ref.orbit.smooth t₀ (abs_le.mpr ht₀)
  have hStrong := hSize.mono fun n hn => hn (t n) (abs_le.mpr (ht n))
  refine orbit_higher_strong (y := fun n => y n (t n)) hSmooth hStrong ?_
  have hClose := (weakHilbert.continuous.tendsto _).comp hLimit
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hStrong,hTrack (ε/2) (half_pos hε),Metric.tendsto_nhds.mp hClose _ (half_pos hε)]
    with n hy hError hNear
  let p := fun v => weakHilbert (newtonPoint v)
  have distEq {v w : Amp} (hv : X 2 v) (hw : X 2 w) :
      dist (p v) (p w) = normAmp (v - w) := by
    rw [dist_eq_norm]
    unfold p
    rw [← map_sub]
    exact newton_point_distance hv hw
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ normAmp _ from Real.sqrt_nonneg _),
    ← distEq (hy.1 2) (hSmooth 2)]
  have h₁ := hError _ (abs_le.mpr (ht n))
  rw [← distEq (hy.1 2) (ref.orbit.smooth _ (abs_le.mpr (ht n)) 2)] at h₁
  exact (dist_triangle _ (p (q (t n))) _).trans_lt
    ((add_lt_add_of_le_of_lt h₁ hNear).trans_eq (add_halves ε))

/-- The common live list is fixed at the incident mass. In a late tail
all its rows may be differentiated on the activation plateau or outside
the mass support, uniformly in the two signed dates. -/
theorem orbit_higher_uniform {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    {a r T : ℝ} {u : Amp} {q : ℝ → Amp} (ref : OrbitReference c a r T u q)
    (ha : 0 < a) (hr : r ≤ newtonPhaseRadius c a)
    {L e : ℕ → ℝ} {B : ℕ → Finset ℕ} (hL : Tendsto L atTop atTop) (hl : ∀ n, 0 < L n)
    (he : Tendsto e atTop (𝓝 (normAmp (newtonStrongCentre c u)^2)))
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*a) (L n*e n) (B n))
    {y : ℕ → ℝ → Amp}
    (hSize : ∀ᶠ n in atTop, ∀ s, |s| ≤ T → SmoothEnergy (y n s) ∧ xNorm 6 (y n s) ≤ r/2)
    (hTrack : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ s, |s| ≤ T → normAmp (y n s - q s) ≤ ε)
    {f g : ℕ → ℕ → E → ℝ}
    (hAgree : ∀ᶠ n in atTop, ∀ i ∈ B n, ∀ {z : Amp} (hz : X 2 (toEnergy c z)),
      (movingOrderedWaitTaylorMassProfile c a (L n / scale i * strongFree (trialStrongPoint hz)) = 0 ∨
        newtonActivationValue d F a i (trialOrderedExteriorTaper d.windows i) z (L n) = 1) →
        f n i (trialStrongPoint hz) = g n i (trialStrongPoint hz)) :
    ∃ R ≥ (1:ℝ), ∀ N : ℕ, ∀ᶠ n in atTop, ∀ i ∈ B n,
      N ≤ i ∧ L n / scale i ∈ Icc 1 R ∧
        ∀ t, |t| ≤ T → f n i =ᶠ[𝓝 (newtonPoint (y n t))] g n i := by
  obtain ⟨R,hR,hLate⟩ := orbit_reference_live ref ha hr hL hl he
  have hScale (N : ℕ) : ∀ᶠ n in atTop, ∀ i ∈ B n, N ≤ i ∧ L n / scale i ∈ Icc 1 R := by
    filter_upwards [hLive,hLate N] with n hB hn
    exact (hn.2 _ hB 0 (abs_zero.le.trans ref.orbit.time)).2.2.2
  suffices hAll : ∀ᶠ n in atTop, ∀ i ∈ B n, ∀ t, |t| ≤ T →
      f n i =ᶠ[𝓝 (newtonPoint (y n t))] g n i by
    refine ⟨R,hR,fun N => ?_⟩
    filter_upwards [hScale N, hAll] with n hn hG i hi
    exact ⟨(hn i hi).1,(hn i hi).2,hG i hi⟩
  by_contra! hFail
  obtain ⟨φ,hφ,hBad⟩ := extraction_of_frequently_atTop
    (hFail.and_eventually (hAgree.and (hScale 0)))
  choose i hi t ht hNe using fun n => (hBad n).1
  have hTop : Tendsto i atTop atTop := tendsto_atTop.mpr fun j =>
    (hφ.tendsto_atTop.eventually (hScale j)).mono fun n hn => (hn (i n) (hi n)).1
  let s n := L (φ n) / scale (i n)
  obtain ⟨⟨s₀,t₀⟩,⟨hs₀,ht₀⟩,ψ,hψ,hLim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (s n,t n))
      (fun n => ⟨((hBad n).2.2 (i n) (hi n)).2,abs_le.mp (ht n)⟩)
  let k := φ ∘ ψ
  have hk := hφ.tendsto_atTop.comp hψ.tendsto_atTop
  have hPoint := orbit_higher_point ref (y := y ∘ k) (hk.eventually hSize)
    (fun ε hε => hk.eventually (hTrack ε hε)) (t := t ∘ ψ) (fun n => abs_le.mp (ht (ψ n)))
    ht₀ hLim.snd_nhds
  have hPositive : 0 < normAmp (q t₀) := by
    have hMass := (mul_pos (by norm_num) ref.positive).trans_le (ref.collar t₀ (abs_le.mpr ht₀)).1
    exact (show 0 ≤ normAmp (q t₀) from Real.sqrt_nonneg _).lt_of_ne fun h =>
      by rw [← h] at hMass; norm_num at hMass
  have hGerm := orbit_higher_germ d F ha (hTop.comp hψ.tendsto_atTop)
    (L := L ∘ k) (fun n => hl (k n)) (zero_lt_one.trans_le hs₀.1) hLim.fst_nhds
    (ref.orbit.smooth _ (abs_le.mpr ht₀) 2) hPositive (ref.strict _ (abs_le.mpr ht₀)) hPoint
    (f := fun n => f (k n) (i (ψ n))) (g := fun n => g (k n) (i (ψ n)))
    (fun n => (hBad (ψ n)).2.1 _ (hi (ψ n)))
  obtain ⟨n,hn⟩ := hGerm.exists
  exact hNe (ψ n) hn

end QG.Scalar.Dynamics.Einstein
