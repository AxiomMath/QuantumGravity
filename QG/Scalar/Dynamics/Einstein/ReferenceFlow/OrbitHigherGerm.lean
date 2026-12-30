import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitConsistencyActivation

/-! Germ equality near moving strong points on the active mass support. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Canonical.RadialDelay
open Canonical.CellRegion (Profiles scale)
open QG.Scalar.Geometry.Dirichlet (freeSpace freeSpace_realize)
open QG.Scalar.Laboratory (newtonPoint newton_point_eq)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

/-- Agreement when the profile vanishes or the physical activation is one
gives equality on a neighbourhood of each sufficiently late moving point. -/
theorem orbit_higher_germ {c : Constants} {M : UpperMesh}
    (d : Design c M) (F : Profiles) {a : ℝ} (ha : 0 < a) {i : ℕ → ℕ}
    (hi : Tendsto i atTop atTop)
    {L : ℕ → ℝ} (hL : ∀ n, 0 < L n) {s : ℝ} (hs : 0 < s)
    (hRatio : Tendsto (fun n => L n / scale (i n)) atTop (𝓝 s))
    {u : ℕ → ↥freeSpace} {y : Amp} (hy : X 2 y) (hPos : 0 < normAmp y)
    (hSmall : xNorm 2 y < Real.sqrt (c.mass * a) / (4 * (1 + c.length ^ 2)))
    (hu : Tendsto u atTop (𝓝 (newtonPoint y)))
    {f g : ℕ → ↥freeSpace → ℝ}
    (hAgree : ∀ n {z : Amp} (hz : X 2 (toEnergy c z)),
      (movingOrderedWaitTaylorMassProfile c a (L n / scale (i n) *
        strongFree (trialStrongPoint hz)) = 0 ∨
        newtonActivationValue d F a (i n) (trialOrderedExteriorTaper d.windows (i n))
          z (L n) = 1) → f n (trialStrongPoint hz) = g n (trialStrongPoint hz)) :
    ∀ᶠ n in atTop, f n =ᶠ[𝓝 (u n)] g n := by
  by_contra hGerm
  obtain ⟨φ, hφ, hFail⟩ := extraction_of_frequently_atTop (not_eventually.mp hGerm)
  have hTop := hφ.tendsto_atTop
  let ρ (n : ℕ) := 1 / ((n : ℝ) + 1)
  have hBad (n : ℕ) : ∃ v : ↥freeSpace, dist v (u (φ n)) < ρ n ∧
      f (φ n) v ≠ g (φ n) v := by
    by_contra hNone
    apply hFail n
    refine Metric.eventually_nhds_iff.mpr ⟨ρ n, by dsimp only [ρ]; positivity, ?_⟩
    intro v hNear
    by_contra hNe
    exact hNone ⟨v, hNear, hNe⟩
  choose v hNear hNe using hBad
  have hρ : Tendsto ρ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hv : Tendsto v atTop (𝓝 (newtonPoint y)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (g := fun n => ρ n + dist (u (φ n)) (newtonPoint y))
      (fun _ => dist_nonneg)
      (fun n => (dist_triangle (v n) (u (φ n)) (newtonPoint y)).trans
        (add_le_add (hNear n).le le_rfl)) ?_
    simpa only [Function.comp_apply, zero_add] using
      hρ.add (tendsto_iff_dist_tendsto_zero.mp (hu.comp hTop))
  have hMass (n : ℕ) : movingOrderedWaitTaylorMassProfile c a
      (L (φ n) / scale (i (φ n)) * strongFree (v n)) ≠ 0 := by
    intro hZero
    obtain ⟨w, hw, hCoord⟩ := freeSpace_realize (v n).property
    have hPhysical := toEnergy_toAmp c w
    have hz : X 2 (toEnergy c (toAmp c w)) := X_ae hw hPhysical.symm
    have hPoint : trialStrongPoint hz = v n :=
      Subtype.ext ((Canonical.SmallBranch.coordinates_congr hz hw hPhysical).trans hCoord)
    rw [← hPoint] at hZero
    have hEq := hAgree (φ n) hz (Or.inl hZero)
    rw [hPoint] at hEq
    exact hNe n hEq
  have hFree := (strongFree_hasFDerivAt (newtonPoint y)).continuousAt.tendsto.comp hv
  have hSupport := isClosed_Icc.mem_of_tendsto ((hRatio.comp hTop).mul hFree)
    (.of_forall fun n => Ioo_subset_Icc_self
      (movingOrderedWaitTaylorMassProfile_support c ha (hMass n)))
  have hUpper : s * normAmp y ^ 2 ≤ 7/4 * (c.mass * a) := by
    rw [strongFree_weakNorm, newton_point_eq hy, weakNorm_physical hy] at hSupport
    exact hSupport.2
  obtain ⟨z, hz, hPoint, hAct⟩ := orbit_consistency_activation d F ha
    (b := id) tendsto_id (hi.comp hTop) (L := L ∘ φ) (fun n => hL (φ n)) hs
    (hRatio.comp hTop) hy hPos hSmall hv hMass hUpper
  obtain ⟨n, hActive, _⟩ := hAct.exists
  have hEq := hAgree (φ n) (hz n) (Or.inr hActive)
  rw [hPoint n] at hEq
  exact hNe n hEq

end QG.Scalar.Dynamics.Einstein
