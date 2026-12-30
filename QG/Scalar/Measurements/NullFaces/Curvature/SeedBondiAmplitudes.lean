import QG.Scalar.Measurements.NullFaces.MasterFields.SeedAxisFactor
import QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes

/-! Signed primitives for the generator, angular and area shifts. -/

noncomputable section

open Set MeasureTheory QG.ScalarModel
open scoped ContDiff InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory

open private flatFaceScreen_smooth from QG.Scalar.Measurements.NullFaces.Charts.FlatFaceBondiAmplitudes

set_option autoImplicit false

theorem seedBondi_mean_radial {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {U S : Set ℝ} (hS : IsOpen S) (hconv : Convex ℝ S) (h0 : 0 ∈ S)
    {k : ℕ} {f : FlatFaceRayPoint → E} (hf : ContinuousOn f (seedAxis_region U S))
    {u r : ℝ} {n : Space3} (hu : u ∈ U) (hr : r ∈ S) :
    HasDerivAt (fun s => s^(k+1) • flatFaceRayMean k f ((u,s),n))
      (r^k • f ((u,r),n)) r := by
  let g (s : ℝ) := s^k • f ((u,s),n)
  have hg : ContinuousOn g S :=
    (continuousOn_id.pow k).smul (hf.comp
      ((continuous_const.prodMk continuous_id).prodMk continuous_const).continuousOn
      (fun _ hs => ⟨⟨hu,hs⟩,mem_univ _⟩))
  have hsub : uIcc 0 r ⊆ S := hconv.ordConnected.uIcc_subset h0 hr
  have h := intervalIntegral.integral_hasDerivAt_right ((hg.mono hsub).intervalIntegrable)
    (hg.stronglyMeasurableAtFilter hS r hr) (hg.continuousAt (hS.mem_nhds hr))
  exact h.congr_of_eventuallyEq (.of_forall fun s => flatFaceRayMean_eq_integral k f u s n)

private theorem seedBondi_angularD_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S) {m : ℕ} {f : FlatFaceRayPoint → E}
    (hf : ContDiffOn ℝ (m+1 : ℕ) f (seedAxis_region U S)) (i : Axis) :
    ContDiffOn ℝ m (fun p => flatFaceAngularD f p i) (seedAxis_region U S) :=
  (hf.fderiv_of_isOpen (seedAxis_region_open hU hS) (by norm_cast)).clm_apply
    (contDiffOn_const.prodMk ((flatFaceScreen_smooth (axis i)).comp contDiff_snd).contDiffOn)

def seedBondiAlpha (rr k : FlatFaceRayPoint → ℝ) : FlatFaceRayPoint → ℝ :=
  flatFaceRayMean 2 fun p => rr p / (2 * k p)

def seedBondiAngularForce (rr k : FlatFaceRayPoint → ℝ)
    (rA : FlatFaceRayPoint → Space3) (p : FlatFaceRayPoint) : Space3 :=
  WithLp.toLp 2 fun i => k p * flatFaceAngularD (seedBondiAlpha rr k) p i - rA p i

def seedBondiAngular (rr k : FlatFaceRayPoint → ℝ)
    (rA : FlatFaceRayPoint → Space3) : FlatFaceRayPoint → Space3 :=
  flatFaceRayMean 1 (seedBondiAngularForce rr k rA)

def seedBondiBeta (rr k trace : FlatFaceRayPoint → ℝ)
    (rA : FlatFaceRayPoint → Space3) (p : FlatFaceRayPoint) : ℝ :=
  -(trace p + 2 * flatFaceRayDivergence (seedBondiAngular rr k rA) p) / 4

theorem seedBondiAlpha_smooth {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hconv : Convex ℝ S) (h0 : 0 ∈ S) {rr k : FlatFaceRayPoint → ℝ} {m : ℕ}
    (hrr : ContDiffOn ℝ m rr (seedAxis_region U S))
    (hk : ContDiffOn ℝ m k (seedAxis_region U S))
    (hk₀ : ∀ p ∈ seedAxis_region U S, k p ≠ 0) :
    ContDiffOn ℝ m (seedBondiAlpha rr k) (seedAxis_region U S) :=
  seedAxis_mean_smooth hU hS hconv h0
    (hrr.div (contDiffOn_const.mul hk) (fun p hp => mul_ne_zero (by norm_num) (hk₀ p hp)))

theorem seedBondiAngularForce_smooth {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hconv : Convex ℝ S) (h0 : 0 ∈ S) {rr k : FlatFaceRayPoint → ℝ}
    {rA : FlatFaceRayPoint → Space3} {m : ℕ}
    (hrr : ContDiffOn ℝ (m+1 : ℕ) rr (seedAxis_region U S))
    (hk : ContDiffOn ℝ (m+1 : ℕ) k (seedAxis_region U S))
    (hk₀ : ∀ p ∈ seedAxis_region U S, k p ≠ 0)
    (hrA : ContDiffOn ℝ m rA (seedAxis_region U S)) :
    ContDiffOn ℝ m (seedBondiAngularForce rr k rA) (seedAxis_region U S) := by
  apply (contDiffOn_piLp 2).mpr
  intro i
  exact ((hk.of_le (by norm_cast; omega)).mul
    (seedBondi_angularD_smooth hU hS (seedBondiAlpha_smooth hU hS hconv h0 hrr hk hk₀) i)).sub
    ((contDiffOn_piLp 2).mp hrA i)

theorem seedBondiAngular_smooth {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hconv : Convex ℝ S) (h0 : 0 ∈ S) {rr k : FlatFaceRayPoint → ℝ}
    {rA : FlatFaceRayPoint → Space3} {m : ℕ}
    (hrr : ContDiffOn ℝ (m+1 : ℕ) rr (seedAxis_region U S))
    (hk : ContDiffOn ℝ (m+1 : ℕ) k (seedAxis_region U S))
    (hk₀ : ∀ p ∈ seedAxis_region U S, k p ≠ 0)
    (hrA : ContDiffOn ℝ m rA (seedAxis_region U S)) :
    ContDiffOn ℝ m (seedBondiAngular rr k rA) (seedAxis_region U S) :=
  seedAxis_mean_smooth hU hS hconv h0
    (seedBondiAngularForce_smooth hU hS hconv h0 hrr hk hk₀ hrA)

theorem seedBondiBeta_smooth {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hconv : Convex ℝ S) (h0 : 0 ∈ S) {rr k trace : FlatFaceRayPoint → ℝ}
    {rA : FlatFaceRayPoint → Space3} {m : ℕ}
    (hrr : ContDiffOn ℝ (m+2 : ℕ) rr (seedAxis_region U S))
    (hk : ContDiffOn ℝ (m+2 : ℕ) k (seedAxis_region U S))
    (hk₀ : ∀ p ∈ seedAxis_region U S, k p ≠ 0)
    (hrA : ContDiffOn ℝ (m+1 : ℕ) rA (seedAxis_region U S))
    (ht : ContDiffOn ℝ m trace (seedAxis_region U S)) :
    ContDiffOn ℝ m (seedBondiBeta rr k trace rA) (seedAxis_region U S) := by
  have hy := seedBondiAngular_smooth hU hS hconv h0 (m := m+1) hrr hk hk₀ hrA
  have hd : ContDiffOn ℝ m (flatFaceRayDivergence (seedBondiAngular rr k rA))
      (seedAxis_region U S) :=
    ContDiffOn.sum fun i _ => ((flatFaceScreen_smooth (axis i)).comp contDiff_snd).contDiffOn.inner ℝ
      (seedBondi_angularD_smooth hU hS hy i)
  exact (ht.add (contDiffOn_const.mul hd)).neg.div_const 4

/-- The normalized curved generator and screen shifts differentiate on the
same signed radius at fixed cone label and angle. -/
theorem seedBondi_amplitudes_radial {U S : Set ℝ} (hU : IsOpen U) (hS : IsOpen S)
    (hconv : Convex ℝ S) (h0 : 0 ∈ S) {rr k : FlatFaceRayPoint → ℝ}
    {rA : FlatFaceRayPoint → Space3}
    (hrr : ContDiffOn ℝ 1 rr (seedAxis_region U S))
    (hk : ContDiffOn ℝ 1 k (seedAxis_region U S))
    (hk₀ : ∀ p ∈ seedAxis_region U S, k p ≠ 0)
    (hrA : ContinuousOn rA (seedAxis_region U S))
    {u r : ℝ} {n : Space3} (hu : u ∈ U) (hr : r ∈ S) :
    let p := ((u,r),n)
    HasDerivAt (fun s => s^3 * seedBondiAlpha rr k ((u,s),n))
      (r^2 * (rr p / (2 * k p))) r ∧
    HasDerivAt (fun s => s^2 • seedBondiAngular rr k rA ((u,s),n))
      (r • seedBondiAngularForce rr k rA p) r := by
  intro p
  have hrr' : ContinuousOn (fun p => rr p / (2 * k p)) (seedAxis_region U S) :=
    hrr.continuousOn.div (continuousOn_const.mul hk.continuousOn)
      (fun p hp => mul_ne_zero (by norm_num : (2:ℝ) ≠ 0) (hk₀ p hp))
  refine ⟨?_,?_⟩
  · simpa only [seedBondiAlpha, smul_eq_mul, Nat.reduceAdd] using
      seedBondi_mean_radial (k := 2) hS hconv h0 hrr' hu hr (n := n)
  · simpa only [seedBondiAngular, pow_one] using
      seedBondi_mean_radial (k := 1) hS hconv h0
        (seedBondiAngularForce_smooth (m := 0) hU hS hconv h0 hrr hk hk₀ (contDiffOn_zero.mpr hrA)).continuousOn
        hu hr (n := n)

end QG.Scalar.Laboratory
