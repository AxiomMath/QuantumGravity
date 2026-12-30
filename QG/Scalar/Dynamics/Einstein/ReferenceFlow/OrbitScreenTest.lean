import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitShearAmplitude
import QG.Scalar.Dynamics.Einstein.ReferenceFlow.OrbitScreenCompare

/-! `sp:II:dy:fit-theorem`. Apply the physical comparison on an interior interval, where
the polarized amplitude is defined. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson QG.Scalar.Laboratory Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X x_zero)

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- The forward estimate from orbit_screen_compare on the actual
signed prefix, for every smooth comparison curve. -/
def OrbitScreenTest (c : Constants) (t : ℝ) (S : ℝ → Amp → Amp) (W : Tangent) : Prop :=
  ∀ {z D : ℝ → Amp}, (∀ q, Amplitude (toAmp c (z q))) →
    (∀ s ∈ uIcc 0 t, SmoothEnergy (z s)) →
    (∀ s ∈ uIcc 0 t, SmoothEnergy (toAmp c (z s))) →
    (∀ s ∈ uIcc 0 t, X 1 (D s)) →
    (∀ s ∈ uIcc 0 t, HasDerivAt (fun q => ampLp (toAmp c (z q)))
      (ampLp ((-1/c.hbar : ℝ) • newtonSignedLabel c (D s))) s) →
    ∀ {ε : ℝ}, 0 ≤ ε → (∀ s ∈ uIcc 0 t, xNorm 1 (D s - S s (z s)) ≤ ε) →
      normAmp (W.direct (toAmp c (z 0)) - toAmp c (z t)) ≤
        |t| * 2^2 * (|-1/c.hbar| * Real.sqrt c.hbar * ε)

theorem orbit_screen_test (c : Constants) {T t : ℝ} (ht : |t| < T)
    {s : ℕ → ℝ} (hs : Tendsto s atTop (𝓝 t))
    {z D : ℝ → Amp} (hz : ∀ q ∈ Icc (-T) T, SmoothEnergy (z q))
    (hD : ∀ q ∈ Icc (-T) T, X 2 (D q))
    (hc : ContinuousOn (coordinates 2 ∘ D) (Icc (-T) T))
    (hv : ∀ q ∈ Icc (-T) T, X 2 (vectorField (D q)) ∧
      HasDerivAt (coordinates 2 ∘ z) (coordinates 2 (vectorField (D q))) q)
    (h0 : Amplitude (toAmp c (z 0))) {S : ℕ → ℝ → Amp → Amp} {W : ℕ → Tangent}
    (hTest : ∀ᶠ n in atTop, OrbitScreenTest c (s n) (S n) (W n))
    (hResidual : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ∀ q ∈ Icc (-T) T,
      xNorm 1 (D q - S n q (z q)) ≤ ε) :
    ContinuousAt (fun q => ampLp (toAmp c (z q))) t ∧
      (∀ᶠ n in atTop, Amplitude (toAmp c (z (s n)))) ∧
      Tendsto (fun n => normAmp ((W n).direct (toAmp c (z 0)) - toAmp c (z (s n))))
        atTop (𝓝 0) := by
  have hT := (abs_nonneg t).trans_lt ht
  obtain ⟨ha,hd⟩ := orbit_shear_amplitude c hT hz hD hc hv h0
  have hInside := hs.abs.eventually_lt_const ht
  refine ⟨(hd t (abs_lt.mp ht)).continuousAt,
    hInside.mono fun n hn => (ha _ (abs_lt.mp hn)).1,?_⟩
  let w (q : ℝ) := if |q| < T then z q else z 0
  have hw (q : ℝ) (hq : q ∈ Ioo (-T) T) : w q = z q := ite_eq_left (abs_lt.mpr hq)
  have hValid (q : ℝ) : Amplitude (toAmp c (w q)) := by
    by_cases h : |q| < T
    · rw [hw q (abs_lt.mp h)]
      exact (ha q (abs_lt.mp h)).1
    · simpa only [w,ite_eq_right h] using h0
  have hZero := abs_lt.mp (show |(0:ℝ)| < T by rwa [abs_zero])
  let a := |-1/c.hbar| * Real.sqrt c.hbar
  let K := T * 2^2 * a
  have ha' : 0 ≤ a := mul_nonneg (abs_nonneg _) (Real.sqrt_nonneg _)
  have hK : 0 ≤ K := by dsimp [K]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := ε/(K+1)
  have hδ : 0 < δ := div_pos hε (by positivity)
  filter_upwards [hTest,hInside,hResidual δ hδ] with n test hn hErr
  have hI : uIcc 0 (s n) ⊆ Ioo (-T) T :=
    ordConnected_Ioo.uIcc_subset hZero (abs_lt.mp hn)
  have hJ : uIcc 0 (s n) ⊆ Icc (-T) T := hI.trans Ioo_subset_Icc_self
  have hCompare := test (z := w) (D := D) hValid
    (fun q hq => (hw q (hI hq)).symm ▸ hz q (hJ hq))
    (fun q hq => (hw q (hI hq)).symm ▸ (ha q (hI hq)).2)
    (fun q hq => (lower_X (by decide) (hD q (hJ hq))).1)
    (fun q hq => (hd q (hI hq)).congr_of_eventuallyEq (by
      filter_upwards [isOpen_Ioo.mem_nhds (hI hq)] with r hr
      rw [hw r hr])) hδ.le (fun q hq => by rw [hw q (hI hq)]; exact hErr q (hJ hq))
  rw [hw 0 hZero,hw _ (abs_lt.mp hn)] at hCompare
  rw [dist_zero_right,Real.norm_of_nonneg (show 0 ≤ normAmp _ from Real.sqrt_nonneg _)]
  refine hCompare.trans_lt ?_
  calc
    |s n| * 2^2 * (a * δ) ≤ T * 2^2 * (a * δ) := by gcongr
    _ = K * δ := by dsimp [K]; ring
    _ < (K+1) * δ := mul_lt_mul_of_pos_right (lt_add_one _) hδ
    _ = ε := mul_div_cancel₀ _ (by positivity)

end QG.Scalar.Dynamics.Einstein
