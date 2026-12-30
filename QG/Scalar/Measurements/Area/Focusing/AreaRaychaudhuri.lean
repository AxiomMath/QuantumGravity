import QG.Canonical.Faces
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The integrated Raychaudhuri equation on the original affine ray. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null
open scoped Topology

namespace QG.Scalar.Laboratory

/-- Exact Volterra identity for the affine radius. The differentiated
combination has no endpoint derivative requirement at the observer. -/
theorem raychaudhuri_integral {R V P : ℝ → ℝ} {b G : ℝ} (hb : 0 ≤ b)
    (hR₀ : R 0 = 0) (hV₀ : V 0 = 1)
    (hR : ContinuousOn R (Icc 0 b)) (hV : ContinuousOn V (Icc 0 b))
    (hR' : ∀ t ∈ Ioo 0 b, HasDerivAt R (V t) t)
    (hV' : ∀ t ∈ Ioo 0 b, HasDerivAt V (-4 * Real.pi * G * R t * P t) t)
    (hP : IntervalIntegrable (fun t => (b-t) * R t * P t) volume 0 b) :
    R b = b - 4 * Real.pi * G * (∫ t in (0 : ℝ)..b, (b-t) * R t * P t) := by
  have hCont : ContinuousOn (fun t => R t + (b-t) * V t) (Icc 0 b) :=
    hR.add ((continuousOn_const.sub continuousOn_id).mul hV)
  have hDeriv (t : ℝ) (ht : t ∈ Ioo 0 b) :
      HasDerivAt (fun s => R s + (b-s) * V s) ((-4 * Real.pi * G) * ((b-t) * R t * P t)) t := by
    have hWeight := (hasDerivAt_id' t).const_sub b
    refine ((hR' t ht).add (hWeight.mul (hV' t ht))).congr_deriv ?_
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hb hCont hDeriv
    (hP.const_mul (-4 * Real.pi * G))
  rw [intervalIntegral.integral_const_mul] at h
  simp only [sub_self, zero_mul, add_zero, hR₀, sub_zero, hV₀, mul_one, zero_add] at h
  linarith

/-- Apply the same integral identity with the endpoint slope interpreted
as a derivative within the closed affine segment. -/
theorem raychaudhuri_integral_of_contDiffOn {R P : ℝ → ℝ} {b G : ℝ} (hb : 0 < b)
    (hR : ContDiffOn ℝ 2 R (Icc 0 b)) (hR₀ : R 0 = 0)
    (hV₀ : HasDerivWithinAt R 1 (Icc 0 b) 0)
    (hEq : ∀ t ∈ Ioo 0 b, iteratedDeriv 2 R t = -4 * Real.pi * G * R t * P t)
    (hP : IntervalIntegrable (fun t => (b-t) * R t * P t) volume 0 b) :
    R b = b - 4 * Real.pi * G * (∫ t in (0 : ℝ)..b, (b-t) * R t * P t) := by
  let V := derivWithin R (Icc 0 b)
  have hU : UniqueDiffOn ℝ (Icc 0 b) := uniqueDiffOn_Icc hb
  have hV₀' : V 0 = 1 := hV₀.derivWithin (hU 0 ⟨le_rfl, hb.le⟩)
  have hR' (t : ℝ) (ht : t ∈ Ioo 0 b) : HasDerivAt R (V t) t := by
    have hDiff := (hR.differentiableOn (by norm_num) t (Ioo_subset_Icc_self ht))
    exact hDiff.hasDerivWithinAt.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hV' (t : ℝ) (ht : t ∈ Ioo 0 b) :
      HasDerivAt V (-4 * Real.pi * G * R t * P t) t := by
    have hSmooth : ContDiffOn ℝ 1 V (Icc 0 b) := hR.derivWithin hU (by norm_num)
    have hDiff := (hSmooth.differentiableOn (by norm_num) t
      (Ioo_subset_Icc_self ht)).differentiableAt (Icc_mem_nhds ht.1 ht.2)
    have hVeq : V =ᶠ[𝓝 t] deriv R := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
      exact derivWithin_of_mem_nhds (Icc_mem_nhds hs.1 hs.2)
    have hEq' : deriv V t = -4 * Real.pi * G * R t * P t := by
      rw [hVeq.deriv_eq, ← hEq t ht]
      simp [iteratedDeriv_succ]
    exact hEq' ▸ hDiff.hasDerivAt
  exact raychaudhuri_integral hb.le hR₀ hV₀' hR.continuousOn
    (hR.continuousOn_derivWithin hU (by norm_num)) hR' hV' hP

/-- The stress density of the original cone equation on the given ray and
its determinant-normalized angular metric. -/
def rayFocusingDensity (c : Constants) (g : Metric4) (φ : Function4)
    (U : Rays) (n : Space3) (t : ℝ) : ℝ :=
  let C := shape g U n
  (deriv (φ ∘ U n) t)^2 + ((C t)⁻¹ * deriv C t * (C t)⁻¹ * deriv C t).trace /
    c.kappa^2

/-- Use the given nonlinear ray, metric and scalar field from the cone
condition. The only extra radial inputs concern regularity up to the tip. -/
theorem cone_radius_raychaudhuri_integral {c : Constants} {g : Metric4} {φ : Function4}
    {tip : Four} {b : ℝ} {U : Rays} {n : Space3} (hb : 0 < b) (hn : ‖n‖ = 1)
    (hCone : coneCondition c g φ tip b U) :
    let R := fun t => Real.sqrt (radiusSq g U t n)
    let P := rayFocusingDensity c g φ U n
    ContDiffOn ℝ 2 R (Icc 0 b) → R 0 = 0 → HasDerivWithinAt R 1 (Icc 0 b) 0 →
    IntervalIntegrable (fun t => (b-t) * R t * P t) volume 0 b →
      R b = b - 4 * Real.pi * c.G * (∫ t in (0 : ℝ)..b, (b-t) * R t * P t) := by
  intro R P hR hR₀ hR₀' hInt
  obtain ⟨_, _, _, _, hRays⟩ := hCone
  refine raychaudhuri_integral_of_contDiffOn hb hR hR₀ hR₀' (fun t ht => ?_) hInt
  exact ((hRays n hn).2.2.2 t ⟨ht.1, ht.2.le⟩).2

/-- The actual `WeakBundle` already gives the tip data and Raychaudhuri
equation on the same signed rays. Transfer the radial integral using only
the displayed divided-radius regularity and weighted integrability. -/
theorem weakBundle_radius_raychaudhuri_integral {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {H : Harmonics} {I : Band} {Y : Profile}
    {f : Amp} {U : ℝ → Rays} (hBundle : QG.Canonical.Null.WeakBundle e H I Y f U) :
    let y := toEnergy c f
    let g := fun a : ℝ => metricPath c e.lift (e.flow (a • y))
    let φ := fun a : ℝ => scalarPath (e.flow (a • y))
    let R := fun a (n : Angle) t => Real.sqrt (radiusSq (g a) (U a) t n.val)
    let P := fun a (n : Angle) t => rayFocusingDensity c (g a) (φ a) (U a) n.val t
    (∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle, ContDiffOn ℝ 2 (R a n) (Icc 0 I.B) ∧
      IntervalIntegrable (fun t => (I.B-t) * R a n t * P a n t) volume 0 I.B) →
    ∀ᶠ a in 𝓝 (0 : ℝ), ∀ n : Angle,
      R a n I.B = I.B - 4 * Real.pi * c.G *
        (∫ t in (0 : ℝ)..I.B, (I.B-t) * R a n t * P a n t) := by
  intro y g φ R P hReg
  have hb : 0 < I.B := by unfold Band.B; linarith [I.inside.1, I.inside.2]
  obtain ⟨_, hSky, hBundle⟩ := hBundle
  obtain ⟨E, _, screen, hSky⟩ := hSky
  obtain ⟨ε, hε, _, hSky⟩ := hSky I.B hb
  have hNear : ∀ᶠ a in 𝓝 (0 : ℝ), a ∈ Ioo (-ε) ε :=
    isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hε, hε⟩
  filter_upwards [hNear, (hBundle I.B hb).1, hReg] with a ha hCone hReg
  intro n
  have hn : ‖n.val‖ = 1 := by simp
  have hTip := ((hSky a ha).2.2 n.val hn).2.2
  exact cone_radius_raychaudhuri_integral hb hn hCone.2 (hReg n).1 hTip.1 hTip.2.1 (hReg n).2

end QG.Scalar.Laboratory
