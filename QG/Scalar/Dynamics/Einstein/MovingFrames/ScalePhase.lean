import QG.Scalar.Dynamics.Einstein.MovingFrames.ScaleJet
import QG.Scalar.Dynamics.Einstein.MovingFrames.ExpansionCalculus
import QG.Scalar.Dynamics.Einstein.MovingFrames.PhaseSecond
import QG.Scalar.Dynamics.Einstein.MovingFrames.LowSmall

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel
open private cis_comp_hasDerivAt from QG.Scalar.Fields.Probes.Moments.ResponseClassical

set_option autoImplicit false

/-- The common fitted phase acts on the two columns with unit value cost
and bounded scalar derivatives along the moving signed segment. -/
theorem response_scale_cis {c : Constants} {x : Realized c}
    (e : Canonical.Background x) (a : TestsAtMarks) (s : ResponseScale)
    {p : ℕ → ℝ → ℝ} {b : ℕ → ℝ} (hJets : ResponsePhaseJets e a p b)
    (t : ℕ → ℝ) (ht : ∀ n, t n ∈ Icc (0 : ℝ) 1) :
    let A (n : ℕ) (h : ℝ) : Op x.H := cis (p n (b n * t n + h)) • 1
    ScaleJet x.F.energy s s.R 1 1 A A := by
  intro A
  obtain ⟨hSmooth, hPhase, hFirst, hSecond⟩ := hJets t ht
  let ξ (n : ℕ) := b n * t n
  let d (n : ℕ) := deriv (fun r => cis (p n r)) (ξ n)
  let y (n : ℕ) := iteratedDeriv 2 (fun r => cis (p n r)) (ξ n)
  let D := deriv (classicalResponsePhase e a) 0
  let Y := iteratedDeriv 2 (Canonical.classicalResponse e a) 0
  have hAction (n : ℕ) (h : ℝ) (v : x.H.E) : A n h v = cis (p n (ξ n + h)) • v := by
    change (cis (p n (ξ n + h)) • (1 : Op x.H)) v = _
    rw [smul_apply, one_apply_eq_self]
  have hd : ∀ᶠ n in atTop, ‖d n‖ ≤ ‖D‖ + 1 := by
    filter_upwards [hSmooth, hFirst.norm.eventually_lt_const (lt_add_one ‖D‖)] with n hn hBound
    have hDeriv := (cis_comp_hasDerivAt (hn.differentiableAt (by norm_num)).hasDerivAt).deriv
    dsimp only [d, ξ]
    rw [hDeriv, norm_mul, norm_mul, Barriers.norm_cis, Complex.norm_I, Complex.norm_real,
      one_mul, one_mul]
    exact hBound.le
  have hY : Tendsto y atTop (𝓝 Y) := response_phase_second e a hSmooth hPhase hFirst hSecond
  have hy : ∀ᶠ n in atTop, ‖y n‖ ≤ ‖Y‖ + 1 :=
    (hY.norm.eventually_lt_const (lt_add_one ‖Y‖)).mono fun _ hn => hn.le
  refine ⟨s.band.mono (fun _ hn => zero_le_one.trans hn.1), ?_, ?_⟩
  · filter_upwards [hSmooth] with n hn
    have hCis : Continuous cis := by unfold cis; fun_prop
    have hTranslation : Continuous (fun h : ℝ => ξ n + h) := by fun_prop
    have hAtPoint : ContinuousAt (p n) (ξ n + 0) := by simpa only [add_zero] using hn.continuousAt
    have hContinuous : ContinuousAt (fun h : ℝ => cis (p n (ξ n + h))) 0 :=
      hCis.continuousAt.comp (hAtPoint.comp hTranslation.continuousAt)
    have hScalar : Tendsto (fun h : ℝ => cis (p n (ξ n + h))) (𝓝[≠] 0)
        (𝓝 (cis (p n (ξ n + 0)))) :=
      hContinuous.tendsto.mono_left nhdsWithin_le_nhds
    have hStrong : ResponseStrong (A n) := by
      intro F v hF
      simpa only [hAction] using hScalar.smul hF
    exact ⟨hStrong, hStrong⟩
  · intro q u v hq
    have hValue := hq.smul (a := fun n => cis (p n (ξ n + 0))) (K := 1) zero_le_one
      (.of_forall fun n => (Barriers.norm_cis (p n (ξ n + 0))).le)
    have hDPair := hq.smul (a := d) (add_nonneg (norm_nonneg D) zero_le_one) hd
    have hYPair := hq.smul (a := y) (add_nonneg (norm_nonneg Y) zero_le_one) hy
    have hPrice₁ : q ≤ᶠ[atTop] s.R * q := by
      filter_upwards [s.band, hq.actual.1] with n hn hq₀
      exact le_mul_of_one_le_left hq₀ hn.1
    have hPrice₂ : q ≤ᶠ[atTop] s.R * (s.R * q) := by
      filter_upwards [hPrice₁, s.band, hq.actual.1] with n h₁ hn hq₀
      exact h₁.trans (le_mul_of_one_le_left (mul_nonneg (zero_le_one.trans hn.1) hq₀) hn.1)
    refine ⟨fun n => d n • u n, fun n => d n • v n, fun n => y n • u n, fun n => y n • v n,
      ?_, ?_, ?_, ?_⟩
    · simpa only [one_mul, hAction] using hValue
    · simpa only [one_mul] using hDPair.mono hPrice₁
    · simpa only [one_mul] using hYPair.mono hPrice₂
    · filter_upwards [hSmooth] with n hn
      have hExpansion : ResponseExpansion (fun h => cis (p n (ξ n + h))) (d n) (y n) :=
        response_cis_expansion hn
      simpa only [hAction] using And.intro (hExpansion.smul (u n)) (hExpansion.smul (v n))

end QG.Scalar.Fields
