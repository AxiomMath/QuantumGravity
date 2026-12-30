import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapScalar
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The real cutoff factor on three independent momenta. -/

noncomputable section

open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The three momentum variables are independent. The plane constraint
`p = k₁ + k₂` is only imposed at restriction. -/
abbrev WickShellMomenta (E : Type*) := E × E × E

def relativeEntry_wickShellSignedGap (h : ℝ) (q : WickShellMomenta E) : ℝ :=
  h * (‖q.1‖ + ‖q.2.1‖ - ‖q.2.2‖)

def relativeEntry_wickShellShellRadius (q : WickShellMomenta E) : ℝ :=
  Real.sqrt (‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2)

omit [InnerProductSpace ℝ E] in
private theorem wickShell_gap_continuous (h : ℝ) :
    Continuous (relativeEntry_wickShellSignedGap h : WickShellMomenta E → ℝ) :=
  continuous_const.mul
    ((continuous_fst.norm.add (continuous_fst.comp continuous_snd).norm).sub
      (continuous_snd.comp continuous_snd).norm)

omit [InnerProductSpace ℝ E] in
private theorem wickShell_radius_continuous :
    Continuous (relativeEntry_wickShellShellRadius : WickShellMomenta E → ℝ) := by
  unfold relativeEntry_wickShellShellRadius
  exact Real.continuous_sqrt.comp
    (((continuous_fst.norm.pow 2).add ((continuous_fst.comp continuous_snd).norm.pow 2)).add
      ((continuous_snd.comp continuous_snd).norm.pow 2))

theorem relativeEntry_wickShell_radius_smooth (q : WickShellMomenta E)
    (hq : 0 < relativeEntry_wickShellShellRadius q) :
    ContDiffAt ℝ ∞ relativeEntry_wickShellShellRadius q := by
  have hpos : ‖q.1‖^2 + ‖q.2.1‖^2 + ‖q.2.2‖^2 ≠ 0 := by
    intro h
    simp [relativeEntry_wickShellShellRadius, h] at hq
  unfold relativeEntry_wickShellShellRadius
  exact (((contDiffAt_fst.norm_sq ℝ).add ((contDiffAt_fst.comp q contDiffAt_snd).norm_sq ℝ)).add
    ((contDiffAt_snd.comp q contDiffAt_snd).norm_sq ℝ)).sqrt hpos

private theorem wickShell_gap_smooth (h : ℝ) (q : WickShellMomenta E)
    (h₁ : q.1 ≠ 0) (h₂ : q.2.1 ≠ 0) (hp : q.2.2 ≠ 0) :
    ContDiffAt ℝ ∞ (relativeEntry_wickShellSignedGap h) q := by
  unfold relativeEntry_wickShellSignedGap
  exact contDiffAt_const.mul
    (((contDiffAt_fst.norm ℝ h₁).add ((contDiffAt_fst.comp q contDiffAt_snd).norm ℝ h₂)).sub
      ((contDiffAt_snd.comp q contDiffAt_snd).norm ℝ hp))

/-- The real cutoff multiplying `i V_split`. This contains the prescribed
radial profile, the signed gap reciprocal, and all three lower-leg ramps. -/
def relativeEntry_wickShellGapCutoff (R : WickShellRamp) (ρ : ℝ → ℝ) (h ℓ r : ℝ)
    (q : WickShellMomenta E) : ℝ :=
  let v := relativeEntry_wickShellShellRadius q
  ρ (r*v) * relativeEntry_wickShellScaledGap R h ℓ v (relativeEntry_wickShellSignedGap h q) *
    (R.μ (ℓ * ‖q.1‖ / v) * R.μ (ℓ * ‖q.2.1‖ / v) * R.μ (ℓ * ‖q.2.2‖ / v))

omit [InnerProductSpace ℝ E] in
/-- The signed energy difference and positive radial factor give the same
unit-scale profile on every off-plane momentum tuple. -/
theorem relativeEntry_wickShell_cutoff_profile (R : WickShellRamp) (ρ : ℝ → ℝ)
    {h ℓ r : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (q : WickShellMomenta E)
    (hv : 0 < relativeEntry_wickShellShellRadius q) :
    relativeEntry_wickShellGapCutoff R ρ h ℓ r q =
      let v := relativeEntry_wickShellShellRadius q
      ρ (r*v) * ((ℓ/v) * relativeEntry_wickShellGapProfile R
        (ℓ * ((‖q.1‖ + ‖q.2.1‖ - ‖q.2.2‖) / v))) *
        (R.μ (ℓ * ‖q.1‖ / v) * R.μ (ℓ * ‖q.2.1‖ / v) * R.μ (ℓ * ‖q.2.2‖ / v)) := by
  simp only [relativeEntry_wickShellGapCutoff]
  rw [relativeEntry_wickShell_scaledGap_profile R hh hℓ hv]
  unfold relativeEntry_wickShellSignedGap
  have hEq : (ℓ / (h * relativeEntry_wickShellShellRadius q)) *
      (h * (‖q.1‖ + ‖q.2.1‖ - ‖q.2.2‖)) =
        ℓ * ((‖q.1‖ + ‖q.2.1‖ - ‖q.2.2‖) / relativeEntry_wickShellShellRadius q) := by
    field_simp
  rw [hEq]

omit [InnerProductSpace ℝ E] in
/-- In an open neighborhood of any rejected signed gap, the complete
real cutoff vanishes in the independent momentum variables. -/
theorem relativeEntry_wickShell_cutoff_flat (R : WickShellRamp) (ρ : ℝ → ℝ)
    {h ℓ r : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) (q : WickShellMomenta E)
    (hv : 0 < relativeEntry_wickShellShellRadius q)
    (hd : relativeEntry_wickShellSignedGap h q < h * relativeEntry_wickShellShellRadius q / ℓ) :
    relativeEntry_wickShellGapCutoff R ρ h ℓ r =ᶠ[𝓝 q] fun _ => 0 := by
  have hOpen₁ : IsOpen {p : WickShellMomenta E | 0 < relativeEntry_wickShellShellRadius p} :=
    isOpen_lt continuous_const wickShell_radius_continuous
  have hOpen₂ : IsOpen {p : WickShellMomenta E |
      relativeEntry_wickShellSignedGap h p < h * relativeEntry_wickShellShellRadius p / ℓ} :=
    isOpen_lt (wickShell_gap_continuous h)
      ((continuous_const.mul wickShell_radius_continuous).div_const ℓ)
  filter_upwards [hOpen₁.mem_nhds hv, hOpen₂.mem_nhds hd] with p hp₁ hp₂
  have h := relativeEntry_wickShell_scaledGap_flat R hh hℓ hp₁ 0 hp₂
  simpa [relativeEntry_wickShellGapCutoff] using congrArg
    (fun z => ρ (r * relativeEntry_wickShellShellRadius p) * z *
      (R.μ (ℓ * ‖p.1‖ / relativeEntry_wickShellShellRadius p) *
        R.μ (ℓ * ‖p.2.1‖ / relativeEntry_wickShellShellRadius p) *
        R.μ (ℓ * ‖p.2.2‖ / relativeEntry_wickShellShellRadius p))) h

/-- Smoothness of the entire real cutoff through the axes and the
signed-gap zero. At the origin the shell radial profile itself is flat. -/
theorem relativeEntry_wickShell_cutoff_smooth (R : WickShellRamp) {ρ : ℝ → ℝ}
    (hρ : ContDiff ℝ ∞ ρ) (hρ₀ : ∀ t ≤ 1/4, ρ t = 0)
    {h ℓ r : ℝ} (hh : 0 < h) (hℓ : 0 < ℓ) :
    ContDiff ℝ ∞ (relativeEntry_wickShellGapCutoff R ρ h ℓ r : WickShellMomenta E → ℝ) := by
  apply contDiff_iff_contDiffAt.mpr
  intro q
  by_cases hv : 0 < relativeEntry_wickShellShellRadius q
  · have hV := relativeEntry_wickShell_radius_smooth q hv
    let D : WickShellMomenta E → ℝ := relativeEntry_wickShellSignedGap h
    let v : WickShellMomenta E → ℝ := relativeEntry_wickShellShellRadius
    let A (q : WickShellMomenta E) := ℓ * ‖q.1‖ / v q
    let B (q : WickShellMomenta E) := ℓ * ‖q.2.1‖ / v q
    let C (q : WickShellMomenta E) := ℓ * ‖q.2.2‖ / v q
    have hLegZero (f : WickShellMomenta E → E) (hf : Continuous f) (hfq : f q = 0) :
        (fun p => R.μ (ℓ * ‖f p‖ / v p)) =ᶠ[𝓝 q] fun _ => 0 := by
      have hV₀ : v q ≠ 0 := hv.ne'
      have hCont : ContinuousAt (fun p => ℓ * ‖f p‖ / v p) q :=
        (continuousAt_const.mul hf.continuousAt.norm).div wickShell_radius_continuous.continuousAt hV₀
      have hAt : ℓ * ‖f q‖ / v q < 1 := by simp [hfq]
      exact (hCont.eventually (Iio_mem_nhds hAt)).mono (fun p hp => R.zero _ (mem_Iio.mp hp).le)
    by_cases h₁ : q.1 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hLegZero Prod.fst continuous_fst h₁] with p hp
      change R.μ _ = 0 at hp
      dsimp only [v] at hp
      simp [relativeEntry_wickShellGapCutoff, hp]
    by_cases h₂ : q.2.1 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hLegZero (fun p => p.2.1) (continuous_fst.comp continuous_snd) h₂] with p hp
      change R.μ _ = 0 at hp
      dsimp only [v] at hp
      simp [relativeEntry_wickShellGapCutoff, hp]
    by_cases hp : q.2.2 = 0
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hLegZero (fun p => p.2.2) (continuous_snd.comp continuous_snd) hp] with p hp
      change R.μ _ = 0 at hp
      dsimp only [v] at hp
      simp [relativeEntry_wickShellGapCutoff, hp]
    have hD := wickShell_gap_smooth h q h₁ h₂ hp
    have hR₀ : ContDiffAt ℝ ∞ (fun p => ρ (r*v p)) q :=
      hρ.contDiffAt.comp q (contDiffAt_const.mul hV)
    have hG : ContDiffAt ℝ ∞ (fun p => (ℓ/v p) * relativeEntry_wickShellGapProfile R
        ((ℓ / (h*v p)) * D p)) q :=
      (contDiffAt_const.div hV hv.ne').mul
        ((relativeEntry_wickShell_gapProfile_smooth R).contDiffAt.comp q
          ((contDiffAt_const.div (contDiffAt_const.mul hV) (mul_pos hh hv).ne').mul hD))
    have hA : ContDiffAt ℝ ∞ (R.μ ∘ A) q := R.smooth.contDiffAt.comp q
      ((contDiffAt_const.mul (contDiffAt_fst.norm ℝ h₁)).div hV hv.ne')
    have hB : ContDiffAt ℝ ∞ (R.μ ∘ B) q := R.smooth.contDiffAt.comp q
      ((contDiffAt_const.mul ((contDiffAt_fst.comp q contDiffAt_snd).norm ℝ h₂)).div hV hv.ne')
    have hC : ContDiffAt ℝ ∞ (R.μ ∘ C) q := R.smooth.contDiffAt.comp q
      ((contDiffAt_const.mul ((contDiffAt_snd.comp q contDiffAt_snd).norm ℝ hp)).div hV hv.ne')
    refine ((hR₀.mul hG).mul ((hA.mul hB).mul hC)).congr_of_eventuallyEq ?_
    have hOpen : IsOpen {p : WickShellMomenta E | 0 < v p} :=
      isOpen_lt continuous_const wickShell_radius_continuous
    filter_upwards [hOpen.mem_nhds hv] with p hp
    simp only [relativeEntry_wickShellGapCutoff]
    rw [relativeEntry_wickShell_scaledGap_profile R hh hℓ hp]
    rfl
  · have hv₀ : relativeEntry_wickShellShellRadius q = 0 :=
      le_antisymm (le_of_not_gt hv) (Real.sqrt_nonneg _)
    have hOpen : IsOpen {p : WickShellMomenta E | r * relativeEntry_wickShellShellRadius p < 1/4} :=
      isOpen_lt (continuous_const.mul wickShell_radius_continuous) continuous_const
    have hq : q ∈ {p : WickShellMomenta E | r * relativeEntry_wickShellShellRadius p < 1/4} := by
      simp [hv₀]
    refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hOpen.mem_nhds hq] with p hp
    simp [relativeEntry_wickShellGapCutoff, hρ₀ _ (show r * relativeEntry_wickShellShellRadius p < 1/4 from hp).le]

end QG.Scalar.Fields
