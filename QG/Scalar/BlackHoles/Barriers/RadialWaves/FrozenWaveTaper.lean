import QG.Scalar.BlackHoles.Barriers.RadialWaves.FrozenWave
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Spatially tapered Schwarzschild multiplets with a closed aperture. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open scoped Topology

namespace QG.Scalar.Barriers

def taperFade (D F : ℝ) : ℝ :=
  1 - Real.smoothTransition ((4 + D * (F - 1)) * (3 / 4))

theorem taperFade_bounds (D F : ℝ) : taperFade D F ∈ Icc 0 1 :=
  ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    sub_le_self _ (Real.smoothTransition.nonneg _)⟩

theorem taperFade_spec {D : ℝ} (hD : 0 < D) :
    (∀ n : ℕ, ContDiff ℝ n (taperFade D)) ∧ Antitone (taperFade D) ∧
    (∀ x ∈ Ioc (0 : ℝ) (D / 2), taperFade D (1-2/x) = 1) ∧
    ∀ x ≥ 3 * D / 4, taperFade D (1-2/x) = 0 := by
  refine ⟨fun n => ?_, ?_, ?_, ?_⟩
  · unfold taperFade
    exact contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))
  · intro a b hab
    unfold taperFade
    have harg : (4 + D * (a - 1)) * (3 / 4) ≤ (4 + D * (b - 1)) * (3 / 4) :=
      mul_le_mul_of_nonneg_right
        (add_le_add_right (mul_le_mul_of_nonneg_left (sub_le_sub_right hab 1) hD.le) 4)
        (by norm_num)
    exact sub_le_sub_left (Real.smoothTransition.monotone harg) 1
  · intro x hx
    have hquot : 4 ≤ 2 * D / x := (le_div_iff₀ hx.1).mpr (by linarith [hx.2])
    have he : 4 + D * (1 - 2 / x - 1) = 4 - 2 * D / x := by ring
    rw [taperFade, he, Real.smoothTransition.zero_of_nonpos (by linarith), sub_zero]
  · intro x hx
    have hx0 : 0 < x := (show 0 < 3 * D / 4 by positivity).trans_le hx
    have hquot : 2 * D / x ≤ 8 / 3 := (div_le_iff₀ hx0).mpr (by linarith)
    have he : 4 + D * (1 - 2 / x - 1) = 4 - 2 * D / x := by ring
    rw [taperFade, he, Real.smoothTransition.one_of_one_le (by linarith), sub_self]

private theorem taperedV_continuous {ζ : ℝ → ℝ} (hζ : Continuous ζ) {i : Multiplet}
    (hi : validMode i.1 i.2) : Continuous (taperedV ζ i) := by
  have hF : Continuous (fun x : ℝ => 1 - 2 / radius x) :=
    continuous_const.sub (continuous_const.div continuous_radius (fun x => by linarith [radius_gt x]))
  exact (hζ.comp hF).mul (continuous_radialV i.1 i.2 hi)

private theorem taperedV_integrable {ζ : ℝ → ℝ} (hζ : Continuous ζ) (hζb : ∀ F, ζ F ∈ Icc 0 1)
    {i : Multiplet} (hi : validMode i.1 i.2) : Integrable (taperedV ζ i) := by
  refine (integrable_radialV i.1 i.2 hi).norm.mono' (taperedV_continuous hζ hi).aestronglyMeasurable ?_
  exact Eventually.of_forall fun x => by
    obtain ⟨h₀, h₁⟩ := hζb (1 - 2 / radius x)
    change ‖ζ (1 - 2 / radius x) * untaperedV i x‖ ≤ ‖untaperedV i x‖
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact mul_le_of_le_one_left (norm_nonneg _) h₁

/-- The given finite multiplets with the frozen Volterra coefficients and
the aperture closed. -/
def frozenTaper (L : Finset Multiplet) (hL : ∀ i ∈ L, validMode i.1 i.2)
    {D : ℝ} (hD : 12 < D) : Taper where
  D := D
  collar := 7 / 4
  limits := ⟨hD, by norm_num⟩
  list := L
  valid := hL
  ζ := taperFade D
  fade := taperFade_spec (by linarith)
  σ := fun _ => 0
  cosPort := fun _ => 1
  angle := fun _ => 0
  opening := by
    refine ⟨fun _ => ⟨contDiff_const, contDiff_const⟩, HasCompactSupport.zero, fun _ => rfl, fun _ => rfl,
      fun _ => by norm_num, Eventually.of_forall (fun _ => rfl), fun _ => ?_⟩
    exact ⟨⟨le_rfl, by positivity⟩, fun _ => rfl⟩
  χ := fun i k => frozenWave (taperedV (taperFade D) i) k
  A := fun i k => (frozenExit (taperedV (taperFade D) i) k).1
  B := fun i k => (frozenExit (taperedV (taperFade D) i) k).2
  jost := by
    intro i hi k hk
    have hD₀ : 0 < D := by linarith
    have hζ := ((taperFade_spec hD₀).1 0).continuous
    have hV := taperedV_continuous hζ (hL i hi)
    have hInt := taperedV_integrable hζ (taperFade_bounds D) (hL i hi)
    obtain ⟨hC, hEq, hIn, hOut, hFlux⟩ := frozenWave_spec hk hV hInt
    refine ⟨hC, ?_, hIn, hOut, hFlux⟩
    intro t ht
    simpa only [taperedV, untaperedV, radius_tortoise ht, Complex.ofReal_mul, mul_assoc]
      using hEq (tortoise t)

theorem taper_exists (L : Finset Multiplet) (hL : ∀ i ∈ L, validMode i.1 i.2)
    {D : ℝ} (hD : 12 < D) : ∃ d : Taper, d.list = L ∧ d.D = D :=
  ⟨frozenTaper L hL hD, rfl, rfl⟩

end QG.Scalar.Barriers
