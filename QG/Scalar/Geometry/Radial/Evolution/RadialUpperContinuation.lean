import QG.Scalar.Geometry.Radial.Regularity.RadialHighAffinePath
import QG.Scalar.Geometry.Radial.Evolution.RadialTaperedFlow
import QG.Scalar.Geometry.Radial.Evolution.RadialBandTaper

/-! Consistency of the upper-only tapered approximation in the signed interval. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification

private theorem upperTaper_zero (n : ℕ) (k : Space3)
    (hk : k ∉ ball (0 : Space3) ((2*(n+1) : ℕ) : ℝ)) :
    radialUpperTaper (n+1) k = 0 := by
  apply radialUpperTaper_zero (by positivity : 0 < (n : ℝ)+1)
  push_cast at hk
  exact le_of_not_gt (fun h => hk (mem_ball_zero_iff.mpr h))

/-- The regularizers retain the lower frequencies and turn off past twice n+1. -/
def radialUpperRegularizer (n : ℕ) : RadialHighRegularizer :=
  radialHighRegularizerOfSymbol (2*(n+1)) (radialUpperTaper (n+1))
    (radialUpperTaper_smooth _).continuous.measurable (radialUpperTaper_mem _) (upperTaper_zero n)

theorem radialUpperRegularizer_amp (n : ℕ) (x : Amp) :
    (radialUpperRegularizer n).amp x = weightedAmp x (radialUpperTaper (n+1)) :=
  radialHighRegularizerOfSymbol_amp _ _ _ _ _ _

private theorem upperRegularizer_tail (n : ℕ) {m : ℕ} {x : Amp} (hx : X (m+1) x) :
    ‖(radialUpperRegularizer n).phase (coordinates m x) - coordinates m x‖ ≤
      (2 * ((n : ℝ)+1)⁻¹) * ‖coordinates (m+1) x‖ := by
  apply radial_taper_high_tail _ _ _ _ _ _ _ hx
  intro k hk
  exact radialUpperTaper_one (by positivity) (by linarith [mem_ball_zero_iff.mp hk])

/-- The combined input and output taper defect loses two orders and is
uniformly one inverse cutoff radius on every bounded higher-order family. -/
theorem radial_upper_generator_defect {L : Amp → Amp} (B : ℕ → Phase →L[ℝ] Phase)
    (hL : ∀ y, SmoothEnergy y → SmoothEnergy (L y) ∧
      ∀ m, B m (coordinates (m+1) y) = coordinates m (L y))
    (n m : ℕ) {y : Amp} (hy : SmoothEnergy y) :
    let P := radialUpperRegularizer n
    ‖coordinates m (P.amp (L (P.amp y))) - coordinates m (L y)‖ ≤
      (2 * ((n : ℝ)+1)⁻¹) * ((‖B m‖ + ‖B (m+1)‖) * ‖coordinates (m+2) y‖) := by
  intro P
  let r : ℝ := 2 * ((n : ℝ)+1)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hP := (P.supported (hy 0)).1
  have hLy := hL y hy
  have hLP := hL (P.amp y) hP
  rw [← P.read (hLP.1 m), ← hLP.2 m, ← hLy.2 m, ← P.read (hy (m+1))]
  let v := coordinates (m+1) y
  change ‖P.phase (B m (P.phase v)) - B m v‖ ≤ _
  have h₁ : ‖P.phase (B m (P.phase v - v))‖ ≤
      ‖B m‖ * (r * ‖coordinates (m+2) y‖) := by
    calc
      _ ≤ ‖B m (P.phase v - v)‖ := by
        simpa only [one_mul] using P.phase.le_of_opNorm_le P.opNorm (B m (P.phase v - v))
      _ ≤ ‖B m‖ * ‖P.phase v - v‖ := (B m).le_opNorm _
      _ ≤ _ := mul_le_mul_of_nonneg_left (upperRegularizer_tail n (hy (m+2))) (norm_nonneg _)
  have h₂ : ‖P.phase (B m v) - B m v‖ ≤ r * (‖B (m+1)‖ * ‖coordinates (m+2) y‖) := by
    change ‖P.phase (B m (coordinates (m+1) y)) - B m (coordinates (m+1) y)‖ ≤ _
    rw [hLy.2 m]
    refine (upperRegularizer_tail n (hLy.1 (m+1))).trans (mul_le_mul_of_nonneg_left ?_ hr)
    rw [← hLy.2 (m+1)]
    exact (B (m+1)).le_opNorm _
  calc
    _ = ‖P.phase (B m (P.phase v - v)) + (P.phase (B m v) - B m v)‖ := by
      simp only [map_sub]
      congr 1
      abel
    _ ≤ _ := (norm_add_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by change _ = r * _; ring))

/-- A uniform higher energy estimate for the literal upper-only op
supplies the abstract signed uncut phase path. The selected generator is
read here on the same enlarged signed slab before and after tapering. -/
theorem radial_signed_path_of_upper_tapers_at_order (q : ℕ)
    {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H-1) (H+1), ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H-1) (H+1), ‖B m s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B q s p) (Icc (-H-1) (H+1)))
    {x : Amp} (hx : Annular x)
    (hEnergy : ∀ m, ∃ K : ℝ, ∀ (n : ℕ) (u : ℝ → Amp),
      u 0 =ᵐ[volume] (radialUpperRegularizer n).amp (toEnergy ScalarModel.BH.units x) →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-H) H, ∀ m,
        HasDerivAt (fun r => coordinates m (u r))
          (coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-H) H, xNorm m (u s) ≤ K) :
    ∃ w : ℝ → Amp, ∃ F : ℕ → ℝ → Phase, w 0 =ᵐ[volume] x ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy ScalarModel.BH.units (w r))) (F m s) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy ScalarModel.BH.units (w s)) (F 6 s) := by
  let y := toEnergy ScalarModel.BH.units x
  have hy : SmoothEnergy y := annular_toEnergy_smooth hx
  have hH : 0 ≤ H := hT.trans hTH.le
  have hSub : Icc (-H) H ⊆ Icc (-H-1) (H+1) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨C,hC,hC₀⟩ := hB q
  have hODE (n : ℕ) := radial_tapered_flow_at_order q (B q) hH hC hBc hC₀
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1 q⟩) (radialUpperRegularizer n) (hy 0)
  choose u hInitial hSmooth hDiff using hODE
  let V (n m : ℕ) (s : ℝ) :=
    coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u n s))))
  have hUniform (m : ℕ) : ∃ K : ℝ, ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K := by
    obtain ⟨K,hK⟩ := hEnergy m
    exact ⟨K,fun n => hK n (u n) (hInitial n) (fun s => (hSmooth n s).1) (hDiff n)⟩
  refine radial_signed_path_of_regularized_affine_generator A d hT hTH B
    (fun s hs z hz => hL s (hSub hs) z hz)
    (fun m => ?_) hx u V ?_ (fun n s => (hSmooth n s).1) hDiff hUniform (fun m => ?_)
  · obtain ⟨K,hK,hKm⟩ := hB m
    exact ⟨K,hK,fun s hs => hKm s (hSub hs)⟩
  · let N := Real.sqrt (Fintype.card Component : ℝ)
    refine ⟨N * ‖coordinates 7 y‖,by dsimp [N]; positivity,fun n => ?_⟩
    let P := radialUpperRegularizer n
    have hX := (P.supported (hy 0)).1
    rw [QG.Scalar.Geometry.xNorm_eq_of_ae 6 ((hInitial n).sub EventuallyEq.rfl)]
    calc
      _ ≤ N * ‖coordinates 6 (P.amp y - y)‖ := xNorm_le_coordinates (x_sub (hX 6) (hy 6))
      _ ≤ _ := by
        rw [coordinates_sub (hX 6) (hy 6),← P.read (hy 6)]
        exact (mul_le_mul_of_nonneg_left (upperRegularizer_tail n (hy 7)) (by dsimp [N]; positivity)).trans_eq (by ring)
  · obtain ⟨K₀,hK₀,hB₀⟩ := hB m
    obtain ⟨K₁,hK₁,hB₁⟩ := hB (m+1)
    obtain ⟨K,hK⟩ := hUniform (m+2)
    refine ⟨(K₀+K₁) * max 0 K,by positivity,fun n s hs => ?_⟩
    refine (radial_upper_generator_defect (fun j => B j s)
      (fun z hz => ⟨(hL s (hSub hs) z hz).1,(hL s (hSub hs) z hz).2.1⟩) n m
      ((hSmooth n s).1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (add_le_add (hB₀ s (hSub hs)) (hB₁ s (hSub hs)))
      ((coordinates_norm_le_xNorm ((hSmooth n s).1 (m+2))).trans ((hK n s hs).trans (le_max_right _ _)))
      (norm_nonneg _) (add_nonneg hK₀ hK₁)

/-- Order-zero time continuity also supplies the signed upper-taper limit. -/
theorem radial_signed_path_of_upper_tapers
    {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H-1) (H+1), ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H-1) (H+1), ‖B m s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B 0 s p) (Icc (-H-1) (H+1)))
    {x : Amp} (hx : Annular x)
    (hEnergy : ∀ m, ∃ K : ℝ, ∀ (n : ℕ) (u : ℝ → Amp),
      u 0 =ᵐ[volume] (radialUpperRegularizer n).amp (toEnergy ScalarModel.BH.units x) →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-H) H, ∀ m,
        HasDerivAt (fun r => coordinates m (u r))
          (coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-H) H, xNorm m (u s) ≤ K) :
    ∃ w : ℝ → Amp, ∃ F : ℕ → ℝ → Phase, w 0 =ᵐ[volume] x ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy ScalarModel.BH.units (w r))) (F m s) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy ScalarModel.BH.units (w s)) (F 6 s) :=
  radial_signed_path_of_upper_tapers_at_order 0 A d hT hTH B hL hB hBc hx hEnergy

end QG.Scalar.Geometry.Dirichlet
