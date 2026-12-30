import QG.Scalar.Geometry.Radial.Evolution.RadialUpperContinuation
import QG.Scalar.Geometry.Radial.Regularity.RadialControlledAffinePath

/-! Consistency of the upper-only tapered approximation in the signed interval. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Canonical QG.Canonical.BH.RegularFlow

set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 4096

open private annular_toEnergy_smooth from QG.Scalar.Geometry.Radial.Evolution.RadialInverseIdentification
open private upperRegularizer_tail from QG.Scalar.Geometry.Radial.Evolution.RadialUpperContinuation

/-- The combined input and output taper defect loses two orders and is
uniformly one inverse cutoff radius on every bounded higher-order family. -/
theorem radial_upper_generator_defect_at_order {L : Amp → Amp} (B : ℕ → Phase →L[ℝ] Phase)
    (n m : ℕ)
    (hL : ∀ y, SmoothEnergy y → SmoothEnergy (L y) ∧
      ∀ j, m ≤ j → B j (coordinates (j+1) y) = coordinates j (L y))
    {y : Amp} (hy : SmoothEnergy y) :
    let P := radialUpperRegularizer n
    ‖coordinates m (P.amp (L (P.amp y))) - coordinates m (L y)‖ ≤
      (2 * ((n : ℝ)+1)⁻¹) * ((‖B m‖ + ‖B (m+1)‖) * ‖coordinates (m+2) y‖) := by
  intro P
  let r : ℝ := 2 * ((n : ℝ)+1)⁻¹
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hP := (P.supported (hy 0)).1
  have hLy := hL y hy
  have hLP := hL (P.amp y) hP
  rw [← P.read (hLP.1 m), ← hLP.2 m le_rfl, ← hLy.2 m le_rfl, ← P.read (hy (m+1))]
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
    rw [hLy.2 m le_rfl]
    refine (upperRegularizer_tail n (hLy.1 (m+1))).trans (mul_le_mul_of_nonneg_left ?_ hr)
    rw [← hLy.2 (m+1) (Nat.le_succ m)]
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
theorem radial_smooth_path_of_controlled_upper_tapers
    {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H-1) (H+1), ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, 6 ≤ m → B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H-1) (H+1), ‖B m s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B 6 s p) (Icc (-H-1) (H+1)))
    {x : Amp} (hx : SmoothEnergy (toEnergy ScalarModel.BH.units x))
    {K : ℕ → ℝ}
    (hEnergy : ∀ m, 6 ≤ m → ∀ (n : ℕ) (u : ℝ → Amp),
      u 0 =ᵐ[volume] (radialUpperRegularizer n).amp (toEnergy ScalarModel.BH.units x) →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-H) H, ∀ m,
        HasDerivAt (fun r => coordinates m (u r))
          (coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-H) H, xNorm m (u s) ≤ K m) :
    ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        ∀ m, xNorm m (toEnergy ScalarModel.BH.units (w s)) ≤ K (max m 6)) ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy ScalarModel.BH.units (w r)))
          (coordinates m (L s (toEnergy ScalarModel.BH.units (w s)))) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy ScalarModel.BH.units (w s))
          (coordinates 6 (L s (toEnergy ScalarModel.BH.units (w s)))) := by
  let y := toEnergy ScalarModel.BH.units x
  have hy : SmoothEnergy y := hx
  have hH : 0 ≤ H := hT.trans hTH.le
  have hSub : Icc (-H) H ⊆ Icc (-H-1) (H+1) := Icc_subset_Icc (by linarith) (by linarith)
  obtain ⟨C,hC,hC₀⟩ := hB 6 le_rfl
  have hODE (n : ℕ) := radial_tapered_flow_at_order 6 (B 6) hH hC hBc hC₀
    (fun s hs z hz => ⟨(hL s hs z hz).1,(hL s hs z hz).2.1 6 le_rfl⟩) (radialUpperRegularizer n) (hy 0)
  choose u hInitial hSmooth hDiff using hODE
  let V (n m : ℕ) (s : ℝ) :=
    coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u n s))))
  have hUniform (m : ℕ) (hm : 6 ≤ m) :
      ∀ n s, s ∈ Icc (-H) H → xNorm m (u n s) ≤ K m :=
    fun n => hEnergy m hm n (u n) (hInitial n) (fun s => (hSmooth n s).1) (hDiff n)
  refine radial_smooth_path_of_high_order_regularized_affine_generator A d hT hTH B
    (fun s hs z hz => hL s (hSub hs) z hz)
    (fun m hm => ?_) hx u V ?_ (fun n s => (hSmooth n s).1)
    (fun n s hs m _ => hDiff n s hs m) hUniform (fun m hm => ?_)
  · obtain ⟨C,hC,hCm⟩ := hB m hm
    exact ⟨C,hC,fun s hs => hCm s (hSub hs)⟩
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
  · obtain ⟨K₀,hK₀,hB₀⟩ := hB m hm
    obtain ⟨K₁,hK₁,hB₁⟩ := hB (m+1) (hm.trans (Nat.le_succ m))
    refine ⟨(K₀+K₁) * max 0 (K (m+2)),by positivity,fun n s hs => ?_⟩
    refine (radial_upper_generator_defect_at_order (fun j => B j s) n m
      (fun z hz => ⟨(hL s (hSub hs) z hz).1,
        fun j hj => (hL s (hSub hs) z hz).2.1 j (hm.trans hj)⟩)
      ((hSmooth n s).1)).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact mul_le_mul (add_le_add (hB₀ s (hSub hs)) (hB₁ s (hSub hs)))
      ((coordinates_norm_le_xNorm ((hSmooth n s).1 (m+2))).trans
        ((hUniform (m+2) (hm.trans (by omega)) n s hs).trans (le_max_right _ _)))
      (norm_nonneg _) (add_nonneg hK₀ hK₁)

theorem radial_signed_path_of_controlled_upper_tapers
    {Shape : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry Shape δ}
    (A : Canonical.BH.Continuation g J) (d : ℝ) {T H : ℝ} (hT : 0 ≤ T) (hTH : T < H)
    {L : ℝ → Amp → Amp} (B : ℕ → ℝ → Phase →L[ℝ] Phase)
    (hL : ∀ s ∈ Icc (-H-1) (H+1), ∀ y, SmoothEnergy y → SmoothEnergy (L s y) ∧
      (∀ m, 6 ≤ m → B m s (coordinates (m+1) y) = coordinates m (L s y)) ∧
      RadialAffinePhaseRate A (d+s) y (coordinates 6 (L s y)))
    (hB : ∀ m, 6 ≤ m → ∃ C ≥ (0 : ℝ), ∀ s ∈ Icc (-H-1) (H+1), ‖B m s‖ ≤ C)
    (hBc : ∀ p, ContinuousOn (fun s => B 6 s p) (Icc (-H-1) (H+1)))
    {x : Amp} (hx : Annular x)
    {K : ℕ → ℝ}
    (hEnergy : ∀ m, 6 ≤ m → ∀ (n : ℕ) (u : ℝ → Amp),
      u 0 =ᵐ[volume] (radialUpperRegularizer n).amp (toEnergy ScalarModel.BH.units x) →
      (∀ s, SmoothEnergy (u s)) →
      (∀ s ∈ Icc (-H) H, ∀ m,
        HasDerivAt (fun r => coordinates m (u r))
          (coordinates m ((radialUpperRegularizer n).amp (L s ((radialUpperRegularizer n).amp (u s))))) s) →
      ∀ s ∈ Icc (-H) H, xNorm m (u s) ≤ K m) :
    ∃ w : ℝ → Amp, w 0 =ᵐ[volume] x ∧
      (∀ s ∈ Icc (-H) H, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        ∀ m, xNorm m (toEnergy ScalarModel.BH.units (w s)) ≤ K (max m 6)) ∧
      ∀ s ∈ Icc (-T) T, SmoothEnergy (toEnergy ScalarModel.BH.units (w s)) ∧
        (∀ m, HasDerivAt (fun r => coordinates m (toEnergy ScalarModel.BH.units (w r)))
          (coordinates m (L s (toEnergy ScalarModel.BH.units (w s)))) s) ∧
        RadialAffinePhaseRate A (d+s) (toEnergy ScalarModel.BH.units (w s))
          (coordinates 6 (L s (toEnergy ScalarModel.BH.units (w s)))) := by
  exact radial_smooth_path_of_controlled_upper_tapers A d hT hTH B hL hB hBc
    (annular_toEnergy_smooth hx) hEnergy

end QG.Scalar.Geometry.Dirichlet
