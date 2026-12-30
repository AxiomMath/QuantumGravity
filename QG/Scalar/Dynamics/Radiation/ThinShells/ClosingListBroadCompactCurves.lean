import QG.Boson.RealFrame.Space
import Mathlib.Analysis.ODE.Gronwall

/-! A stability estimate between reached curves carries total boundedness
of their initial data over the full signed time interval. -/

noncomputable section

open Set

namespace QG.Scalar.Dynamics.Radiation

open Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem compactCurves_dist {ι : Type} (f v : ι → ℝ → RealFrameAmbient)
    {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (f i) (v i t) t)
    (hl : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ‖v i t - v j t‖ ≤ K * ‖f i t - f j t‖)
    (i j : ι) {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    dist (f i t) (f j t) ≤ dist (f i 0) (f j 0) * Real.exp K := by
  let path (s : ℝ) := f i (s * t) - f j (s * t)
  let rate (s : ℝ) := t • (v i (s * t) - v j (s * t))
  have hAbs : |t| ≤ 1 := abs_le.mpr ht
  have hTime (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : s * t ∈ Icc (-1 : ℝ) 1 := by
    apply abs_le.mp
    rw [abs_mul, abs_of_nonneg hs.1]
    exact (mul_le_mul hs.2 hAbs (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
  have hDeriv (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : HasDerivAt path (rate s) s := by
    have hScale : HasDerivAt (fun q : ℝ => q * t) t s := by
      simpa only [one_mul] using (hasDerivAt_id' s).mul_const t
    exact ((hd i (s * t) (hTime s hs)).sub
      (hd j (s * t) (hTime s hs))).scomp s hScale
  have hRate (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : ‖rate s‖ ≤ K * ‖path s‖ := by
    dsimp only [rate]
    rw [norm_smul, Real.norm_eq_abs]
    calc
      |t| * ‖v i (s * t) - v j (s * t)‖ ≤ |t| * (K * ‖path s‖) :=
        mul_le_mul_of_nonneg_left (hl i j (s * t) (hTime s hs)) (abs_nonneg t)
      _ ≤ K * ‖path s‖ :=
        (mul_le_mul_of_nonneg_right hAbs (mul_nonneg hK (norm_nonneg _))).trans_eq (one_mul _)
  have hG := norm_le_gronwallBound_of_norm_deriv_right_le
    (a := (0 : ℝ)) (b := 1) (K := K) (ε := 0) (f := path) (f' := rate)
    (fun s hs => (hDeriv s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hDeriv s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    (le_refl ‖path 0‖) (fun s hs => by simpa only [add_zero] using hRate s (Ico_subset_Icc_self hs))
    1 ⟨zero_le_one, le_rfl⟩
  simpa only [path, dist_eq_norm, one_mul, zero_mul, gronwallBound_ε0, sub_zero, mul_one] using hG

/-- Pairwise derivative control keeps a totally bounded collection of
initial amplitudes totally bounded over all signed times in the interval. -/
theorem broad_compact_curves {ι : Type} (f v : ι → ℝ → RealFrameAmbient)
    (h₀ : TotallyBounded (range fun i => f i 0)) {K : ℝ} (hK : 0 ≤ K)
    (hd : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1, HasDerivAt (f i) (v i t) t)
    (hl : ∀ i j, ∀ t ∈ Icc (-1 : ℝ) 1, ‖v i t - v j t‖ ≤ K * ‖f i t - f j t‖) :
    TotallyBounded {x : RealFrameAmbient | ∃ i, ∃ t ∈ Icc (-1 : ℝ) 1, f i t = x} := by
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  have hExp : 0 < Real.exp K := Real.exp_pos K
  let η := (ε/2) / Real.exp K
  have hη : 0 < η := div_pos (half_pos hε) hExp
  obtain ⟨S, hS₀, hS, hCover⟩ := Metric.finite_approx_of_totallyBounded h₀ η hη
  have hCentre (x : S) : ∃ i, f i 0 = x.val := hS₀ x.property
  choose centre hcentre using hCentre
  let : Finite S := hS.to_subtype
  let U := ⋃ x : S, f (centre x) '' Icc (-1 : ℝ) 1
  have hU : IsCompact U := isCompact_iUnion fun x =>
    isCompact_Icc.image_of_continuousOn fun t ht =>
      (hd (centre x) t ht).continuousAt.continuousWithinAt
  obtain ⟨R, hR, hOrbitCover⟩ :=
    Metric.totallyBounded_iff.mp hU.totallyBounded (ε/2) (half_pos hε)
  refine ⟨R, hR, ?_⟩
  rintro _ ⟨i, t, ht, rfl⟩
  obtain ⟨z, hz, hDist⟩ := mem_iUnion₂.mp (hCover (mem_range_self i))
  let x : S := ⟨z, hz⟩
  have hNear₀ : dist (f i 0) (f (centre x) 0) < η := by
    rw [hcentre x]
    exact Metric.mem_ball.mp hDist
  have hNear : dist (f i t) (f (centre x) t) < ε/2 :=
    (compactCurves_dist f v hK hd hl i (centre x) ht).trans_lt
      ((mul_lt_mul_of_pos_right hNear₀ hExp).trans_eq (div_mul_cancel₀ _ hExp.ne'))
  have hOrbit : f (centre x) t ∈ U := mem_iUnion.mpr ⟨x, ⟨t, ht, rfl⟩⟩
  obtain ⟨y, hy, hOrbitDist⟩ := mem_iUnion₂.mp (hOrbitCover hOrbit)
  refine mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball.mpr ?_⟩
  exact (dist_triangle _ (f (centre x) t) y).trans_lt
    ((add_lt_add hNear (Metric.mem_ball.mp hOrbitDist)).trans_eq (add_halves ε))

end QG.Scalar.Dynamics.Radiation
