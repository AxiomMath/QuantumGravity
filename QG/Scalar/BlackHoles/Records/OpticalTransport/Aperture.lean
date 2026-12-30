import QG.ScalarModel.BlackHoles.Flight
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! Compact cutoff profiles and the global characteristic of a driven aperture. -/

noncomputable section

namespace QG.Scalar.Records

open QG.ScalarModel.BH.Driven Filter Set
open scoped NNReal Topology

private def plateauCut (u a b v x : ℝ) : ℝ :=
  Real.smoothTransition ((x - u) / (a - u)) *
    Real.smoothTransition ((v - x) / (v - b))

private theorem plateauCut_spec {u a b v : ℝ} (hua : u < a) (hbv : b < v) :
    positivePlateau (plateauCut u a b v) u a b v := by
  have ha : 0 < a - u := sub_pos.mpr hua
  have hb : 0 < v - b := sub_pos.mpr hbv
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    unfold plateauCut
    fun_prop
  · intro x
    unfold plateauCut
    refine ⟨mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _),
      (mul_le_mul_of_nonneg_right (Real.smoothTransition.le_one _)
        (Real.smoothTransition.nonneg _)).trans ?_⟩
    simpa only [one_mul] using Real.smoothTransition.le_one ((v - x) / (v - b))
  · intro x hx
    have hleft : 1 ≤ (x - u) / (a - u) := (le_div_iff₀ ha).2 (by linarith [hx.1])
    have hright : 1 ≤ (v - x) / (v - b) := (le_div_iff₀ hb).2 (by linarith [hx.2])
    rw [plateauCut, Real.smoothTransition.one_of_one_le hleft,
      Real.smoothTransition.one_of_one_le hright, one_mul]
  · apply closure_minimal _ isClosed_Icc
    intro x hx
    constructor
    · by_contra h
      have hzero : (x - u) / (a - u) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) ha.le
      apply hx
      rw [plateauCut, Real.smoothTransition.zero_of_nonpos hzero, zero_mul]
    · by_contra h
      have hzero : (v - x) / (v - b) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (le_of_not_ge h)) hb.le
      apply hx
      rw [plateauCut, Real.smoothTransition.zero_of_nonpos hzero, mul_zero]

private def apertureCut : ℝ → ℝ := plateauCut 0.6 0.7 4.5 5.4

private theorem apertureCut_spec : positivePlateau apertureCut 0.6 0.7 4.5 5.4 :=
  plateauCut_spec (by norm_num) (by norm_num)

private def apertureVelocity (r : ℝ) : ℝ := 2 * apertureCut r * Real.log r

private theorem apertureVelocity_contDiff : ContDiff ℝ 1 apertureVelocity := by
  rw [contDiff_iff_contDiffAt]
  intro r
  rcases eq_or_ne r 0 with rfl | hr
  · apply (contDiffAt_const : ContDiffAt ℝ 1 (fun _ : ℝ => (0 : ℝ)) 0).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds (by norm_num : (0 : ℝ) < 0.6)] with x hx
    have hcut : apertureCut x = 0 := by
      by_contra h
      exact hx.not_ge (apertureCut_spec.2.2.2 (subset_closure h)).1
    simp [apertureVelocity, hcut]
  · have hcut : ContDiffAt ℝ 1 apertureCut r := (apertureCut_spec.1 1).contDiffAt
    have htwo : ContDiffAt ℝ 1 (fun _ : ℝ => (2 : ℝ)) r := contDiffAt_const
    exact (htwo.mul hcut).mul (Real.contDiffAt_log.2 hr)

private theorem apertureVelocity_scaled_hasCompactSupport {L : ℝ} (hL : 0 < L) :
    HasCompactSupport (fun x => apertureVelocity (x / L)) := by
  refine isCompact_Icc.of_isClosed_subset isClosed_closure
    (show tsupport (fun x => apertureVelocity (x / L)) ⊆ Icc (0.6 * L) (5.4 * L) from ?_)
  apply closure_minimal _ isClosed_Icc
  intro x hx
  have hcut : apertureCut (x / L) ≠ 0 := by
    intro hz
    exact hx (by simp [apertureVelocity, hz])
  obtain ⟨hl, hu⟩ := apertureCut_spec.2.2.2 (subset_closure hcut)
  exact ⟨(le_div_iff₀ hL).1 hl, (div_le_iff₀ hL).1 hu⟩

/-- Picard–Lindelöf gives a solution on each bounded time interval. Uniqueness
lets these solutions agree on their overlaps. -/
private theorem exists_global_aperture_solution {f : ℝ → ℝ} (hc : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (y : ℝ) :
    ∃ α : ℝ → ℝ, α 0 = y ∧ ∀ t, HasDerivAt α (f (α t)) t := by
  obtain ⟨K, hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hc one_ne_zero
  obtain ⟨M, hM⟩ := hs.exists_bound_of_continuous hc.continuous
  let L : ℝ≥0 := ⟨max M 0, le_max_right _ _⟩
  have hlocal (n : ℝ) :
      ∃ α : ℝ → ℝ, α 0 = y ∧
        ∀ t ∈ Ioo (-(|n| + 1)) (|n| + 1), HasDerivAt α (f (α t)) t := by
    let T : ℝ≥0 := ⟨|n| + 1, by positivity⟩
    let t₀ : Icc (-(T : ℝ)) (T : ℝ) := ⟨0, neg_nonpos.mpr T.2, T.2⟩
    have hPL : IsPicardLindelof (fun (_ x : ℝ) => f x) t₀ y (L * T) 0 L K := by
      refine ⟨fun _ _ => hK.lipschitzOnWith, fun _ _ => continuous_const.continuousOn,
        fun _ _ x _ => (hM x).trans (le_max_left _ _), ?_⟩
      change (L : ℝ) * max ((T : ℝ) - 0) (0 - -(T : ℝ)) ≤ (L : ℝ) * (T : ℝ) - 0
      simp
    obtain ⟨α, hα0, hα⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
    exact ⟨α, hα0, fun t ht =>
      (hα t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)⟩
  choose α hα0 hα using hlocal
  have hagree {a b t : ℝ}
      (ha : t ∈ Ioo (-(|a| + 1)) (|a| + 1)) (hb : t ∈ Ioo (-(|b| + 1)) (|b| + 1)) :
      α a t = α b t := by
    let lo : ℝ := max (-(|a| + 1)) (-(|b| + 1))
    let hi : ℝ := min (|a| + 1) (|b| + 1)
    have hapos : 0 < |a| + 1 := by positivity
    have hbpos : 0 < |b| + 1 := by positivity
    have h0 : (0 : ℝ) ∈ Ioo lo hi :=
      ⟨max_lt (neg_lt_zero.mpr hapos) (neg_lt_zero.mpr hbpos), lt_min hapos hbpos⟩
    have hsub₁ : Ioo lo hi ⊆ Ioo (-(|a| + 1)) (|a| + 1) :=
      Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _)
    have hsub₂ : Ioo lo hi ⊆ Ioo (-(|b| + 1)) (|b| + 1) :=
      Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)
    have h := ODE_solution_unique_of_mem_Ioo (v := fun (_ x : ℝ) => f x)
      (s := fun _ => (univ : Set ℝ)) (K := K) (f := α a) (g := α b)
      (fun _ _ => hK.lipschitzOnWith) h0
      (fun u hu => ⟨hα a u (hsub₁ hu), mem_univ _⟩)
      (fun u hu => ⟨hα b u (hsub₂ hu), mem_univ _⟩)
      ((hα0 a).trans (hα0 b).symm)
    exact h ⟨max_lt ha.1 hb.1, lt_min ha.2 hb.2⟩
  have hself (t : ℝ) : t ∈ Ioo (-(|t| + 1)) (|t| + 1) :=
    ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩
  refine ⟨fun t => α t t, hα0 0, fun t => ?_⟩
  have heq : (fun u => α u u) =ᶠ[𝓝 t] α t := by
    filter_upwards [Ioo_mem_nhds (hself t).1 (hself t).2] with u hu
    exact hagree (hself u) hu
  exact (hα t t (hself t)).congr_of_eventuallyEq heq

/-- Build the cut and band profiles and solve the characteristic through every
initial position. -/
def drivenAperture (d : Mesh) {R : ℝ} (hR : 0 < R) (hgap : gap d R ≤ bandwidth R) :
    Aperture d R := by
  have hgap_pos : 0 < gap d R := div_pos d.positive.2.1 hR
  have hband_pos : 0 < bandwidth R := hgap_pos.trans_le hgap
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  let f : ℝ → ℝ := fun x => apertureVelocity (x / Lw d R)
  have hf : ContDiff ℝ 1 f := apertureVelocity_contDiff.comp (by fun_prop)
  choose α hα using exists_global_aperture_solution hf (apertureVelocity_scaled_hasCompactSupport hL)
  exact ⟨apertureCut, apertureCut_spec,
    plateauCut (gap d R / 4) (0.4 * gap d R) (2 * bandwidth R) (3 * bandwidth R),
    plateauCut_spec (by linarith) (by linarith),
    fun t y => α y t, hα⟩

end QG.Scalar.Records
