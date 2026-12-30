import QG.Scalar.Integration.Experiments.RegisteredSlab
import QG.Scalar.Laboratory.Newton.Flow.NewtonCentreOrders
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! `sp:II:dy:fit`. On every closed interior interval the exact sheared curve has compact
image, bounded velocity in the strong phase space and bounded energy at every fixed spatial
order. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (lower_X xNorm_le_coordinates)
open QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory (newtonPoint newtonStrongCentre newton_centre_smooth newton_strong_centre_compact)
open private centre_word_continuousOn from QG.Scalar.Laboratory.Newton.Flow.NewtonCentreOrders
open private centrePhase centrePhase_contDiff from QG.Scalar.Laboratory.Newton.Flow.NewtonCentreRegularity
open private newton_strong_centre_coordinates from QG.Scalar.Laboratory.Newton.Shear.NewtonStrongCentre
open private trialScreen from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 4096

private theorem centre_orders (c : Constants) {I : Set ℝ} (hI : IsCompact I) {y : ℝ → Amp}
    (hy : ∀ s ∈ I, SmoothEnergy (y s)) (hc : ∀ k, ContinuousOn (coordinates k ∘ y) I)
    (m : ℕ) : ∃ B ≥ (0:ℝ), ∀ s ∈ I, xNorm m (newtonStrongCentre c (y s)) ≤ B := by
  let q s := newtonStrongCentre c (y s)
  let A (n : ℕ) (s : ℝ) := ∑ a : Fin n → Axis, ‖coordinates 2 (spatialWord a (q s))‖
  let W s := ∑ n ∈ Finset.range (m+1), A n s
  have hW : ContinuousOn W I :=
    continuousOn_finsetSum _ fun _ _ => continuousOn_finsetSum _ fun a _ =>
      (centre_word_continuousOn c hy hc a).norm
  obtain ⟨K,hK⟩ := hI.bddAbove_image hW
  let M := Real.sqrt (Fintype.card Component) * max 0 K
  have hM : 0 ≤ M := mul_nonneg (Real.sqrt_nonneg _) (le_max_left _ _)
  refine ⟨4^m * M, mul_nonneg (by positivity) hM, fun s hs => ?_⟩
  refine (xNorm_bound_of_spatialWord m (y := q s) (M := M) ?_).2
  intro n hn a
  have hX := (spatialWord_bound 2 a (newton_centre_smooth c (hy s hs) (2+n))).1
  have hle : ‖coordinates 2 (spatialWord a (q s))‖ ≤ max 0 K := calc
    _ ≤ A n s := Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
    _ ≤ W s := Finset.single_le_sum (f := fun k => A k s)
      (fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))
    _ ≤ K := hK ⟨s,hs,rfl⟩
    _ ≤ max 0 K := le_max_right _ _
  exact ⟨(lower_X (by decide) hX).1,(amplitude_norm_of_order hX).2.trans
    ((xNorm_le_coordinates hX).trans (mul_le_mul_of_nonneg_left hle (Real.sqrt_nonneg _)))⟩

theorem orbit_reference_regular {c : Constants} {r₀ cap horizon : ℝ}
    (D : QG.Scalar.Integration.RegisteredSlab c r₀ cap horizon) {u : Amp} {δ T : ℝ}
    (hu : SmoothEnergy u) (hs : xNorm 6 u ≤ δ) (hδ : δ ∈ Ioc 0 D.e.small)
    (ht : T < D.e.time/δ) :
    let q s := newtonStrongCentre c (D.e.flow u s)
    let p s := newtonPoint (q s)
    let I := Icc (-T) T
    ContinuousOn p I ∧ IsCompact (ampLp '' (q '' I)) ∧
      (∃ V ≥ (0:ℝ), ∀ s ∈ I, ‖deriv p s‖ ≤ V) ∧
      ∀ m, ∃ B ≥ (0:ℝ), ∀ s ∈ I, xNorm m (q s) ≤ B := by
  intro q p I
  let y := D.e.flow u
  let U := Ioo (-(D.e.time/δ)) (D.e.time/δ)
  have sol := (D.e.evolution u δ hu hs hδ).1
  have hy (s : ℝ) (hs : s ∈ U) : SmoothEnergy (y s) := (sol.2 s (Ioo_subset_Icc_self hs)).2.1
  have hreg (m : ℕ) : ContDiffOn ℝ ∞ (coordinates m ∘ y) U := by
    rw [D.gradient] at sol
    exact D.A.gradient.solves_smooth (D.radius.le.trans D.A.subset) sol m
  have sub : I ⊆ U := Icc_subset_Ioo (neg_lt_neg ht) ht
  have hq : ContDiffOn ℝ ∞ (coordinates 2 ∘ q) U :=
    ((centrePhase_contDiff c).comp_contDiffOn (hreg 2)).congr fun s h =>
      (newton_strong_centre_coordinates c (hy s h 2)).2
  have hp : ContDiffOn ℝ ∞ p U := trialScreen.contDiff.comp_contDiffOn hq
  have hv := (hp.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).mono sub
  obtain ⟨V,hV⟩ := isCompact_Icc.exists_bound_of_continuousOn hv
  have hc (m : ℕ) := (hreg m).continuousOn.mono sub
  exact ⟨hp.continuousOn.mono sub,
    newton_strong_centre_compact c isCompact_Icc (fun s h => hy s (sub h) 2) (hc 2),
    ⟨max 0 V,le_max_left _ _,fun s h => (hV s h).trans (le_max_right _ _)⟩,
    centre_orders c isCompact_Icc (fun s h => hy s (sub h)) hc⟩

end QG.Scalar.Dynamics.Einstein
