import QG.Approximation.Symbols.Pullback

/-! The pullbacks are applied independently to the two original lists.
All shape boxes use the same axes and prefix order. -/

noncomputable section
open Filter Set Submodule
open scoped InnerProductSpace Topology
namespace QG.Approximation
open ScalarModel

theorem dense_map_list {V : Type} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (e : V ≃L[ℝ] V) (f : ℕ → V) (hf : Dense (span ℝ (range f) : Set V)) :
    Dense (span ℝ (range (e ∘ f)) : Set V) := by
  change Dense (span ℝ (range (e.toLinearEquiv.toLinearMap ∘ f)) : Set V)
  rw [range_comp, ← map_span]
  exact e.surjective.denseRange.dense_image e.continuous hf

/-- Analytic inputs for the radial change. No comparison between different shapes or any
dependence on count thresholds is required. -/
structure ShapeAction (D : ShapeFlow) where
  tensor : Parameter → TT ≃L[ℝ] TT
  scalar : Parameter → Test ≃L[ℝ] Test
  tensor_pull : ∀ t f i j, Pullback D t.val (f.val i j) ((tensor t f).val i j)
  scalar_pull : ∀ t f, Pullback D t.val f (scalar t f)
  continuous_tensor : ∀ b f, Continuous (fun t : Shape b => tensor (parameter t) f)
  continuous_scalar : ∀ b f, Continuous (fun t : Shape b => scalar (parameter t) f)

namespace ShapeAction

variable {D : ShapeFlow} (A : ShapeAction D)

def change (p : Parameter × Parameter) : Slice ≃L[ℝ] Slice :=
  (A.tensor p.1).prodCongr (A.scalar p.2)

theorem norm_square (p : Parameter × Parameter) (v : Slice) :
    ‖inL2 (A.change p v)‖ ^ 2 = ‖inL2 v‖ ^ 2 := by
  rw [← moment_zero, ← moment_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases i with
  | none => exact pullback_zeroth (t := p.2) (A.scalar_pull _ _)
  | some ab => exact pullback_zeroth (t := p.1) (A.tensor_pull _ _ ab.1 ab.2)

theorem isometry (t u : Parameter) (x y : Slice) :
    flat (A.change (t,u) x) (A.change (t,u) y) = flat x y := by
  rw [flat_eq_inner, flat_eq_inner]
  have h := A.norm_square (t,u) (x-y)
  rw [map_sub, map_sub, map_sub, norm_sub_sq_real, norm_sub_sq_real,
    norm_square, norm_square] at h
  linarith

theorem moment_bound (d bg bs : ℕ) :
    ∃ L : ℝ, 1 ≤ L ∧ ∀ t : Shape bg × Shape bs, ∀ v : Slice,
      sliceMoment d (A.change (boxParameters t) v) ≤ L * sliceMoment d v := by
  obtain ⟨G, hG, hg⟩ := box_growth D bg
  obtain ⟨S, hS, hs⟩ := box_growth D bs
  have h : 1 ≤ max G S := hG.trans (le_max_left _ _)
  refine ⟨max G S ^ d, one_le_pow₀ h, fun t v => ?_⟩
  unfold sliceMoment
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  cases i with
  | none =>
    exact pullback_bound (t := parameter t.2) (A.scalar_pull _ v.2) d h fun k =>
      (hs t.2 k).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  | some ab =>
    exact pullback_bound (t := parameter t.1) (A.tensor_pull _ v.1 ab.1 ab.2) d h fun k =>
      (hg t.1 k).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

def transport (m : Modes) (p : Parameter × Parameter) : Modes where
  tensor := A.tensor p.1 ∘ m.tensor
  scalar := A.scalar p.2 ∘ m.scalar
  independentG := m.independentG.map' (A.tensor p.1).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (A.tensor p.1).injective)
  independentS := m.independentS.map' (A.scalar p.2).toLinearEquiv.toLinearMap
    (LinearMap.ker_eq_bot.mpr (A.scalar p.2).injective)
  fullG := dense_map_list _ _ m.fullG
  fullS := dense_map_list _ _ m.fullS

theorem shaped (m : Modes) (a : Site) :
    Shaped D a m (A.transport m (siteParameters a)) :=
  ⟨fun l i j => A.tensor_pull _ (m.tensor l) i j, fun l => A.scalar_pull _ (m.scalar l)⟩

theorem change_tensor (p : Parameter × Parameter) (x : TT) :
    A.change p (tensorSlot x) = tensorSlot (A.tensor p.1 x) := by
  change (_, A.scalar p.2 0) = (_, (0 : Test))
  rw [map_zero]
  rfl

theorem change_scalar (p : Parameter × Parameter) (x : Test) :
    A.change p (scalarSlot x) = scalarSlot (A.scalar p.2 x) := by
  change (A.tensor p.1 0, _) = ((0 : TT), _)
  rw [map_zero]
  rfl

variable (m : Modes) (h : SplitOrtho m)
include h

theorem split (p : Parameter × Parameter) : SplitOrtho (A.transport m p) := by
  constructor
  · intro i j
    have e : flat (A.change p (tensorSlot (m.tensor i))) (A.change p (tensorSlot (m.tensor j))) =
        flat (tensorSlot (m.tensor i)) (tensorSlot (m.tensor j)) := A.isometry _ _ _ _
    rw [change_tensor, change_tensor, h.1] at e
    exact e
  · intro i j
    have e : flat (A.change p (scalarSlot (m.scalar i))) (A.change p (scalarSlot (m.scalar j))) =
        flat (scalarSlot (m.scalar i)) (scalarSlot (m.scalar j)) := A.isometry _ _ _ _
    rw [change_scalar, change_scalar, h.2] at e
    exact e

def basis (g s : ℕ) (p : Parameter × Parameter) : Resolution g s :=
  splitResolution (A.transport m p) (A.split m h p) g s

def atSite (a : Site) : Resolution a.g a.s := A.basis m h a.g a.s (siteParameters a)

theorem frame_eq (g s : ℕ) (p : Parameter × Parameter) (i : Fin (g+s)) :
    (A.basis m h g s p).frame i = A.change p (splitFrame m g s i) := by
  change splitFrame (A.transport m p) g s i = _
  cases i using Fin.addCases <;>
    simp only [splitFrame, Fin.append_left, Fin.append_right, change_tensor, change_scalar] <;> rfl

theorem reconstruct_eq (g s : ℕ) (p : Parameter × Parameter) (v : Slice) :
    reconstruct (A.basis m h g s p) v =
      A.change p (reconstruct (splitResolution m h g s) ((A.change p).symm v)) := by
  unfold reconstruct
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, frame_eq]
  have he : flat (A.change p (splitFrame m g s i)) v =
      flat (splitFrame m g s i) ((A.change p).symm v) := by
    conv_lhs => rhs; rw [← (A.change p).apply_symm_apply v]
    exact A.isometry _ _ _ _
  exact congrArg (fun r : ℝ => r • A.change p (splitFrame m g s i)) (by
    change flat ((A.basis m h g s p).frame i) v = _
    rw [frame_eq]
    exact he)

theorem compactL2 (bg bs : ℕ) (K : Set Slice) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ g s, N ≤ g → N ≤ s → ∀ t : Shape bg × Shape bs, ∀ v ∈ K,
      ‖inL2 (v - reconstruct (A.basis m h g s (boxParameters t)) v)‖ < ε := by
  refine compact_projection (fun t => A.transport m (boxParameters t))
    (fun g s t => A.basis m h g s (boxParameters t)) (fun _ _ _ => rfl)
    (fun n i => ?_) K hK ε hε
  simp_rw [frame_eq]
  exact inL2.continuous.comp
    (((A.continuous_tensor bg _).comp continuous_fst).prodMk
      ((A.continuous_scalar bs _).comp continuous_snd))

theorem project_tendsto (bg bs : ℕ) (J : ℕ → ℕ → ℕ) (v : Slice) :
    Tendsto (fun i : Setting bg bs J => inL2 (reconstruct (A.atSite m h (site i)) v))
      (Setting.removal bg bs J) (𝓝 (inL2 v)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => Setting.eventually_removal.mpr ?_
  obtain ⟨N, hN⟩ := A.compactL2 m h bg bs {v} isCompact_singleton ε hε
  refine ⟨N, fun i hg hs => ?_⟩
  rw [dist_comm, dist_eq_norm, ← map_sub]
  exact hN _ _ hg hs (i.shapeG, i.shapeS) v rfl

theorem pairing (bg bs : ℕ) (J : ℕ → ℕ → ℕ) (z w : Label) :
    Tendsto (fun i : Setting bg bs J => (A.atSite m h (site i)).skew z w)
      (Setting.removal bg bs J) (𝓝 (sigma z w)) := by
  simp_rw [Resolution.skew, project_inner, sigma, flat_eq_inner]
  exact ((A.project_tendsto m h bg bs J z.1).inner tendsto_const_nhds).sub
    ((A.project_tendsto m h bg bs J z.2).inner tendsto_const_nhds)

end ShapeAction
end QG.Approximation
