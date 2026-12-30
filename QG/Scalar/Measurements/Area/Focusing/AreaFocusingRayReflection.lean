import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Tactic

/-! Finite reflection of a one-sided joint ray family at the affine tip. -/

noncomputable section
open Filter Set
open scoped Classical ContDiff Topology
namespace QG.Scalar.Laboratory

private theorem rayTaylor_union {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {s t : Set E}
    (hs : IsClosed s) (ht : IsClosed t) {n : ℕ} {f g : E → F} {p q : E → FormalMultilinearSeries ℝ E F}
    (hp : HasFTaylorSeriesUpToOn n f p s) (hq : HasFTaylorSeriesUpToOn n g q t)
    (hmatch : ∀ k : ℕ, k ≤ n → EqOn (p · k) (q · k) (s ∩ t)) :
    HasFTaylorSeriesUpToOn n (s.piecewise f g) (s.piecewise p q) (s ∪ t) := by
  classical
  have hleft (k : ℕ) : EqOn (fun x => s.piecewise p q x k) (p · k) s :=
    fun x hx => by simp [hx]
  have hright (k : ℕ) (hk : k ≤ n) :
      EqOn (fun x => s.piecewise p q x k) (q · k) t := by
    intro x hx
    by_cases hxs : x ∈ s
    · simpa only [piecewise_eq_of_mem s _ _ hxs] using hmatch k hk ⟨hxs,hx⟩
    · simp only [piecewise_eq_of_notMem s _ _ hxs]
  refine ⟨?_, ?_, fun k hk =>
    ((hp.cont k hk).congr (hleft k)).union_of_isClosed
      ((hq.cont k hk).congr (hright k (by exact_mod_cast hk))) hs ht⟩
  · intro x hx
    by_cases hxs : x ∈ s
    · simpa only [piecewise_eq_of_mem s _ _ hxs] using hp.zero_eq x hxs
    · simpa only [piecewise_eq_of_notMem s _ _ hxs] using hq.zero_eq x (hx.resolve_left hxs)
  · intro k hk x hx
    have hkn : k + 1 ≤ n := Nat.succ_le_of_lt (by exact_mod_cast hk)
    have hleft' (hx : x ∈ s) : HasFDerivWithinAt (fun y => s.piecewise p q y k)
        ((s.piecewise p q x k.succ).curryLeft) s x := by
      have h := hleft (k+1) hx
      change s.piecewise p q x (k+1) = p x (k+1) at h
      rw [h]
      exact (hp.fderivWithin k hk x hx).congr' (hleft k) hx
    have hright' (hx : x ∈ t) : HasFDerivWithinAt (fun y => s.piecewise p q y k)
        ((s.piecewise p q x k.succ).curryLeft) t x := by
      have h := hright (k+1) hkn hx
      change s.piecewise p q x (k+1) = q x (k+1) at h
      rw [h]
      exact (hq.fderivWithin k hk x hx).congr' (hright k (by omega)) hx
    by_cases hxs : x ∈ s
    · by_cases hxt : x ∈ t
      · exact (hleft' hxs).union (hright' hxt)
      · apply (hasFDerivWithinAt_inter (ht.isOpen_compl.mem_nhds hxt)).mp
        exact (hleft' hxs).mono (by
          intro y hy
          exact hy.1.resolve_right hy.2)
    · apply (hasFDerivWithinAt_inter (hs.isOpen_compl.mem_nhds hxs)).mp
      exact (hright' (hx.resolve_left hxs)).mono (by
        intro y hy
        exact hy.1.resolve_left hy.2)

private def rayReflectionWeight : Fin 6 → ℝ := ![21, -70, 105, -84, 35, -6]

private def rayReflectionRate (j : Fin 6) : ℝ := -(j.val + 1 : ℝ)

private theorem rayReflection_moment {k : ℕ} (hk : k ≤ 5) :
    ∑ j : Fin 6, rayReflectionWeight j * rayReflectionRate j ^ k = 1 := by
  interval_cases k <;> norm_num [Fin.sum_univ_succ, rayReflectionWeight, rayReflectionRate]

private theorem rayReflection_multilinear {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m : ℕ} (hm : m ≤ 5) (T : E [×m]→L[ℝ] F) (u v : Fin m → E) :
    (∑ j : Fin 6, rayReflectionWeight j • T (u + rayReflectionRate j • v)) = T (u + v) := by
  have hExpand (a : ℝ) :
      T (u + a • v) = ∑ S : Finset (Fin m), (a ^ S.card) • T (S.piecewise v u) := by
    rw [show T (u + a • v) = T.toMultilinearMap (a • v + u) from by rw [add_comm]; rfl,
      T.toMultilinearMap.map_add_univ]
    apply Finset.sum_congr rfl
    intro S _
    have harg : S.piecewise (a • v) u =
        S.piecewise (fun i => a • S.piecewise v u i) (S.piecewise v u) := by
      funext i
      by_cases hi : i ∈ S <;> simp [Finset.piecewise, hi]
    rw [harg]
    change _ = a ^ S.card • T.toMultilinearMap (S.piecewise v u)
    simpa only [Finset.prod_const] using
      T.toMultilinearMap.map_piecewise_smul (fun _ => a) (S.piecewise v u) S
  simp_rw [hExpand, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  rw [show u + v = u + (1 : ℝ) • v by simp, hExpand]
  apply Finset.sum_congr rfl
  intro S _
  rw [← Finset.sum_smul, rayReflection_moment ((S.card_le_univ.trans_eq (Fintype.card_fin m)).trans hm),
    one_pow]

private def rayReflectionRescale (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) : (E × ℝ) →L[ℝ] (E × ℝ) :=
  (ContinuousLinearMap.fst ℝ E ℝ).prod (a • ContinuousLinearMap.snd ℝ E ℝ)

private theorem rayReflectionRescale_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (x : E × ℝ) : rayReflectionRescale E a x = (x.1, a * x.2) := rfl

/-- Reflect a joint family across its affine tip using six samples
on the positive affine ray. -/
def focusingRayReflection {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E × ℝ → F) (x : E × ℝ) : F :=
  if 0 ≤ x.2 then f x else
    ∑ j : Fin 6, rayReflectionWeight j • f (rayReflectionRescale E (rayReflectionRate j) x)

theorem focusingRayReflection_of_nonneg {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E × ℝ → F} {x : E × ℝ} (hx : 0 ≤ x.2) :
    focusingRayReflection f x = f x := by
  simp [focusingRayReflection, hx]

/-- The reflection preserves every derivative of the original family up
to its stated order, through order five, across the affine tip. -/
private theorem focusingRayReflection_contDiffOn_closed {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E} (hK : IsClosed K)
    (hUnique : UniqueDiffOn ℝ K) {b : ℝ} (hb : 0 < b) {f : E × ℝ → F}
    {n : ℕ} (hn : n ≤ 5) (hf : ContDiffOn ℝ n f (K ×ˢ Icc 0 b)) :
    ContDiffOn ℝ n (focusingRayReflection f) (K ×ˢ Icc (-b / 6) b) := by
  let s := K ×ˢ Icc 0 b
  let t := K ×ˢ Icc (-b / 6) 0
  let L (j : Fin 6) := rayReflectionRescale E (rayReflectionRate j)
  let g (x : E × ℝ) := ∑ j : Fin 6, rayReflectionWeight j • f (L j x)
  have hs : UniqueDiffOn ℝ s := hUnique.prod (uniqueDiffOn_Icc (by linarith))
  have ht : UniqueDiffOn ℝ t := hUnique.prod (uniqueDiffOn_Icc (by linarith))
  have hMaps (j : Fin 6) : MapsTo (L j) t s := by
    intro x hx
    rw [show L j x = (x.1, rayReflectionRate j * x.2) from rayReflectionRescale_apply _ _]
    have hj0 : (0 : ℝ) ≤ (j.val : ℝ) := by positivity
    have hj5 : (j.val : ℝ) ≤ 5 := by exact_mod_cast (show j.val ≤ 5 by omega)
    refine ⟨hx.1, mul_nonneg_of_nonpos_of_nonpos (by unfold rayReflectionRate; linarith) hx.2.2, ?_⟩
    have h1 := mul_le_mul_of_nonpos_left hx.2.1 (show rayReflectionRate j ≤ 0 by
      unfold rayReflectionRate; linarith)
    have h2 := mul_le_mul_of_nonpos_right (show -6 ≤ rayReflectionRate j by
      unfold rayReflectionRate; linarith) (show -b / 6 ≤ 0 by linarith)
    exact h1.trans (h2.trans_eq (by ring))
  have hComp (j : Fin 6) : ContDiffOn ℝ n (f ∘ L j) t :=
    (hf.comp_continuousLinearMap (L j)).mono (hMaps j)
  have hg : ContDiffOn ℝ n g t :=
    ContDiffOn.sum fun j _ => (hComp j).const_smul _
  have hTaylor := rayTaylor_union (hK.prod isClosed_Icc) (hK.prod isClosed_Icc)
    (hf.ftaylorSeriesWithin hs) (hg.ftaylorSeriesWithin ht)
  have hmatch (k : ℕ) (hk : k ≤ n) : EqOn
      (fun x => iteratedFDerivWithin ℝ k f s x) (fun x => iteratedFDerivWithin ℝ k g t x)
      (s ∩ t) := by
    intro x hx
    have hx0 : x.2 = 0 := le_antisymm hx.2.2.2 hx.1.2.1
    have hfixed (j : Fin 6) : L j x = x := by
      rw [show L j x = (x.1, rayReflectionRate j * x.2) from rayReflectionRescale_apply _ _,
        hx0, mul_zero]
      exact Prod.ext rfl hx0.symm
    have hD (j : Fin 6) : iteratedFDerivWithin ℝ k (f ∘ L j) t x =
        (iteratedFDerivWithin ℝ k f s x).compContinuousLinearMap (fun _ => L j) := by
      have hTaylorComp := ((hf.ftaylorSeriesWithin hs).compContinuousLinearMap (L j)).mono (hMaps j)
      have h := hTaylorComp.eq_iteratedFDerivWithin_of_uniqueDiffOn (by exact_mod_cast hk) ht hx.2
      simpa only [ftaylorSeriesWithin, FormalMultilinearSeries.compContinuousLinearMap_apply, hfixed]
        using h.symm
    ext1 v
    change iteratedFDerivWithin ℝ k f s x v = iteratedFDerivWithin ℝ k
      (fun z => ∑ j : Fin 6, rayReflectionWeight j • (f ∘ L j) z) t x v
    have hDiff (j : Fin 6) : ContDiffWithinAt ℝ k (f ∘ L j) t x :=
      ((hComp j).of_le (by exact_mod_cast hk)) x hx.2
    rw [iteratedFDerivWithin_fun_sum_apply (u := Finset.univ) ht hx.2
      (fun j _ => (hDiff j).const_smul _)]
    have hE (j : Fin 6) : iteratedFDerivWithin ℝ k
        (rayReflectionWeight j • (f ∘ L j)) t x v =
        rayReflectionWeight j • iteratedFDerivWithin ℝ k f s x (fun i => L j (v i)) := by
      rw [iteratedFDerivWithin_const_smul_apply (hDiff j) ht hx.2, hD]
      rfl
    change _ = ContinuousMultilinearMap.applyAddHom v (∑ j : Fin 6, iteratedFDerivWithin ℝ k
      (rayReflectionWeight j • (f ∘ L j)) t x)
    rw [map_sum]
    change _ = ∑ j : Fin 6, iteratedFDerivWithin ℝ k
      (rayReflectionWeight j • (f ∘ L j)) t x v
    rw [Finset.sum_congr rfl (fun j _ => hE j)]
    symm
    convert rayReflection_multilinear (hk.trans hn) (iteratedFDerivWithin ℝ k f s x)
      (fun i => ((v i).1, 0)) (fun i => (0, (v i).2)) using 2
    · have hInput (j : Fin 6) : (fun i => L j (v i)) =
          (fun i => ((v i).1, (0 : ℝ))) + rayReflectionRate j • (fun i => ((0 : E), (v i).2)) := by
        funext i
        simp [L, rayReflectionRescale_apply]
      simp only [hInput]
    · funext i
      simp
  have hst : s ∪ t = K ×ˢ Icc (-b / 6) b := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact ⟨hx.1, by linarith [hx.2.1],hx.2.2⟩
      · exact ⟨hx.1, hx.2.1,by linarith [hx.2.2]⟩
    · intro hx
      by_cases hr : 0 ≤ x.2
      · exact Or.inl ⟨hx.1,hr,hx.2.2⟩
      · exact Or.inr ⟨hx.1,hx.2.1,le_of_not_ge hr⟩
  rw [← hst]
  apply (hTaylor hmatch).contDiffOn.congr
  intro x hx
  have hx' : x ∈ K ×ˢ Icc (-b / 6) b := hst ▸ hx
  by_cases h : 0 ≤ x.2
  · have hsx : x ∈ s := ⟨hx'.1,h,hx'.2.2⟩
    simp [focusingRayReflection, h, hsx, s] at *
  · have hsx : x ∉ s := fun hh => h hh.2.1
    simp [piecewise, focusingRayReflection, h, g, L, show x ∉ K ×ˢ Icc 0 b from hsx]

/-- For an open tangential domain, the same reflection on all rays
gives an open Cⁿ neighbourhood of the positive affine slab, through
order five. -/
theorem focusingRayReflection_contDiffOn {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {V : Set E} (hV : IsOpen V) {b : ℝ} (hb : 0 < b)
    {f : E × ℝ → F} {n : ℕ} (hn : n ≤ 5) (hf : ContDiffOn ℝ n f (V ×ˢ Icc 0 b)) :
    ContDiffOn ℝ n (focusingRayReflection f) (V ×ˢ Ioo (-b / 6) b) := by
  intro x hx
  obtain ⟨r,hr,hBall⟩ := Metric.mem_nhds_iff.mp (hV.mem_nhds hx.1)
  let K := Metric.closedBall x.1 (r/2)
  have hK : K ⊆ V := fun y hy => hBall ((Metric.closedBall_subset_ball (by linarith)) hy)
  have hInterior : (interior K).Nonempty :=
    ⟨x.1, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self (by linarith))⟩
  have hUnique : UniqueDiffOn ℝ K := uniqueDiffOn_convex (convex_closedBall _ _) hInterior
  have hOn := focusingRayReflection_contDiffOn_closed Metric.isClosed_closedBall hUnique hb hn
    (hf.mono (Set.prod_mono hK (Subset.rfl)))
  have hDom : K ×ˢ Icc (-b / 6) b ∈ 𝓝 x := by
    apply prod_mem_nhds
    · exact Metric.closedBall_mem_nhds _ (by linarith)
    · exact mem_of_superset (isOpen_Ioo.mem_nhds hx.2) Ioo_subset_Icc_self
  exact (hOn.contDiffAt hDom).contDiffWithinAt

end QG.Scalar.Laboratory
