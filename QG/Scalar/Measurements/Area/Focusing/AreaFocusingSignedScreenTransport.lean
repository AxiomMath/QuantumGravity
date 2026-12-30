import QG.Scalar.Measurements.Area.Focusing.AreaFocusingCompactReferenceSlab
import QG.Geometry.Constraints.Variations

/-! Parallel transport of the launch screen along the original signed affine rays. -/

noncomputable section

open Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Fields QG.Scalar.Geometry.Gauge
open scoped ContDiff

namespace QG.Scalar.Laboratory

private def parallelConnection (g : Metric4) (x w : Four) : Four →L[ℝ] Four :=
  ∑ i, ∑ j, ∑ k, (connection g x i j k * at4 w j) • (coordinate k).smulRight (unit4 i)

private theorem parallelConnection_apply (g : Metric4) (x w v : Four) :
    parallelConnection g x w v = connectionAlong g x w v := by
  simp only [parallelConnection, _root_.sum_apply, _root_.smul_apply,
    ContinuousLinearMap.smulRight_apply, coordinate_apply, smul_smul, ← Finset.sum_smul,
    ← connectionAlong_entries, unit_expansion]

private abbrev ScreenBase := (ℝ × Space3) × ℝ
private abbrev ScreenState := ScreenBase × (Axis → Four)

private def screenField (g : ℝ → Metric4) (U W : ℝ → Rays) (z : ScreenState) : ScreenState :=
  (((0,0),1), fun i =>
    -parallelConnection (g z.1.1.1) (U z.1.1.1 z.1.1.2 z.1.2)
      (W z.1.1.1 z.1.1.2 z.1.2) (z.2 i))

set_option maxHeartbeats 400000 in
private theorem screenField_contDiffOn {m : ℕ} {V : Set (ℝ × Four)} (hV : IsOpen V)
    {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (m+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    {D : Set ScreenBase} {U W : ℝ → Rays}
    (hU : ContDiffOn ℝ m (fun p : ScreenBase => U p.1.1 p.1.2 p.2) D)
    (hW : ContDiffOn ℝ m (fun p : ScreenBase => W p.1.1 p.1.2 p.2) D)
    (hUV : ∀ p ∈ D, (p.1.1,U p.1.1 p.1.2 p.2) ∈ V) :
    ContDiffOn ℝ m (screenField g U W) (D ×ˢ univ) := by
  have hPoint : ContDiffOn ℝ m (fun p : ScreenBase => (p.1.1,U p.1.1 p.1.2 p.2)) D :=
    (contDiff_fst.fst.contDiffOn).prodMk hU
  have hΓ (i j k : Index) : ContDiffOn ℝ m (fun p : ScreenBase =>
      connection (g p.1.1) (U p.1.1 p.1.2 p.2) i j k) D := by
    change ContDiffOn ℝ m
      ((fun p : ℝ × Four => connection (g p.1) p.2 i j k) ∘
        (fun p : ScreenBase => (p.1.1,U p.1.1 p.1.2 p.2))) D
    exact (signedMetricConnection_contDiffOn hV (n := m) (g := g) hg hInv i j k).comp hPoint hUV
  have hVel (j : Index) : ContDiffOn ℝ m
      (fun p : ScreenBase => at4 (W p.1.1 p.1.2 p.2) j) D := by
    simp_rw [← coordinate_apply]
    exact (coordinate j).contDiff.comp_contDiffOn hW
  let S : Set ScreenState := D ×ˢ univ
  have hBase : ContDiffOn ℝ m (fun z : ScreenState => z.1) S := contDiff_fst.contDiffOn
  have hColumns : ContDiffOn ℝ m (fun z : ScreenState => z.2) S := contDiff_snd.contDiffOn
  have hColumn (l : Axis) (k : Index) :
      ContDiffOn ℝ m (fun z : ScreenState => at4 (z.2 l) k) S := by
    simp_rw [← coordinate_apply]
    exact (coordinate k).contDiff.comp_contDiffOn (contDiffOn_pi.mp hColumns l)
  have hTerm (l : Axis) (i j k : Index) : ContDiffOn ℝ m (fun z : ScreenState =>
      connection (g z.1.1.1) (U z.1.1.1 z.1.1.2 z.1.2) i j k *
        at4 (W z.1.1.1 z.1.1.2 z.1.2) j * at4 (z.2 l) k) S :=
    (((hΓ i j k).comp hBase (fun _ hp => hp.1)).mul ((hVel j).comp hBase (fun _ hp => hp.1))).mul
      (hColumn l k)
  unfold screenField
  refine contDiffOn_const.prodMk (contDiffOn_pi.mpr fun l => ?_)
  apply ContDiffOn.neg
  simp_rw [parallelConnection_apply]
  unfold connectionAlong
  apply ContDiffOn.sum
  intro i _
  simp_rw [← connectionAlong_at4,connectionAlong_entries]
  exact (ContDiffOn.sum fun j _ => ContDiffOn.sum fun k _ => hTerm l i j k).smul
    (contDiffOn_const (c := unit4 i))

private def spatialScreen (v : Space3) : Four := (0,v)

private theorem spatialScreen_sum (v : Space3) :
    (∑ i : Axis, v i • spatialScreen (axis i)) = spatialScreen v := by
  simpa only [spatialScreen, ContinuousLinearMap.inr_apply, map_sum, map_smul] using
    congrArg (ContinuousLinearMap.inr ℝ ℝ Space3) (QG.Geometry.axis_sum v)

set_option maxHeartbeats 1000000 in
/-- Parallel screen on a signed affine slab for the original metric, ray and launch
frame. The open product still contains every unit direction throughout `[0,B]`,
and the transport equation holds throughout both endpoint buffers as well. -/
theorem signedScreen_affine_slab {m : ℕ} (hm : 1 ≤ m)
    {V : Set (ℝ × Four)} (hV : IsOpen V) {g : ℝ → Metric4}
    (hg : ∀ i j, ContDiffOn ℝ (m+1 : ℕ) (fun p : ℝ × Four => g p.1 p.2 i j) V)
    (hInv : ∀ p ∈ V, (g p.1 p.2).det ≠ 0)
    (hVac : g 0 = fun _ => assemble 1 1 0)
    {B : ℝ} (hB : 0 < B)
    {J : Set ℝ} (hJ : IsOpen J) (h0 : (0 : ℝ) ∈ J)
    {E : ℝ → Four →L[ℝ] Four} (hE₀ : E 0 = ContinuousLinearMap.id ℝ Four)
    (hE : ContDiffOn ℝ m E J)
    {D : Set ((ℝ × Space3) × ℝ)} (hD : IsOpen D)
    (hCore : (({0} : Set ℝ) ×ˢ Metric.sphere (0 : Space3) 1) ×ˢ Icc 0 B ⊆ D)
    {U W : ℝ → Rays}
    (hU : ContDiffOn ℝ m (fun p : (ℝ × Space3) × ℝ => U p.1.1 p.1.2 p.2) D)
    (hW : ContDiffOn ℝ m (fun p : (ℝ × Space3) × ℝ => W p.1.1 p.1.2 p.2) D)
    (hRay : ∀ p ∈ D, (p.1.1,U p.1.1 p.1.2 p.2) ∈ V ∧
      HasDerivAt (U p.1.1 p.1.2) (W p.1.1 p.1.2 p.2) p.2) :
    ∃ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∃ N : Set Space3, IsOpen N ∧
      Metric.sphere (0 : Space3) 1 ⊆ N ∧ N ⊆ {n | 0 < ‖n‖} ∧
      ∃ screen : ℝ → Space3 → ℝ → Space3 →L[ℝ] Four,
        let A := Ioo (-ε) ε
        let I := Ioo (-δ) (B+δ)
        A ⊆ J ∧ (A ×ˢ N) ×ˢ I ⊆ D ∧
        ContDiffOn ℝ m (fun p : (ℝ × Space3 × ℝ) × Space3 =>
          screen p.1.1 p.1.2.1 p.1.2.2 p.2) ((A ×ˢ (N ×ˢ I)) ×ˢ univ) ∧
        (∀ a ∈ A, ∀ n ∈ N, ∀ v : Space3, screen a n 0 v = E a (0,v)) ∧
        (∀ a ∈ A, ∀ n ∈ N, ∀ t ∈ I, ∀ v : Space3,
          HasDerivAt (fun s => screen a n s v)
            (-connectionAlong (g a) (U a n t) (W a n t) (screen a n t v)) t ∧
          ∀ i, at4 (deriv (fun s => screen a n s v) t) i +
            ∑ j, ∑ k, connection (g a) (U a n t) i j k *
              at4 (deriv (U a n) t) j * at4 (screen a n t v) k = 0) ∧
        ∀ n ∈ N, ∀ t ∈ I, ∀ v : Space3, screen 0 n t v = (0,v) := by
  let P := J ×ˢ (univ : Set Space3)
  let D₀ := D ∩ (fun p : ScreenBase => p.1.1) ⁻¹' J
  let V₀ : Set ScreenState := D₀ ×ˢ univ
  have hD₀ : IsOpen D₀ := hD.inter (hJ.preimage continuous_fst.fst)
  let initial (p : ℝ × Space3) : ScreenState :=
    ((p,0), fun i => E p.1 (spatialScreen (axis i)))
  let reference (n : Space3) (t : ℝ) : ScreenState :=
    (((0,n),t), fun i => spatialScreen (axis i))
  have hInitial : ContDiffOn ℝ m initial P := by
    unfold initial
    have hBase : ContDiffOn ℝ m (fun p : ℝ × Space3 => (p,(0 : ℝ))) P :=
      contDiffOn_id.prodMk contDiffOn_const
    refine hBase.prodMk ?_
    exact contDiffOn_pi.mpr fun i =>
      (hE.comp contDiff_fst.contDiffOn (fun _ hp => hp.1)).clm_apply contDiffOn_const
  have hRefC : Continuous (fun p : Space3 × ℝ => reference p.1 p.2) :=
    ((continuous_const.prodMk continuous_fst).prodMk continuous_snd).prodMk continuous_const
  have hRef0 (n : Space3) : initial (0,n) = reference n 0 := by
    simp [initial,reference,hE₀]
  have hRefV (n : Space3) (hn : n ∈ Metric.sphere (0 : Space3) 1)
      (t : ℝ) (ht : t ∈ Icc 0 B) : reference n t ∈ V₀ :=
    ⟨⟨hCore ⟨⟨rfl,hn⟩,ht⟩,h0⟩,mem_univ _⟩
  have hFlat (x w : Four) : parallelConnection (g 0) x w = 0 := by
    rw [hVac]
    have hΓ (i j k : Index) : connection (fun _ => assemble 1 1 0) x i j k = 0 := by
      simp [connection,d4]
    apply ContinuousLinearMap.ext
    intro v
    rw [parallelConnection_apply,_root_.zero_apply]
    rw [← unit_expansion (connectionAlong (fun _ => assemble 1 1 0) x w v)]
    simp only [connectionAlong_entries,hΓ,zero_mul,Finset.sum_const_zero,zero_smul]
  have hRefD (n : Space3) (t : ℝ) :
      HasDerivAt (reference n) (screenField g U W (reference n t)) t := by
    have h : HasDerivAt (reference n) (((0,0),1),0) t :=
      ((hasDerivAt_const t ((0,n) : ℝ × Space3)).prodMk (hasDerivAt_id' t)).prodMk
        (hasDerivAt_const t (fun i : Axis => spatialScreen (axis i)))
    have hf : screenField g U W (reference n t) = ((((0,0),1),0) : ScreenState) := by
      simp only [screenField,reference,hFlat,_root_.zero_apply,neg_zero]
      rfl
    rw [hf]
    exact h
  obtain ⟨ε,hε,δ,hδ,N,hN,hSphere,hNonzero,Z,hZ,hInit,hODE,hVacZ⟩ :=
    contDiff_slab_of_compact_reference hm (hD₀.prod isOpen_univ)
      (screenField_contDiffOn hV hg hInv (hU.mono inter_subset_left) (hW.mono inter_subset_left)
        (fun p hp => (hRay p hp.1).1))
      hB (hJ.prod isOpen_univ) (fun p hp => ⟨(show p.1 = 0 from hp.1) ▸ h0,mem_univ _⟩)
      (show ContDiffOn ℝ m initial P from hInitial) hRefC hRef0 hRefV
      (fun n t _ => hRefD n t)
  let A := Ioo (-ε) ε
  let I := Ioo (-δ) (B+δ)
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hδ,add_pos hB hδ⟩
  have hHeader (a : ℝ) (ha : a ∈ A) (n : Space3) (hn : n ∈ N) (t : ℝ) (ht : t ∈ I) :
      (Z ((a,n),t)).1 = ((a,n),t) := by
    let q (s : ℝ) := (Z ((a,n),s)).1 - ((a,n),s)
    have hDer (s : ℝ) (hs : s ∈ I) : HasDerivAt q 0 s := by
      have h₁ : HasDerivAt (fun r => (Z ((a,n),r)).1) (((0,0),1) : ScreenBase) s :=
        ((hODE a ha n hn s hs).2).fst
      have h₂ : HasDerivAt (fun r : ℝ => ((a,n),r)) (((0,0),1) : ScreenBase) s :=
        (hasDerivAt_const s (a,n)).prodMk (hasDerivAt_id' s)
      simpa only [q,sub_self] using h₁.fun_sub h₂
    have hEq := isOpen_Ioo.is_const_of_deriv_eq_zero (convex_Ioo _ _).isPreconnected
      (fun s hs => (hDer s hs).differentiableAt.differentiableWithinAt) (fun s hs => (hDer s hs).deriv) ht h0I
    change (Z ((a,n),t)).1 - ((a,n),t) = (Z ((a,n),0)).1 - ((a,n),0) at hEq
    rw [hInit a ha n hn] at hEq
    exact sub_eq_zero.mp (hEq.trans (sub_self _))
  have hRetain : (A ×ˢ N) ×ˢ I ⊆ D₀ := by
    rintro ⟨⟨a,n⟩,t⟩ ⟨⟨ha,hn⟩,ht⟩
    have hZIn := ((hODE a ha n hn t ht).1 : Z ((a,n),t) ∈ V₀).1
    rwa [hHeader a ha n hn t ht] at hZIn
  have hA : A ⊆ J := by
    intro a ha
    have hn : axis (0 : Axis) ∈ N := hSphere (by
      rw [mem_sphere_zero_iff_norm]
      simp [axis])
    exact (hRetain (show ((a,axis 0),0) ∈ (A ×ˢ N) ×ˢ I from ⟨⟨ha,hn⟩,h0I⟩)).2
  let screen (a : ℝ) (n : Space3) (t : ℝ) : Space3 →L[ℝ] Four :=
    ∑ i : Axis, (EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).smulRight ((Z ((a,n),t)).2 i)
  have hScreenEval (a : ℝ) (n : Space3) (t : ℝ) (v : Space3) :
      screen a n t v = ∑ i : Axis, v i • (Z ((a,n),t)).2 i := by
    simp [screen,ContinuousLinearMap.smulRight_apply]
  refine ⟨ε,hε,δ,hδ,N,hN,hSphere,hNonzero,screen,hA,hRetain.trans inter_subset_left,?_,?_,?_,?_⟩
  · simp_rw [hScreenEval]
    let reassoc (p : (ℝ × Space3 × ℝ) × Space3) : ScreenBase :=
      ((p.1.1,p.1.2.1),p.1.2.2)
    have hReassoc : ContDiff ℝ m reassoc :=
      (contDiff_fst.fst.prodMk contDiff_fst.snd.fst).prodMk contDiff_fst.snd.snd
    have hCols := (hZ.comp (s := (A ×ˢ (N ×ˢ I)) ×ˢ (univ : Set Space3))
      hReassoc.contDiffOn (fun _ hp => ⟨⟨hp.1.1,hp.1.2.1⟩,hp.1.2.2⟩)).snd
    exact ContDiffOn.sum fun i _ =>
      ((EuclideanSpace.proj i : Space3 →L[ℝ] ℝ).contDiff.comp contDiff_snd).contDiffOn.smul
        (contDiffOn_pi.mp hCols i)
  · intro a ha n hn v
    rw [hScreenEval,hInit a ha n hn]
    change (∑ i : Axis, v i • E a (spatialScreen (axis i))) = E a (spatialScreen v)
    rw [← spatialScreen_sum v, map_sum]
    simp only [map_smul]
  · intro a ha n hn t ht v
    have hCol (i : Axis) : HasDerivAt (fun s => (Z ((a,n),s)).2 i)
        (-parallelConnection (g a) (U a n t) (W a n t) ((Z ((a,n),t)).2 i)) t := by
      let col : (Axis → Four) →L[ℝ] Four := ContinuousLinearMap.proj i
      have hd := col.hasFDerivAt.comp_hasDerivAt t ((hODE a ha n hn t ht).2).snd
      have he : (screenField g U W (Z ((a,n),t))).2 i =
          -parallelConnection (g a) (U a n t) (W a n t) ((Z ((a,n),t)).2 i) := by
        unfold screenField
        rw [hHeader a ha n hn t ht]
      simpa only [Function.comp_def,col,ContinuousLinearMap.proj_apply,he] using hd
    have hd : HasDerivAt (fun s => screen a n s v)
        (-connectionAlong (g a) (U a n t) (W a n t) (screen a n t v)) t := by
      simp_rw [hScreenEval, ← parallelConnection_apply, map_sum, map_smul, ← Finset.sum_neg_distrib]
      exact HasDerivAt.fun_sum fun i _ => by
        simpa only [smul_neg] using (hCol i).fun_const_smul (v i)
    have hu : deriv (U a n) t = W a n t :=
      (hRay ((a,n),t) (hRetain ⟨⟨ha,hn⟩,ht⟩).1).2.deriv
    refine ⟨hd,fun i => ?_⟩
    rw [hd.deriv,hu,← connectionAlong_entries]
    simp only [← coordinate_apply,map_neg,neg_add_cancel]
  · intro n hn t ht v
    rw [hScreenEval,hVacZ n hn t ht]
    exact spatialScreen_sum v

end QG.Scalar.Laboratory
