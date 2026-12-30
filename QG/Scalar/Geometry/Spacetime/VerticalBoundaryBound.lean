import QG.Scalar.Geometry.Spacetime.VerticalCompactBound
import QG.Scalar.Geometry.Spacetime.VerticalCompactPaths

/-! Uniform bounds for the Jacobians of a paired sequence in an identification. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment QG.Scalar.Fields Gauge

private theorem eventually_time_interval {I : Set ℝ} (hI : IsOpen I) (hO : OrdConnected I)
    {m t : ℝ} (hm : m ∈ I) (ht : t ∈ I) {f : ℕ → ℝ} (hf : Tendsto f atTop (𝓝 t)) :
    ∃ a b, Icc a b ⊆ I ∧ m ∈ Icc a b ∧ ∀ᶠ n in atTop, f n ∈ Icc a b := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hI t ht
  have hd : 0 < ε / 2 := by positivity
  have hl : t - ε/2 ∈ I := hball (by rw [mem_ball, Real.dist_eq]; rw [abs_sub_comm]; simp [abs_of_pos hd]; linarith)
  have hr : t + ε/2 ∈ I := hball (by rw [mem_ball, Real.dist_eq]; simp [abs_of_pos hd]; linarith)
  refine ⟨min m (t-ε/2),max m (t+ε/2),?_,⟨min_le_left _ _,le_max_left _ _⟩,?_⟩
  · have hl' : min m (t-ε/2) ∈ I := (min_choice m (t-ε/2)).elim
      (fun h => h.symm ▸ hm) (fun h => h.symm ▸ hl)
    have hr' : max m (t+ε/2) ∈ I := (max_choice m (t+ε/2)).elim
      (fun h => h.symm ▸ hm) (fun h => h.symm ▸ hr)
    exact hO.out hl' hr'
  · filter_upwards [hf.eventually (Metric.ball_mem_nhds t hd)] with n hn
    change dist (f n) t < ε/2 at hn
    rw [Real.dist_eq, abs_lt] at hn
    exact ⟨(min_le_right _ _).trans (by linarith only [hn.1]),
      (show f n ≤ t+ε/2 by linarith only [hn.2]).trans (le_max_right _ _)⟩

private theorem eventually_norm_bound {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E} {a : E} (hf : Tendsto f atTop (𝓝 a)) :
    ∀ᶠ n in atTop, ‖f n‖ ≤ ‖a‖ + 1 := by
  have h := (continuous_norm.continuousAt.tendsto.comp hf).eventually
    (isOpen_Iio.mem_nhds (lt_add_one ‖a‖))
  exact h.mono fun _ hn => hn.le

set_option maxHeartbeats 1000000 in
/-- For paired sequences with limits inside both original strips and with
the source limit in its original relative development, Jacobians are
eventually bounded uniformly in Frobenius norm. -/
theorem Identification.eventually_jacobian_bound {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hIA : OrdConnected A.times) (hIB : OrdConnected B.times)
    (hVert : ∀ p : Four, p.1 ∈ A.times → metricPair (A.metric p) (1,0) (1,0) < 0)
    (hADMA : ∀ p : Four, p.1 ∈ A.times →
      ∃ (h : Mat3) (N : ℝ) (V : Space3), h.PosDef ∧ 0 < N ∧
        A.metric p = assemble h N (fun i => V i))
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {C : ℝ} (hC : 0 ≤ C) (hspeed : CausalSpeedBound B C)
    {p : ℕ → Four} {u v : Four} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u)) (hv : Tendsto (F.toFun ∘ p) atTop (𝓝 v))
    (huD : u ∈ A.domain O) (hvT : v.1 ∈ B.times) :
    ∃ R, ∀ᶠ n in atTop, ‖jacobian F.toFun (p n)‖ ≤ R := by
  let P := OpenComparison.ofIdentification F
  have hS : ∀ q ∈ F.source, q.1 ∈ A.times := fun _ hq => (interior_subset (F.source_domain.inside hq)).1
  have hT : ∀ q ∈ F.target, q.1 ∈ B.times := fun _ hq => (interior_subset (F.target_domain.inside hq)).1
  have hV : VerticalCausality A := fun q hq => (hVert q hq).le
  have hFuture : ∀ q ∈ F.source, ∀ w : Four, 0 ≤ w.1 →
      metricPair (A.metric q) w w ≤ 0 → 0 ≤ (fderiv ℝ F.toFun q w).1 := by
    intro q hq w hwt hw
    obtain ⟨h,N,V,hh,hN,he⟩ := hADMA q (hS q hq)
    exact P.closed_future_of_ADM hq (Matrix.isHermitian_iff_isSymm.mp hh.1) hN V he w hwt hw
  have huDev := (interior_subset huD : u ∈ development A.metric A.times A.time O)
  have huO : u.2 ∈ O := huDev.2 u.2 ((le_total A.time u.1).imp
    (fun h => vertical_reaches hIA hV A.time_mem huDev.1 h u.2)
    (fun h => vertical_reaches hIA hV huDev.1 A.time_mem h u.2))
  have hm : (A.time,u.2) ∈ P.source := F.source_domain.slice _ huO
  have hmark : Tendsto (fun n => (A.time,(p n).2)) atTop (𝓝 (A.time,u.2)) :=
    tendsto_const_nhds.prodMk_nhds hu.snd_nhds
  obtain ⟨a,b,hab,ham,hap⟩ := eventually_time_interval hA.times_open hIA A.time_mem huDev.1 hu.fst_nhds
  obtain ⟨d,e,hde,hdm,hdp⟩ := eventually_time_interval hB.times_open hIB B.time_mem hvT hv.fst_nhds
  let KA := Icc a b ×ˢ closedBall (0 : Space3) (‖u.2‖ + 1)
  let KB := Icc d e ×ˢ closedBall (0 : Space3) (‖v.2‖ + 1 + C * (e-d))
  obtain ⟨M,hM,hMA⟩ := hA.exists_connection_bound (K := KA)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) (fun _ hq => hab hq.1)
  obtain ⟨N,hN,hMB⟩ := hB.exists_connection_bound (K := KB)
    (isCompact_Icc.prod (isCompact_closedBall _ _)) (fun _ hq => hde hq.1)
  let D := M * (b-a) + 4 * N * max 1 C * (e-d)
  let J₀ := ‖jacobian F.toFun (A.time,u.2)‖ + 1
  refine ⟨Real.exp D * J₀,?_⟩
  have hJ₀ := eventually_norm_bound ((P.jacobian_continuousAt hm).tendsto.comp hmark)
  filter_upwards [hap,hdp,eventually_norm_bound hu.snd_nhds,eventually_norm_bound hv.snd_nhds,hJ₀]
    with n han hbn hpa hpb hJn
  let q := p n
  let Y : ℝ → Four := fun s => F.toFun (s,q.2)
  change (F.toFun q).1 ∈ Icc d e at hbn
  change ‖(F.toFun q).2‖ ≤ ‖v.2‖ + 1 at hpb
  let l := min A.time q.1
  let r := max A.time q.1
  have hlr : l ≤ r := (min_le_left _ _).trans (le_max_left _ _)
  have hSubA : uIcc A.time q.1 ⊆ Icc a b := (uIcc_subset_Icc ham han)
  have hSubB : uIcc B.time (F.toFun q).1 ⊆ Icc d e := (uIcc_subset_Icc hdm hbn)
  obtain ⟨_,hPath⟩ := Identification.vertical_trace_closed F hIA hV (hp n)
  have hY (s) (hs : s ∈ Icc l r) := Identification.vertical_image_containment F hIA hV hFuture hC hspeed (hp n) hs
  have hPathA (s) (hs : s ∈ Icc l r) : (s,q.2) ∈ KA :=
    ⟨hSubA hs, by simpa only [mem_closedBall, dist_zero_right] using hpa⟩
  have hPathB (s) (hs : s ∈ Icc l r) : Y s ∈ KB := by
    have habs : |(F.toFun q).1 - B.time| ≤ e-d := abs_le.mpr
      ⟨by linarith only [hbn.1,hdm.2], by linarith only [hbn.2,hdm.1]⟩
    have hdiff : ‖(Y s).2 - (F.toFun q).2‖ ≤ C * (e-d) :=
      (hY s hs).2.trans (mul_le_mul_of_nonneg_left habs hC)
    refine ⟨hSubB (hY s hs).1, ?_⟩
    rw [mem_closedBall, dist_zero_right]
    calc
      ‖(Y s).2‖ = ‖((Y s).2 - (F.toFun q).2) + (F.toFun q).2‖ := by rw [sub_add_cancel]
      _ ≤ ‖(Y s).2 - (F.toFun q).2‖ + ‖(F.toFun q).2‖ := norm_add_le _ _
      _ ≤ _ := by linarith only [hdiff,hpb]
  have hbnd := P.vertical_jacobian_bound hA hB hS hT (fun q hq => hBs q (hT q hq))
    hVert hspeed hN hlr hPath (fun s hs => hMA _ (hPathA s hs) 0)
      (fun s hs i => hMB _ (hPathB s hs) i)
  have hΔA : r-l ≤ b-a := by
    have h₁ := (hSubA (show l ∈ Icc l r from ⟨le_rfl,hlr⟩)).1
    have h₂ := (hSubA (show r ∈ Icc l r from ⟨hlr,le_rfl⟩)).2
    linarith only [h₁,h₂]
  have hΔB : (Y r).1 - (Y l).1 ≤ e-d := by
    have h₁ := (hPathB l ⟨le_rfl,hlr⟩).1.1
    have h₂ := (hPathB r ⟨hlr,le_rfl⟩).1.2
    linarith only [h₁,h₂]
  have hD : M * (r-l) + 4 * N * max 1 C * ((Y r).1 - (Y l).1) ≤ D :=
    add_le_add (mul_le_mul_of_nonneg_left hΔA hM) (mul_le_mul_of_nonneg_left hΔB (by positivity))
  have hbnd' : ‖jacobian F.toFun q‖ ≤
      Real.exp (M * (r-l) + 4 * N * max 1 C * ((Y r).1 - (Y l).1)) *
        ‖jacobian F.toFun (A.time,q.2)‖ := by
    have heta : (q.1,(p n).2) = q := Prod.ext rfl rfl
    rcases le_total A.time q.1 with h | h
    · simpa only [P,OpenComparison.ofIdentification,l,r,Y,min_eq_left h,max_eq_right h,heta]
        using hbnd.1
    · simpa only [P,OpenComparison.ofIdentification,l,r,Y,min_eq_right h,max_eq_left h,heta]
        using hbnd.2
  exact hbnd'.trans (mul_le_mul (Real.exp_le_exp.mpr hD) hJn (norm_nonneg _) (Real.exp_pos _).le)

end QG.Scalar.Geometry
