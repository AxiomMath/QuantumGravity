import QG.Scalar.Measurements.Stations.Cells.StationCellSlice
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Support

/-! Strong time jets of radial wave slices on an open time strip. -/

noncomputable section

open Filter MeasureTheory QG.Scalar.Records Set
open scoped ContDiff ENNReal Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

private def wavePathZero (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if 0 < p.2 then f p else 0

private theorem wavePathZero_continuousOn {I : Set ℝ} {f : ℝ × ℝ → ℝ}
    (hc : ContinuousOn f (I ×ˢ Ici 0)) (hz : ∀ t ∈ I, f (t,0) = 0) :
    ContinuousOn (wavePathZero f) (I ×ˢ univ) := by
  let r (p : ℝ × ℝ) := (p.1,max p.2 0)
  have hr : Continuous r := continuous_fst.prodMk (continuous_snd.max continuous_const)
  refine (hc.comp hr.continuousOn (fun p hp => ⟨hp.1,le_max_right p.2 0⟩)).congr ?_
  intro p hp
  by_cases h : 0 < p.2
  · simp [wavePathZero,h,r,max_eq_left h.le]
  · simp [wavePathZero,h,r,max_eq_right (le_of_not_gt h),hz p.1 hp.1]

private theorem wavePathZero_off {R : ℝ} {f : ℝ × ℝ → ℝ} {t x : ℝ}
    (hs : ∀ r : ℝ, R < r → f (t,r) = 0) (hx : x ∉ Icc 0 R) :
    wavePathZero f (t,x) = 0 := by
  by_cases hp : 0 < x
  · have hR : R < x := lt_of_not_ge (fun h => hx ⟨hp.le,h⟩)
    simp [wavePathZero,hp,hs x hR]
  · simp [wavePathZero,hp]

private theorem wavePath_localized {I : Set ℝ} (ho : IsOpen I) {R : ℝ}
    {f : ℝ × ℝ → ℝ} (hf : ContinuousOn f (I ×ˢ Ici 0)) (hz : ∀ s ∈ I, f (s,0) = 0)
    (hs : ∀ s ∈ I, ∀ x : ℝ, R < x → f (s,x) = 0)
    {β : ℝ → ℝ} (hβ : Continuous β) (hβc : HasCompactSupport β) (hβI : tsupport β ⊆ I) :
    Continuous (fun p : ℝ × ℝ => β p.1 * wavePathZero f p) ∧
      HasCompactSupport (fun p : ℝ × ℝ => β p.1 * wavePathZero f p) := by
  let h (p : ℝ × ℝ) := β p.1 * wavePathZero f p
  have hC : Continuous h := continuous_iff_continuousAt.mpr fun p => by
    by_cases hp : p.1 ∈ I
    · exact (hβ.comp continuous_fst).continuousAt.mul
        ((wavePathZero_continuousOn hf hz).continuousAt
          ((ho.prod isOpen_univ).mem_nhds ⟨hp,mem_univ _⟩))
    · have hOff : β =ᶠ[𝓝 p.1] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun hp' => hp (hβI hp'))
      have hGerm : h =ᶠ[𝓝 p] (fun _ => 0) := by
        filter_upwards [hOff.comp_tendsto continuous_fst.continuousAt] with q hq
        change β q.1 = 0 at hq
        simp [h,hq]
      exact continuousAt_const.congr_of_eventuallyEq hGerm
  have hBox : IsCompact (tsupport β ×ˢ Icc 0 R) := hβc.prod isCompact_Icc
  refine ⟨hC,hBox.of_isClosed_subset (isClosed_tsupport h) (closure_minimal ?_ hBox.isClosed)⟩
  intro p hp
  change β p.1 * wavePathZero f p ≠ 0 at hp
  have hpβ : p.1 ∈ tsupport β := subset_closure fun hzero => hp (by rw [hzero,zero_mul])
  refine ⟨hpβ,?_⟩
  by_contra hx
  exact hp (by rw [wavePathZero_off (hs p.1 (hβI hpβ)) hx,mul_zero])

private theorem wavePath_bump {I : Set ℝ} (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) :
    ∃ β : ℝ → ℝ, ContDiff ℝ 1 β ∧ HasCompactSupport β ∧ tsupport β ⊆ I ∧ β =ᶠ[𝓝 t] 1 := by
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds ht)
  let β : ContDiffBump t := ⟨ε/4,ε/2,by positivity,by linarith⟩
  refine ⟨β,β.contDiff,β.hasCompactSupport,?_,β.eventuallyEq_one⟩
  rw [β.tsupport_eq]
  exact (Metric.closedBall_subset_ball (by change ε/2 < ε; linarith)).trans hBall

private theorem wavePath_pointwise_deriv {I : Set ℝ} {f g : ℝ × ℝ → ℝ}
    (hd : ∀ t ∈ I, ∀ x : ℝ, 0 < x → HasDerivAt (fun s => f (s,x)) (g (t,x)) t)
    {β : ℝ → ℝ} (hβ : ContDiff ℝ 1 β) (hβI : tsupport β ⊆ I) (x t : ℝ) :
    HasDerivAt (fun s => β s * wavePathZero f (s,x))
      (deriv β t * wavePathZero f (t,x) + β t * wavePathZero g (t,x)) t := by
  by_cases ht : t ∈ I
  · by_cases hx : 0 < x
    · simpa only [wavePathZero,ite_eq_left hx] using
        ((hβ.differentiable one_ne_zero t).hasDerivAt.fun_mul (hd t ht x hx))
    · simpa only [wavePathZero,ite_eq_right hx,mul_zero,zero_add] using (hasDerivAt_const t (0:ℝ))
  · have hOff : t ∉ tsupport β := fun ht' => ht (hβI ht')
    have hβZero : β =ᶠ[𝓝 t] 0 := notMem_tsupport_iff_eventuallyEq.mp hOff
    have htZero : β t = 0 := hβZero.eq_of_nhds
    have hGerm : (fun s => β s * wavePathZero f (s,x)) =ᶠ[𝓝 t] (fun _ => 0) :=
      hβZero.mono fun s hs => by
        change β s = 0 at hs
        simp [hs]
    simpa only [deriv_of_notMem_tsupport hOff,htZero,zero_mul,zero_add] using
      (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq hGerm

theorem stationWavePath {I : Set ℝ} (ho : IsOpen I) {R : ℝ} {d : ℕ}
    {F : ℕ → ℝ × ℝ → ℝ}
    (hc : ∀ j ≤ d, ContinuousOn (F j) (I ×ˢ Ici 0))
    (hz : ∀ j ≤ d, ∀ t ∈ I, F j (t,0) = 0)
    (hs : ∀ j ≤ d, ∀ t ∈ I, ∀ x : ℝ, R < x → F j (t,x) = 0)
    (hd : ∀ j < d, ∀ t ∈ I, ∀ x : ℝ, 0 < x →
      HasDerivAt (fun s => F j (s,x)) (F (j+1) (t,x)) t) :
    ∃ U : ℕ → ℝ → Lp ℝ 2 (volume : Measure ℝ), ∀ j ≤ d,
      ContinuousOn (U j) I ∧
      (∀ t ∈ I, ⇑(U j t) =ᵐ[volume] fun x => if 0 < x then F j (t,x) else 0) ∧
      (j < d → ∀ t ∈ I, HasDerivAt (U j) (U (j+1) t) t) := by
  classical
  have hSlice (j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : t ∈ I) :
      Continuous (fun x => wavePathZero (F j) (t,x)) := by
    rw [← continuousOn_univ]
    exact (wavePathZero_continuousOn (hc j hj) (hz j hj)).comp
      (continuous_const.prodMk continuous_id).continuousOn (fun _ _ => ⟨ht,mem_univ _⟩)
  let U (j : ℕ) (t : ℝ) : Lp ℝ 2 (volume : Measure ℝ) :=
    if h : j ≤ d ∧ t ∈ I then
      compactSliceLp (S := Icc 0 R) isCompact_Icc (hSlice j h.1 t h.2)
        (fun _ hx => wavePathZero_off (hs j h.1 t h.2) hx)
    else 0
  have hU (j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : t ∈ I) :
      ⇑(U j t) =ᵐ[volume] fun x => wavePathZero (F j) (t,x) := by
    simp only [U,dite_eq_left (show j ≤ d ∧ t ∈ I from ⟨hj,ht⟩)]
    exact compactSliceLp_ae _ _ _
  have hAt (j : ℕ) (hj : j ≤ d) (t : ℝ) (ht : t ∈ I) :
      ContinuousAt (U j) t ∧ (j < d → HasDerivAt (U j) (U (j+1) t) t) := by
    obtain ⟨β,hβ,hβc,hβI,hOne⟩ := wavePath_bump ho ht
    have hOne' : ∀ᶠ s in 𝓝 t, β s = 1 := hOne
    obtain ⟨hCont,hCompact⟩ :=
      wavePath_localized ho (hc j hj) (hz j hj) (hs j hj) hβ.continuous hβc hβI
    obtain ⟨W,hWCont,_,hW,hDer⟩ := stationCellSlice hCont hCompact
    have hAgree : U j =ᶠ[𝓝 t] W := by
      filter_upwards [ho.eventually_mem ht,hOne'] with s hsI hs1
      apply Lp.ext
      have hEq : (fun x => wavePathZero (F j) (s,x)) =ᵐ[volume]
          fun x => β s * wavePathZero (F j) (s,x) :=
        Eventually.of_forall fun x => by simp only [hs1,one_mul]
      exact (hU j hj s hsI).trans (hEq.trans (hW s).symm)
    refine ⟨hWCont.continuousAt.congr_of_eventuallyEq hAgree,?_⟩
    intro hj'
    have hNext : j+1 ≤ d := Nat.succ_le_of_lt hj'
    let G (p : ℝ × ℝ) := deriv β p.1 * wavePathZero (F j) p + β p.1 * wavePathZero (F (j+1)) p
    obtain ⟨hCont₁,hCompact₁⟩ := wavePath_localized ho (hc j hj) (hz j hj) (hs j hj)
      hβ.continuous_deriv_one hβc.deriv (tsupport_deriv_subset.trans hβI)
    obtain ⟨hCont₂,hCompact₂⟩ := wavePath_localized ho (hc (j+1) hNext) (hz (j+1) hNext)
      (hs (j+1) hNext) hβ.continuous hβc hβI
    have hGCont : Continuous G := hCont₁.add hCont₂
    have hGCompact : HasCompactSupport G := hCompact₁.add hCompact₂
    obtain ⟨V,_,_,hV,_⟩ := stationCellSlice hGCont hGCompact
    have ht1 : β t = 1 := hOne.eq_of_nhds
    have ht0 : deriv β t = 0 := ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq hOne).deriv
    have hDerivative : V t = U (j+1) t := by
      apply Lp.ext
      have hEq : (fun x => G (t,x)) =ᵐ[volume] fun x => wavePathZero (F (j+1)) (t,x) :=
        Eventually.of_forall fun x => by simp [G,ht1,ht0]
      exact (hV t).trans (hEq.trans (hU (j+1) hNext t ht).symm)
    have hD := hDer G V hGCont hGCompact hV (wavePath_pointwise_deriv (hd j hj') hβ hβI) t
    rw [hDerivative] at hD
    exact hD.congr_of_eventuallyEq hAgree
  exact ⟨U,fun j hj => ⟨fun t ht => (hAt j hj t ht).1.continuousWithinAt,
    hU j hj,fun hj' t ht => (hAt j hj t ht).2 hj'⟩⟩

end QG.Scalar.Measurements.Stations
