import QG.Scalar.Geometry.Spacetime.VerticalBoundaryODE
import QG.Scalar.Geometry.Spacetime.ConnectedODEUniqueness
import QG.Scalar.Geometry.Spacetime.BoundaryVerticalAccess
import QG.Scalar.Geometry.Spacetime.VerticalCompactPaths

/-! Extension of the state of an identification from an interior anchor slice. -/

noncomputable section
open Filter Set Matrix Metric
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open QG.ScalarModel QG.Canonical.CommonDevelopment Gauge

/-- The initial-value law for a local vertical transport flow. -/
def VerticalFlowOn (A B : Wait) (S : Set VerticalState) (T : Set ℝ)
    (Φ : VerticalState × ℝ → VerticalState) : Prop :=
  ∀ w ∈ S, Φ (w,0) = w ∧ ∀ t ∈ T,
    HasDerivAt (fun t' => Φ (w,t')) (verticalTransportField A B (Φ (w,t))) t

private theorem OpenComparison.verticalState_continuousAt {A B : Wait}
    (F : OpenComparison A B) {p : Four} (hp : p ∈ F.source) :
    ContinuousAt F.verticalState p :=
  continuous_id.continuousAt.prodMk
    (((F.smooth 1).1.continuousOn.continuousAt (F.source_open.mem_nhds hp)).prodMk
      (F.jacobian_continuousAt hp))

private theorem OpenComparison.verticalState_flow_eq {c : Constants} {A B : Wait}
    (F : OpenComparison A B) (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hAt : ∀ p ∈ F.source, p.1 ∈ A.times)
    (hBt : ∀ q ∈ F.target, q.1 ∈ B.times)
    (hBs : ∀ q ∈ F.target, (B.metric q)ᵀ = B.metric q)
    {S : Set VerticalState} {T : Set ℝ} {Φ : VerticalState × ℝ → VerticalState}
    (hT : IsOpen T) (hFlow : VerticalFlowOn A B S T Φ)
    {a b : ℝ} {r : Space3} (hPath : ∀ s ∈ uIcc a b, (s,r) ∈ F.source)
    (hStart : F.verticalState (a,r) ∈ S) (hTime : ∀ s ∈ uIcc a b, s-a ∈ T) :
    F.verticalState (b,r) = Φ (F.verticalState (a,r),b-a) := by
  let f := fun s : ℝ => F.verticalState (s,r)
  let g := fun s : ℝ => Φ (f a,s-a)
  have hF (s) (hs : s ∈ uIcc a b) :
      ∀ᶠ t in 𝓝 s, HasDerivAt f (verticalTransportField A B (f t)) t := by
    have hN : ∀ᶠ t : ℝ in 𝓝 s, (t,r) ∈ F.source :=
      (continuous_id.prodMk continuous_const).continuousAt.tendsto.eventually
        (F.source_open.mem_nhds (hPath s hs))
    exact hN.mono fun t ht => F.verticalState_hasDerivAt hA hB hAt hBt hBs ht
  have hG (s) (hs : s ∈ uIcc a b) :
      ∀ᶠ t in 𝓝 s, HasDerivAt g (verticalTransportField A B (g t)) t := by
    have hN : ∀ᶠ t : ℝ in 𝓝 s, t-a ∈ T :=
      (continuous_id.sub continuous_const).continuousAt.tendsto.eventually (hT.mem_nhds (hTime s hs))
    filter_upwards [hN] with t ht
    have hd : HasDerivAt (fun x : ℝ => x-a) 1 t := (hasDerivAt_id t).sub_const a
    have h := ((hFlow _ hStart).2 (t-a) ht).scomp t hd
    change HasDerivAt g (1 • verticalTransportField A B (g t)) t at h
    rw [one_smul] at h
    exact h
  have hf (s) (hs : s ∈ uIcc a b) :
      ContDiffAt ℝ 1 (verticalTransportField A B) (f s) :=
    verticalTransportField_contDiffAt hA hB 1 (hAt _ (hPath s hs)) (hBt _ (F.maps (hPath s hs)))
  have hInit : f a = g a := by rw [show g a = Φ (f a,0) by simp [g], (hFlow _ hStart).1]
  exact ode_eqOn_of_preconnected isPreconnected_uIcc hF hG (fun s hs _ => hf s hs)
    left_mem_uIcc hInit right_mem_uIcc

private theorem offset_in_interval {a b t τ : ℝ} (hτ : 0 < τ)
    (hab : |b-a| < τ) (ht : t ∈ uIcc a b) : t-a ∈ Ioo (-τ) τ := by
  rw [mem_uIcc] at ht
  rw [abs_lt] at hab
  exact ht.elim (fun h => ⟨by linarith only [h.1,hτ],by linarith only [h.2,hab.2]⟩)
    (fun h => ⟨by linarith only [h.1,hab.1],by linarith only [h.2,hτ]⟩)

set_option maxHeartbeats 2000000 in
/-- A joint local flow and a paired state limit give a continuous extension
of the image and Jacobian. Every new value is read from one fixed interior
anchor slice. The formula carries any additional regularity of the flow. -/
theorem Identification.vertical_boundary_extension_of_flow {c : Constants} {A B : Wait}
    {O O' : Set Space3} {σ : SliceIdentification O O'} (F : Identification A B σ)
    (hA : SolvedWait c A) (hB : SolvedWait c B)
    (hIA : OrdConnected A.times)
    (hVert : ∀ q : Four, q.1 ∈ A.times → metricPair (A.metric q) (1,0) (1,0) < 0)
    (hBs : ∀ q : Four, q.1 ∈ B.times → (B.metric q)ᵀ = B.metric q)
    {p : ℕ → Four} {u : Four} {z : VerticalState} (hp : ∀ n, p n ∈ F.source)
    (hu : Tendsto p atTop (𝓝 u))
    (hz : Tendsto (fun n => (OpenComparison.ofIdentification F).verticalState (p n)) atTop (𝓝 z))
    (huD : u ∈ A.domain O) (huOut : u ∉ F.source)
    {ρ τ : ℝ} (hρ : 0 < ρ) (hτ : 0 < τ) {Φ : VerticalState × ℝ → VerticalState}
    (hΦ : VerticalFlowOn A B (ball z ρ) (Ioo (-τ) τ) Φ)
    (hΦC : ContinuousOn Φ (ball z ρ ×ˢ Ioo (-τ) τ)) :
    ∃ a : ℝ, ∃ U : Set Four, IsOpen U ∧ u ∈ U ∧
      let P := OpenComparison.ofIdentification F
      let W := fun q : Four => (P.verticalState (a,q.2),q.1-a)
      (∀ q ∈ U, (a,q.2) ∈ F.source) ∧ MapsTo W U (ball z ρ ×ˢ Ioo (-τ) τ) ∧
        EqOn (Φ ∘ W) P.verticalState (U ∩ F.source) ∧ (Φ ∘ W) u = z := by
  let P := OpenComparison.ofIdentification F
  let I := Ioo (-τ) τ
  let S := ball z ρ
  have hAt : ∀ q ∈ P.source, q.1 ∈ A.times := fun q hq =>
    (interior_subset (F.source_domain.inside hq)).1
  have hBt : ∀ q ∈ P.target, q.1 ∈ B.times := fun q hq =>
    (interior_subset (F.target_domain.inside hq)).1
  have hBsym : ∀ q ∈ P.target, (B.metric q)ᵀ = B.metric q := fun q hq => hBs q (hBt q hq)
  have hV : VerticalCausality A := fun q hq => (hVert q hq).le
  obtain ⟨hneq,hPast,hNext⟩ := Identification.vertical_access_to_exterior_limit F hA hIA hVert hp hu huD huOut
  have hzS : z ∈ S := mem_ball_self hρ
  have h0I : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hτ,hτ⟩
  have hz0 : Φ (z,0) = z := (hΦ z hzS).1
  have hΦ0 := hΦC.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
    (show (z,(0 : ℝ)) ∈ S ×ˢ I from ⟨hzS,h0I⟩))
  have hΦz : ContinuousAt (fun t : ℝ => Φ (z,t)) 0 :=
    hΦ0.comp_of_eq (continuous_const.prodMk continuous_id).continuousAt rfl
  obtain ⟨η,hη,hNear⟩ := Metric.eventually_nhds_iff.mp
    (hΦz.tendsto.eventually (hz0.symm ▸ isOpen_ball.mem_nhds hzS))
  let ε := min (η/2) (min (τ/2) (|u.1-A.time|/2))
  have heps : 0 < ε := lt_min (half_pos hη) (lt_min (half_pos hτ) (half_pos (abs_pos.mpr (sub_ne_zero.mpr hneq))))
  have hεη : ε < η := (min_le_left _ _).trans_lt (half_lt_self hη)
  have hετ : ε < τ := ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hτ)
  have hεd : ε < |u.1-A.time| := ((min_le_right _ _).trans (min_le_right _ _)).trans_lt
    (half_lt_self (abs_pos.mpr (sub_ne_zero.mpr hneq)))
  let a := if A.time < u.1 then u.1-ε else u.1+ε
  have ha : (A.time ≤ a ∧ a < u.1) ∨ (u.1 < a ∧ a ≤ A.time) := by
    rcases lt_or_gt_of_ne hneq with h | h
    · rw [abs_of_neg (sub_neg.mpr h)] at hεd
      have ha' : a = u.1+ε := ite_eq_right (not_lt_of_ge h.le)
      exact Or.inr ⟨by rw [ha']; linarith only [heps], by rw [ha']; linarith only [hεd]⟩
    · rw [abs_of_pos (sub_pos.mpr h)] at hεd
      have ha' : a = u.1-ε := ite_eq_left h
      exact Or.inl ⟨by rw [ha']; linarith only [hεd], by rw [ha']; linarith only [heps]⟩
  have hεabs : |a-u.1| = ε := by
    dsimp [a]
    split
    · rw [show u.1-ε-u.1 = -ε by ring, abs_neg, abs_of_nonneg heps.le]
    · rw [show u.1+ε-u.1 = ε by ring, abs_of_nonneg heps.le]
  have haU : (a,u.2) ∈ P.source := ha.elim (fun h => hPast a h.1 h.2) (fun h => hNext a h.1 h.2)
  let Day := {t : ℝ | (A.time ≤ a ∧ a < t) ∨ (t < a ∧ a ≤ A.time)}
  have hDay : Day ∈ 𝓝 u.1 := by
    rcases ha with ha | ha
    · exact mem_of_superset (Ioi_mem_nhds ha.2) (fun _ ht => Or.inl ⟨ha.1,ht⟩)
    · exact mem_of_superset (Iio_mem_nhds ha.1) (fun _ ht => Or.inr ⟨ht,ha.2⟩)
  have hTrace (q : Four) (hq : q ∈ F.source) (hqd : q.1 ∈ Day) :
      ∀ t ∈ uIcc a q.1, (t,q.2) ∈ P.source := by
    have haq : a ∈ uIcc A.time q.1 :=
      hqd.elim (fun h => mem_uIcc_of_le h.1 h.2.le) (fun h => mem_uIcc_of_ge h.1.le h.2)
    exact fun t ht => (Identification.vertical_trace_closed F hIA hV hq).2 t
      (uIcc_subset_uIcc haq right_mem_uIcc ht)
  have hSE : Tendsto (fun n => (P.verticalState (p n),a-(p n).1)) atTop (𝓝 (z,a-u.1)) :=
    hz.prodMk_nhds (tendsto_const_nhds.sub hu.fst_nhds)
  have haI : a-u.1 ∈ I := abs_lt.mp (hεabs.trans_lt hετ)
  have hΦE : Tendsto (fun n => Φ (P.verticalState (p n),a-(p n).1)) atTop (𝓝 (Φ (z,a-u.1))) :=
    (hΦC.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds
      (show (z,a-u.1) ∈ S ×ˢ I from ⟨hzS,haI⟩))).tendsto.comp hSE
  have hAnchorT : Tendsto (fun n => P.verticalState (a,(p n).2)) atTop (𝓝 (P.verticalState (a,u.2))) :=
    (P.verticalState_continuousAt haU).tendsto.comp (tendsto_const_nhds.prodMk_nhds hu.snd_nhds)
  have hEventually :
      (fun n => P.verticalState (a,(p n).2)) =ᶠ[atTop] (fun n => Φ (P.verticalState (p n),a-(p n).1)) := by
    filter_upwards [hu.fst_nhds.eventually hDay,
      hSE.eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds
        (show (z,a-u.1) ∈ S ×ˢ I from ⟨hzS,haI⟩))] with n hn hSEn
    have he (t : ℝ) (ht : t ∈ uIcc (p n).1 a) : (t,(p n).2) ∈ P.source := by
      rw [uIcc_comm (p n).1 a] at ht
      exact hTrace (p n) (hp n) hn t ht
    exact P.verticalState_flow_eq hA hB hAt hBt hBsym isOpen_Ioo hΦ he hSEn.1
      (fun t ht => offset_in_interval hτ (abs_lt.mpr hSEn.2) ht)
  have hAnchorEq := tendsto_nhds_unique_of_eventuallyEq hAnchorT hΦE hEventually
  have hAnchorS : P.verticalState (a,u.2) ∈ S := by
    rw [hAnchorEq]
    have hdist : dist (a-u.1) 0 < η := by
      rw [dist_zero_right, Real.norm_eq_abs, hεabs]
      exact hεη
    simpa only [S, mem_ball, hz0] using hNear hdist
  let anchor := fun q : Four => (a,q.2)
  let W := fun q : Four => (P.verticalState (anchor q),q.1-a)
  have hAnchorC : Continuous anchor := continuous_const.prodMk continuous_snd
  have hW : ContinuousAt W u :=
    ((P.verticalState_continuousAt haU).comp_of_eq (f := anchor) hAnchorC.continuousAt rfl).prodMk
      (continuous_fst.sub continuous_const).continuousAt
  have huW : W u ∈ S ×ˢ I := ⟨hAnchorS,abs_lt.mp (by rw [abs_sub_comm,hεabs]; exact hετ)⟩
  have hN : ∀ᶠ q : Four in 𝓝 u, anchor q ∈ F.source ∧ W q ∈ S ×ˢ I ∧ q.1 ∈ Day :=
    (hAnchorC.continuousAt.tendsto.eventually (F.source_domain.isOpen.mem_nhds haU)).and
      ((hW.tendsto.eventually ((isOpen_ball.prod isOpen_Ioo).mem_nhds huW)).and
        (continuous_fst.continuousAt.tendsto.eventually hDay))
  obtain ⟨U,hsub,hU,huU⟩ := _root_.mem_nhds_iff.mp hN
  have hEq : EqOn (Φ ∘ W) P.verticalState (U ∩ F.source) := by
    intro q hq
    have hqu := hsub hq.1
    have hStep := P.verticalState_flow_eq hA hB hAt hBt hBsym isOpen_Ioo hΦ
      (hTrace q hq.2 hqu.2.2) hqu.2.1.1 (fun t ht => offset_in_interval hτ (abs_lt.mpr hqu.2.1.2) ht)
    exact hStep.symm
  refine ⟨a,U,hU,huU,fun q hq => (hsub hq).1,fun q hq => (hsub hq).2.1,hEq,?_⟩
  apply tendsto_nhds_unique_of_eventuallyEq
    (((hΦC.continuousAt ((isOpen_ball.prod isOpen_Ioo).mem_nhds huW)).comp hW).tendsto.comp hu) hz
  exact (hu.eventually (hU.mem_nhds huU)).mono fun n hn => hEq ⟨hn,hp n⟩

end QG.Scalar.Geometry
