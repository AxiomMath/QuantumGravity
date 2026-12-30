import QG.Scalar.Fields.Peierls.WaitJets

/-! Compact common observations and a uniform offset ball on the actual waits. -/

noncomputable section
open Filter Set
open scoped Topology ContDiff

namespace QG.Scalar.Fields.WaitParam
open ScalarModel Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet ReadingOrbit WaitJets

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2100000

variable {c : Constants} {C : Chart c} {e : Canonical.Evolution C}
variable {n i : ℕ} {K : Set (HistoryParameters n)} {J : Set Four}

private theorem wait_continuous (hi : i < n) :
    Continuous (fun p : HistoryParameters n => waitTime (List.ofFn p) i) := by
  have he (p : HistoryParameters n) : waitTime (List.ofFn p) i = (p ⟨i,hi⟩).2 := by
    simp [waitTime, List.getElem?_eq_getElem (by simpa using hi : i < (List.ofFn p).length)]
  simp_rw [he]
  exact continuous_snd.comp (continuous_apply (⟨i,hi⟩ : Fin n))

private theorem exists_offset_ball (hK : IsCompact K) (hJ : IsCompact J) (hi : i < n)
    (hinside : ∀ q ∈ K ×ˢ J, q.2.1 ∈ ScalarModel.interior (List.ofFn q.1) i) :
    ∃ ρ > (0 : ℝ), ∀ q ∈ (K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) ρ,
      (q.1.2 + q.2).1 ∈ ScalarModel.interior (List.ofFn q.1.1) i := by
  rcases Set.eq_empty_or_nonempty (K ×ˢ J) with he | hne
  · exact ⟨1, zero_lt_one, fun q hq => False.elim (by
      have h := hq.1
      rw [he] at h
      exact h)⟩
  let w := fun q : HistoryParameters n × Four => waitTime (List.ofFn q.1) i
  let t := fun q : HistoryParameters n × Four => q.2.1
  let gap := fun q => min (t q - min 0 (w q)) (max 0 (w q) - t q)
  have hw : Continuous w := (wait_continuous hi).comp continuous_fst
  have ht : Continuous t := continuous_fst.comp continuous_snd
  have hgap : Continuous gap := (ht.sub (continuous_const.min hw)).min
    ((continuous_const.max hw).sub ht)
  have hpos (q) (hq : q ∈ K ×ˢ J) : 0 < gap q := by
    have hu := hinside q hq
    exact lt_min (sub_pos.mpr hu.1) (sub_pos.mpr hu.2)
  obtain ⟨q₀, hq₀, hmin⟩ := (hK.prod hJ).exists_isMinOn hne hgap.continuousOn
  refine ⟨gap q₀ / 2, half_pos (hpos q₀ hq₀), fun q hq => ?_⟩
  have hl := (hmin hq.1).trans (min_le_left (t q.1 - min 0 (w q.1)) _)
  have hr := (hmin hq.1).trans (min_le_right _ (max 0 (w q.1) - t q.1))
  have hb : |q.2.1| ≤ gap q₀ / 2 := by
    rw [← Real.norm_eq_abs]
    exact (norm_fst_le q.2).trans (by simpa only [Metric.mem_closedBall, dist_zero_right] using hq.2)
  obtain ⟨hlo, hup⟩ := abs_le.mp hb
  have hpos₀ := hpos q₀ hq₀
  change min 0 (w q.1) < t q.1 + q.2.1 ∧ t q.1 + q.2.1 < max 0 (w q.1)
  exact ⟨by linarith, by linarith⟩

private theorem regular_of_valid (hη : 0 ≤ η) {d : History}
    (hd : validStarts e d η) : Regular e d := by
  intro i
  obtain ⟨hs, δ, hδ, hsize, hb, hw⟩ := hd i
  refine ⟨hs, δ, hδ, hsize, ?_, ?_⟩ <;> linarith

private theorem scalar_d4_eq {d : History} (hd : Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ uIcc 0 (waitTime d i)) (a : Index) :
    d4 (Canonical.waitScalar e d i) a p =
      Canonical.scalarGradient c (Canonical.segment e d i p.1)
        (e.lift (Canonical.segment e d i p.1)) p.2 a := by
  obtain ⟨_,_,_,hsub,_,hr,_⟩ := regularWaitSolved e hd hi
  obtain ⟨I,hI,hTI,hsm⟩ := hr.smooth
  let f := Canonical.segment e d i
  have hS : ContDiffAt ℝ ∞ (Canonical.waitScalar e d i) p := hsm.scalar.contDiffAt
    ((hI.prod isOpen_univ).mem_nhds ⟨hTI (hsub hp), mem_univ _⟩)
  have hD := hS.differentiableAt (by simp)
  refine Fin.cases ?_ (fun j => ?_) a
  · have hparam : HasDerivAt (fun t : ℝ => (t,p.2)) ((1 : ℝ), (0 : Space3)) p.1 :=
      (hasDerivAt_id' p.1).prodMk (hasDerivAt_const _ _)
    have h := hD.hasFDerivAt.comp_hasDerivAt_of_eq p.1 hparam rfl
    have hv := (hr.velocity p.1 (hsub hp) p.2).scalarADM
    change (fderiv ℝ (Canonical.waitScalar e d i) p) (1,0) = _
    rw [h.unique hv]
    simp only [Canonical.scalarGradient, Fin.cases_zero, CommonDevelopment.cauchyData]
    ring
  · have h := hD.hasFDerivAt.comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)
    change fderiv ℝ (Canonical.waitScalar e d i) p (0, axis j) =
      fderiv ℝ (position (f p.1) sc) p.2 (axis j)
    change HasFDerivAt (position (f p.1) sc) _ p.2 at h
    rw [h.fderiv]
    rfl

private theorem scalar_joint {B : StationaryEnergy c} (hl : e.lift = B.lift)
    (hr : e.radius ≤ B.radius) (he : OrbitStability e) (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η)
    (a : Index) :
    ContinuousOn (fun q => d4 (Canonical.waitScalar e (List.ofFn q.1) i) a q.2) (storedSpacetime K i) := by
  let w : HistoryParameters n × Four → HistoryParameters n × ℝ := fun q => (q.1,q.2.1)
  let f := fun q : HistoryParameters n × Four => Canonical.segment e (List.ofFn q.1) i q.2.1
  let F := fun q : HistoryParameters n × Four => (coordinates 2 (f q), q.2.2)
  have hw : Continuous w := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hMap : MapsTo w (storedSpacetime K i) (signedStrip K i) := fun _ hq => hq
  have hF : ContinuousOn F (storedSpacetime K i) :=
    ((segment_continuousOn_signedStrip he hη hi hK).comp hw.continuousOn hMap).prodMk
      ((continuous_snd.comp continuous_snd).continuousOn)
  have hdata (q : HistoryParameters n × Four) (hq : q ∈ storedSpacetime K i) :
      inBall B.radius (f q) ∧ SmoothEnergy (f q) := by
    have hp : q.1 ∈ K := hq.1
    have ht : q.2.1 ∈ uIcc 0 (waitTime (List.ofFn q.1) i) := hq.2
    obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e
      (regular_of_valid hη.le (hK q.1 hp)) (by simpa using hi : i < (List.ofFn q.1).length)
    have h := hs.2 _ (hsub ht)
    exact ⟨⟨h.1.1, h.1.2.trans_le hr⟩, h.2.1⟩
  have hc : ContinuousOn (fun q => Fields.strongReadingGradient B (F q).1 (F q).2 a)
      (storedSpacetime K i) := by
    intro q hq
    have h := hdata q hq
    have hout : ContinuousAt (fun z : Phase × Space3 => Fields.strongReadingGradient B z.1 z.2 a)
        (F q) := Fields.strongReadingGradient_continuousAt B (p := F q)
      (Fields.reading_coordinates_ball B h.1) (Fields.reading_metric_det_pos B h.1 h.2 _) a
    exact hout.comp_continuousWithinAt (f := F) (hF q hq)
  apply hc.congr
  intro q hq
  have h := hdata q hq
  have hh := scalar_d4_eq (regular_of_valid hη.le (hK q.1 hq.1))
    (by simpa using hi : i < (List.ofFn q.1).length) hq.2 a
  have heq := congrFun (Fields.strongReadingGradient_eq B h.2 q.2.2) a
  rw [hl] at hh
  exact hh.trans heq.symm

private theorem scalar_value_joint (he : OrbitStability e) (hη : 0 < η) (hi : i < n)
    (hK : ∀ p ∈ K, validStarts e (List.ofFn p) η) :
    ContinuousOn (fun q => Canonical.waitScalar e (List.ofFn q.1) i q.2) (storedSpacetime K i) := by
  let w : HistoryParameters n × Four → HistoryParameters n × ℝ := fun q => (q.1,q.2.1)
  let f := fun q : HistoryParameters n × Four => Canonical.segment e (List.ofFn q.1) i q.2.1
  let F := fun q : HistoryParameters n × Four => (coordinates 2 (f q), q.2.2)
  have hw : Continuous w := continuous_fst.prodMk (continuous_fst.comp continuous_snd)
  have hMap : MapsTo w (storedSpacetime K i) (signedStrip K i) := fun _ hq => hq
  have hF : ContinuousOn F (storedSpacetime K i) :=
    ((segment_continuousOn_signedStrip he hη hi hK).comp hw.continuousOn hMap).prodMk
      ((continuous_snd.comp continuous_snd).continuousOn)
  apply (Fields.strongReadingScalar_continuous.comp_continuousOn hF).congr
  intro q hq
  have hp : q.1 ∈ K := hq.1
  have ht : q.2.1 ∈ uIcc 0 (waitTime (List.ofFn q.1) i) := hq.2
  obtain ⟨_, _, _, hsub, hs, _, _⟩ := regularWaitSolved e
    (regular_of_valid hη.le (hK q.1 hp)) (by simpa using hi : i < (List.ofFn q.1).length)
  exact (Fields.strongReadingScalar_eq (hs.2 _ (hsub ht)).2.1 q.2.2).symm

private theorem smooth_jet4 {U : Set Four} (hU : IsOpen U) {f : Function4}
    (hf : ContDiffOn ℝ ∞ f U) (l : List Index) : ContDiffOn ℝ ∞ (jet4 f l) U := by
  induction l with
  | nil => exact hf
  | cons j l ih =>
    exact (ih.fderiv_of_isOpen hU (by simp : (∞ : ℕ∞ω) + 1 ≤ ∞)).clm_apply contDiffOn_const

/-- Compact parameters including a positive ball of offsets about every
common centre. The output uses the actual stored histories and spacetime jets. -/
structure CommonObservation (e : Canonical.Evolution C) (D : Set History) (i : ℕ) (J : Set Four) where
  n : ℕ
  K : Set (HistoryParameters n)
  compact : IsCompact K
  histories : D = List.ofFn '' K
  radius : ℝ
  positive : 0 < radius
  inside : ∀ q ∈ (K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) radius,
    (q.1.2 + q.2).1 ∈ ScalarModel.interior (List.ofFn q.1.1) i
  phase : ContinuousOn (fun q => coordinates 2
    (Canonical.segment e (List.ofFn q.1.1) i (q.1.2 + q.2).1))
    ((K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) radius)
  metric (a b : Index) (indices : List Index) (h : indices.length ≤ 2) :
    ContinuousOn (fun q => jet4 (fun w => Canonical.waitMetric e (List.ofFn q.1.1) i w a b)
      indices (q.1.2 + q.2)) ((K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) radius)
  scalarValue : ContinuousOn (fun q => Canonical.waitScalar e (List.ofFn q.1.1) i (q.1.2 + q.2))
    ((K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) radius)
  scalar (a : Index) :
    ContinuousOn (fun q => d4 (Canonical.waitScalar e (List.ofFn q.1.1) i) a (q.1.2 + q.2))
      ((K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) radius)

theorem CommonObservation.compact_domain {D : Set History} (R : CommonObservation e D i J)
    (hJ : IsCompact J) :
    IsCompact ((R.K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) R.radius) :=
  (R.compact.prod hJ).prod (isCompact_closedBall _ _)

private theorem continuous_shifted_observation :
    Continuous (fun q : (HistoryParameters n × Four) × Four => (q.1.1, q.1.2 + q.2)) :=
  (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).add continuous_snd)

private theorem continuous_shifted_date :
    Continuous (fun q : (HistoryParameters n × Four) × Four => (q.1.1, (q.1.2 + q.2).1)) :=
  (continuous_fst.comp continuous_fst).prodMk
    (continuous_fst.comp ((continuous_snd.comp continuous_fst).add continuous_snd))

private theorem commonObservation_buffered {B : StationaryEnergy c} (G : PhaseGradient B)
    (hr : e.radius ≤ G.radius) (hg : e.grad = G.grad) (hl : e.lift = B.lift)
    (he : OrbitStability e) (hη : 0 < η) (hi : i < n) (hK : IsCompact K)
    (hJ : Inside (List.ofFn '' K) i J)
    (hv : ∀ p ∈ K, validStarts e (List.ofFn p) η)
    (hbound : ∀ m, ∃ B', ∀ p ∈ K, ∀ h, Mark (List.ofFn p) h →
      uniformData m B' (Canonical.follow e h)) :
    Nonempty (CommonObservation e (List.ofFn '' K) i J) := by
  obtain ⟨ρ,hρ,hinside⟩ := exists_offset_ball hK hJ.1 hi
    (fun q hq => (hJ.2 _ (mem_image_of_mem List.ofFn hq.1)).2
      (mem_image_of_mem Prod.fst hq.2))
  let U := (K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) ρ
  have hdate : MapsTo (fun q : (HistoryParameters n × Four) × Four =>
      (q.1.1, (q.1.2 + q.2).1)) U (signedStrip K i) :=
    fun q hq => ⟨hq.1.1, uIoo_subset_uIcc_self (hinside q hq)⟩
  have hObs : MapsTo (fun q : (HistoryParameters n × Four) × Four =>
      (q.1.1, q.1.2 + q.2)) U (storedSpacetime K i) := hdate
  have hShiftDate : ContinuousOn
      (fun q : (HistoryParameters n × Four) × Four => (q.1.1, (q.1.2 + q.2).1)) U :=
    (continuous_shifted_date (n := n)).continuousOn
  have hShiftObs : ContinuousOn
      (fun q : (HistoryParameters n × Four) × Four => (q.1.1, q.1.2 + q.2)) U :=
    (continuous_shifted_observation (n := n)).continuousOn
  have hp := (segment_continuousOn_signedStrip (K := K) (i := i) he hη hi hv).comp hShiftDate hdate
  have hs₀ := (scalar_value_joint (K := K) (i := i) he hη hi hv).comp hShiftObs hObs
  refine ⟨⟨n,K,hK,rfl,ρ,hρ,hinside,?_,?_,?_,?_⟩⟩
  · simpa only [Function.comp_def] using hp
  · intro a b l hl₂
    have hm := (waitMetric_jet_continuousOn (K := K) (i := i)
      G hr hg hl he hη hi hv hbound a b l hl₂).comp hShiftObs hObs
    simpa only [Function.comp_def] using hm
  · simpa only [Function.comp_def] using hs₀
  · intro a
    have hs₁ := (scalar_joint (K := K) (i := i) hl (hr.trans G.subset) he hη hi hv a).comp hShiftObs hObs
    simpa only [Function.comp_def] using hs₁

private theorem commonObservation_regular (d : History) (hd : Regular e d)
    (hJ : Inside {d} i J) : Nonempty (CommonObservation e {d} i J) := by
  let K : Set (HistoryParameters d.length) := {d.get}
  have hK : IsCompact K := isCompact_singleton
  have heq : ({d} : Set History) = List.ofFn '' K := by
    simp only [K, image_singleton, List.ofFn_get]
  have hi : i < d.length := (hJ.2 d (mem_singleton _)).1
  have hhist (p : HistoryParameters d.length) (hp : p ∈ K) : List.ofFn p = d := by
    have h := mem_image_of_mem List.ofFn hp
    rw [← heq] at h
    exact mem_singleton_iff.mp h
  obtain ⟨ρ,hρ,hinside⟩ := exists_offset_ball hK hJ.1 hi (by
    intro q hq
    rw [hhist q.1 hq.1]
    exact (hJ.2 d (mem_singleton _)).2 (mem_image_of_mem Prod.fst hq.2))
  let U := (K ×ˢ J) ×ˢ Metric.closedBall (0 : Four) ρ
  obtain ⟨T,_,_,hsub,_,hreg,_⟩ := regularWaitSolved e hd hi
  obtain ⟨I,hI,hTI,hs⟩ := hreg.smooth
  have hdate : MapsTo (fun q : (HistoryParameters d.length × Four) × Four =>
      (q.1.2 + q.2).1) U (uIcc 0 (waitTime d i)) := by
    intro q hq
    have h := hinside q hq
    rw [hhist q.1.1 hq.1.1] at h
    exact uIoo_subset_uIcc_self h
  have hObs : MapsTo (fun q : (HistoryParameters d.length × Four) × Four =>
      q.1.2 + q.2) U (I ×ˢ univ) :=
    fun q hq => ⟨hTI (hsub (hdate hq)), mem_univ _⟩
  have hF : Continuous (fun q : (HistoryParameters d.length × Four) × Four => q.1.2 + q.2) :=
    (continuous_snd.comp continuous_fst).add continuous_snd
  refine ⟨⟨d.length,K,hK,heq,ρ,hρ,hinside,?_,?_,?_,?_⟩⟩
  · apply ((segment_continuousOn_regular hd hi).comp
      (continuous_fst.comp hF).continuousOn hdate).congr
    intro q hq
    simp only [hhist q.1.1 hq.1.1, Function.comp_apply]
  · intro a b l _
    have hmetric := smooth_jet4 (hI.prod isOpen_univ) (hs.metric c a b) l
    apply (hmetric.continuousOn.comp hF.continuousOn hObs).congr
    intro q hq
    simp only [hhist q.1.1 hq.1.1, Function.comp_apply, Canonical.waitMetric]
  · apply (hs.scalar.continuousOn.comp hF.continuousOn hObs).congr
    intro q hq
    simp only [hhist q.1.1 hq.1.1, Function.comp_apply, Canonical.waitScalar]
  · intro a
    have hscalar := smooth_jet4 (hI.prod isOpen_univ) hs.scalar [a]
    apply (hscalar.continuousOn.comp hF.continuousOn hObs).congr
    intro q hq
    simp only [hhist q.1.1 hq.1.1, Function.comp_apply, Canonical.waitScalar,
      jet4, List.foldr_cons, List.foldr_nil]


/-- Both alternatives of `GoodFamily` admit the same compact observation
parameters, with a common positive offset radius from the `Inside` contract. -/
theorem commonObservation {B : StationaryEnergy c} (G : PhaseGradient B)
    (hr : e.radius ≤ G.radius) (hg : e.grad = G.grad) (hl : e.lift = B.lift)
    (he : OrbitStability e) {D : Set History} (hD : GoodFamily e D) (hJ : Inside D i J) :
    Nonempty (CommonObservation e D i J) := by
  rcases hD with ⟨⟨n, K, hK, rfl⟩, ⟨η, hη, hvalid⟩, hb⟩ | ⟨d, hd, rfl⟩
  · rcases Set.eq_empty_or_nonempty K with rfl | hne
    · exact ⟨⟨0, ∅, isCompact_empty, by simp, 1, zero_lt_one, by simp,
        by simp, by simp, by simp, by simp⟩⟩
    obtain ⟨p,hp⟩ := hne
    have hi : i < n := by
      simpa using (hJ.2 _ (mem_image_of_mem List.ofFn hp)).1
    have hv : ∀ p ∈ K, validStarts e (List.ofFn p) η :=
      fun p hp => hvalid _ (mem_image_of_mem List.ofFn hp)
    have hbound (m : ℕ) : ∃ B', ∀ p ∈ K, ∀ h, Mark (List.ofFn p) h →
        uniformData m B' (Canonical.follow e h) := by
      obtain ⟨B', h⟩ := hb m
      exact ⟨B', fun p hp => h _ (mem_image_of_mem List.ofFn hp)⟩
    exact commonObservation_buffered G hr hg hl he hη hi hK hJ hv hbound
  · exact commonObservation_regular d hd hJ

end QG.Scalar.Fields.WaitParam
