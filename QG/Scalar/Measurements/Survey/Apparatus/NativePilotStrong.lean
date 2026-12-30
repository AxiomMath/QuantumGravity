import QG.Scalar.Measurements.Survey.Apparatus.NativePilotBranches
import QG.Scalar.Integration.Operations.DisabledLimits
import QG.Spectral.Translations
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Topology.Order.ProjIcc

/-! Fixed-design field-only comparison of an authorized native pilot sector. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology Interval

namespace QG.Scalar.Laboratory.NativePilotStrong

open QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations QG.Cutoffs QG.Recognition

variable {c : Constants} {x : Realized c}

theorem switchTrace_continuousOn {H : Hilbert} {V : ℝ → Op H} {a b : ℝ}
    (h : SwitchTrace V a b) : ContinuousOn V (Set.Icc a b) := by
  have hc := intervalIntegral.continuousOn_primitive_interval' h.finite Set.left_mem_uIcc
  rw [Set.uIcc_of_le h.ordered] at hc
  exact (hc.add (continuousOn_const (c := V a))).congr fun t ht => by
    change V t = (∫ u in a..t, deriv V u) + V a
    rw [← h.primitive t ht, sub_add_cancel]

private def Ordered {H : Hilbert} (free U : ℝ → Unitary H H) (V : ℝ → Op H)
    (a b : ℝ) : Prop :=
  ∀ t ∈ Set.Icc a b, ∀ v,
    let f := fun s => free (a - s) (V s (U s v))
    IntervalIntegrable f volume a t ∧
    free (a - t) (U t v) = v + (-Complex.I / c.hbar) • (∫ s in a..t, f s)

private theorem interaction_continuous {H : Hilbert} {free U : ℝ → Unitary H H}
    {V : ℝ → Op H} {a b : ℝ} (hab : a ≤ b)
    (h : Ordered (c := c) free U V a b) (v : H.E) :
    ContinuousOn (fun t => free (a - t) (U t v)) (Set.Icc a b) := by
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (h b ⟨hab, le_rfl⟩ v).1 Set.left_mem_uIcc
  rw [Set.uIcc_of_le hab] at hc
  exact (continuousOn_const.add (continuousOn_const.smul hc)).congr
    fun t ht => (h t ht v).2

private theorem xwait_inverse (a t : ℝ) (v : x.H.E) :
    x.wait (t-a) (x.wait (a-t) v) = v := by
  change x.D.S.act (.wait (t-a)) (x.D.S.act (.wait (a-t)) v) = v
  rw [x.D.S.wait_add, show t - a + (a - t) = 0 by ring, x.D.wait]
  rw [forwardWave, neg_zero, zero_div, waveZero, boundedOne]

private theorem reached_continuous {U : ℝ → Unitary x.H x.H}
    {V : ℝ → Op x.H} {a b : ℝ} (hab : a ≤ b)
    (h : Ordered (c := c) x.wait U V a b) (v : x.H.E) :
    ContinuousOn (fun t => U t v) (Set.Icc a b) := by
  let I := Set.Icc a b
  let f (t : ℝ) := x.wait (a-t) (U t v)
  have hf : ContinuousOn f I := interaction_continuous hab h v
  have hg : Continuous (fun t : I => x.wait (t.val - a) (f t.val)) :=
    continuousAction (fun t : I => x.wait (t.val - a))
      (fun u => (waitContinuous x.C u).comp (continuous_subtype_val.sub continuous_const))
      (continuousOn_iff_continuous_domRestrict.mp hf)
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact hg.congr fun t => xwait_inverse a t.val (U t.val v)

private theorem wait_compact (fit : FullFit x.Q.cutoff x.C x.Q.embed) (bg bs : ℕ)
    {I : Set ℝ} (hI : IsCompact I) {K : Set x.H.E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in (levelGrid bg bs x.Q.cutoff.series.threshold).tail,
      ∀ t ∈ I, ∀ v ∈ K, ‖(Native.Index.wait ⟨bg, bs, i⟩ t) v - x.wait t v‖ < ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, _, hA, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded η hη
  have hfinite := (eventually_all_finite hA).mpr fun v _ =>
    Metric.tendstoUniformlyOn_iff.mp
      (QG.Scalar.Integration.nativeWait_uniform fit bg bs hI v) η hη
  filter_upwards [hfinite] with i hi t ht v hv
  obtain ⟨u, hu, hnear⟩ := Set.mem_iUnion₂.mp (hcover hv)
  let N := Native.Index.wait ⟨bg, bs, i⟩ t
  let F := x.wait t
  have hclose : dist (F u) (N u) < η := hi u hu t ht
  have hnear' : dist v u < η := Metric.mem_ball.mp hnear
  have htriangle : dist (N v) (F v) ≤ dist (N v) (N u) +
      (dist (N u) (F u) + dist (F u) (F v)) :=
    (dist_triangle _ (N u) _).trans (add_le_add_right (dist_triangle _ (F u) _) _)
  rw [N.isometry.dist_eq, F.isometry.dist_eq, dist_comm u v, dist_comm (N u) (F u)] at htriangle
  change ‖N v - F v‖ < ε
  rw [← dist_eq_norm]
  linarith only [htriangle, hnear', hclose, show 3 * η = ε by dsimp [η]; ring]

private theorem integral_gronwall {a b B ε : ℝ} (hab : a ≤ b)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    {d : ℝ → ℝ} (hd : ContinuousOn d (Set.Icc a b))
    (hn : ∀ t, 0 ≤ d t)
    (h : ∀ t ∈ Set.Icc a b, d t ≤ ∫ s in a..t, ε + B * d s) :
    ∀ t ∈ Set.Icc a b, d t ≤ gronwallBound 0 B ε (t-a) := by
  let d₀ := Set.IccExtend hab (Set.domRestrict (Set.Icc a b) d)
  have hd₀ : Continuous d₀ :=
    continuous_IccExtend_iff.mpr (continuousOn_iff_continuous_domRestrict.mp hd)
  have hsame {s : ℝ} (hs : s ∈ Set.Icc a b) : d₀ s = d s := Set.IccExtend_of_mem _ _ hs
  let g (s : ℝ) := ε + B * d₀ s
  have hg : Continuous g := continuous_const.add (continuous_const.mul hd₀)
  let G (t : ℝ) := ∫ s in a..t, g s
  have hGder (t : ℝ) : HasDerivAt G (g t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable a t)
      (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt
  have hle (t : ℝ) (ht : t ∈ Set.Icc a b) : d t ≤ G t := by
    refine (h t ht).trans_eq ?_
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le ht.1]
    exact fun s hs => congrArg (fun z => ε + B*z)
      (hsame ⟨hs.1, hs.2.trans ht.2⟩).symm
  have hG₀ : ‖G a‖ ≤ 0 := by simp [G]
  have hderiv (s : ℝ) (hs : s ∈ Set.Ico a b) : ‖g s‖ ≤ B * ‖G s‖ + ε := by
    have hs' : s ∈ Set.Icc a b := ⟨hs.1, hs.2.le⟩
    have hGnonneg := (hn s).trans (hle s hs')
    have hgs : 0 ≤ g s := by
      change 0 ≤ ε + B * d₀ s
      rw [hsame hs']
      exact add_nonneg hε (mul_nonneg hB (hn s))
    rw [Real.norm_of_nonneg hgs, Real.norm_of_nonneg hGnonneg,
      show g s = ε + B * d₀ s from rfl, hsame hs', add_comm]
    exact add_le_add_left (mul_le_mul_of_nonneg_left (hle s hs') hB) _
  have hb := norm_le_gronwallBound_of_norm_deriv_right_le
    (fun t _ => (hGder t).continuousAt.continuousWithinAt)
    (fun t _ => (hGder t).hasDerivWithinAt) hG₀ hderiv
  intro t ht
  exact (hle t ht).trans ((le_abs_self (G t)).trans (by simpa only [Real.norm_eq_abs] using hb t ht))

private theorem driven_error {a b B η : ℝ} (hab : a ≤ b) (hB : 0 ≤ B) (hη : 0 ≤ η)
    {N U F : ℝ → Unitary x.H x.H} {V : ℝ → Op x.H}
    (hN : Ordered (c := c) F N V a b) (hU : Ordered (c := c) x.wait U V a b)
    (v : x.H.E)
    (hV : ∀ t ∈ Set.Icc a b, ‖V t‖ ≤ B)
    (hReach : ∀ t ∈ Set.Icc a b, ‖F (a-t) (U t v) - x.wait (a-t) (U t v)‖ ≤ η)
    (hApplied : ∀ t ∈ Set.Icc a b, ‖F (a-t) (V t (U t v)) - x.wait (a-t) (V t (U t v))‖ ≤ η) :
    ∀ t ∈ Set.Icc a b, ‖N t v - U t v‖ ≤
      η + gronwallBound 0 (B / c.hbar) ((η + B * η) / c.hbar) (t-a) := by
  let d (t : ℝ) := ‖F (a-t) (N t v) - x.wait (a-t) (U t v)‖
  have hd : ContinuousOn d (Set.Icc a b) :=
    ((interaction_continuous hab hN v).sub (interaction_continuous hab hU v)).norm
  have hphys (t : ℝ) (ht : t ∈ Set.Icc a b) : ‖N t v - U t v‖ ≤ d t + η := by
    rw [← (F (a-t)).norm_map, map_sub]
    have hr : ‖x.wait (a-t) (U t v) - F (a-t) (U t v)‖ ≤ η := by
      rw [norm_sub_rev]
      exact hReach t ht
    exact (norm_sub_le_norm_sub_add_norm_sub (F (a-t) (N t v))
      (x.wait (a-t) (U t v)) (F (a-t) (U t v))).trans (add_le_add le_rfl hr)
  have hmajor (t : ℝ) (ht : t ∈ Set.Icc a b) :
      d t ≤ ∫ s in a..t, (η + B * η) / c.hbar + (B / c.hbar) * d s := by
    let f (s : ℝ) := F (a-s) (V s (N s v)) - x.wait (a-s) (V s (U s v))
    obtain ⟨hni, heN⟩ := hN t ht v
    obtain ⟨hui, heU⟩ := hU t ht v
    have hdiff : F (a-t) (N t v) - x.wait (a-t) (U t v) =
        (-Complex.I / c.hbar) • (∫ s in a..t, f s) := by
      rw [heN, heU, intervalIntegral.integral_sub hni hui, smul_sub]
      abel
    have hn (s : ℝ) (hs : s ∈ Set.Icc a t) :
        (1 / c.hbar) * ‖f s‖ ≤ (η + B * η) / c.hbar + (B / c.hbar) * d s := by
      have hs' : s ∈ Set.Icc a b := ⟨hs.1, hs.2.trans ht.2⟩
      have htri : ‖f s‖ ≤ B * (d s + η) + η := by
        apply (norm_sub_le_norm_sub_add_norm_sub _ (F (a-s) (V s (U s v))) _).trans
        apply add_le_add _ (hApplied s hs')
        rw [← map_sub, LinearIsometryEquiv.norm_map, ← map_sub]
        exact ((V s).le_opNorm _).trans
          (mul_le_mul (hV s hs') (hphys s hs') (norm_nonneg _) hB)
      calc
        _ ≤ (1 / c.hbar) * (B * (d s + η) + η) :=
          mul_le_mul_of_nonneg_left htri (div_nonneg zero_le_one c.quantum.le)
        _ = _ := by ring
    have hd' := hd.mono (show Set.Icc a t ⊆ Set.Icc a b from Set.Icc_subset_Icc_right ht.2)
    have hg : IntervalIntegrable (fun s => (η + B*η) / c.hbar + (B/c.hbar) * d s)
        volume a t := by
      rw [intervalIntegrable_iff]
      rw [Set.uIoc_of_le ht.1]
      exact (((continuousOn_const.add (continuousOn_const.mul hd')).integrableOn_compact
        isCompact_Icc)).mono_set Set.Ioc_subset_Icc_self
    change ‖F (a-t) (N t v) - x.wait (a-t) (U t v)‖ ≤ _
    rw [hdiff, norm_smul, norm_div, norm_neg, Complex.norm_I, Complex.norm_real,
      Real.norm_of_nonneg c.quantum.le]
    refine (mul_le_mul_of_nonneg_left (intervalIntegral.norm_integral_le_integral_norm ht.1)
      (div_nonneg zero_le_one c.quantum.le)).trans ?_
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_mono_on ht.1 ((hni.sub hui).norm.const_mul _) hg hn
  intro t ht
  have hg := integral_gronwall hab (div_nonneg hB c.quantum.le)
    (div_nonneg (add_nonneg hη (mul_nonneg hB hη)) c.quantum.le)
    hd (fun _ => norm_nonneg _) hmajor t ht
  rw [add_comm]
  exact (hphys t ht).trans (add_le_add hg le_rfl)

variable {w : Field x} {e : QG.Canonical.Background x} {H : Harmonics}
  {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}

theorem sector_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed) {a : Arm w L}
    (flight : ∀ i, NativePilot.Flight a i) (j : Fin a.P)
    (h : SwitchTrace (a.H j) (L*a.start) (L*a.stop))
    (v : x.H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ Set.Icc (L*a.start) (L*a.stop), ‖(flight i).U j t v - a.U j t v‖ < ε := by
  let start := L*a.start
  let stop := L*a.stop
  let I := Set.Icc start stop
  have hab : start ≤ stop := h.ordered
  have hV : ContinuousOn (a.H j) I := switchTrace_continuousOn h
  let col := fun t => a.U j t v
  let app := fun t => a.H j t (col t)
  have hcol : ContinuousOn col I := reached_continuous hab (a.flight j) v
  have happ : ContinuousOn app I := hV.clm_apply hcol
  let K := col '' I ∪ app '' I
  have hK : IsCompact K := (isCompact_Icc.image_of_continuousOn hcol).union
    (isCompact_Icc.image_of_continuousOn happ)
  obtain ⟨B₀, hB₀⟩ := isCompact_Icc.bddAbove_image hV.norm
  let B := max 0 B₀
  have hB : 0 ≤ B := le_max_left _ _
  have hbound (t) (ht : t ∈ I) : ‖a.H j t‖ ≤ B :=
    (hB₀ ⟨t, ht, rfl⟩).trans (le_max_right _ _)
  let error (η : ℝ) := η + gronwallBound 0 (B / c.hbar) ((η + B * η) / c.hbar) (stop-start)
  have hcont : Continuous error := continuous_id.add
    ((gronwallBound_continuous_ε 0 (B / c.hbar) (stop-start)).comp
      ((continuous_id.add (continuous_const.mul continuous_id)).div_const _))
  have hzero : error 0 = 0 := by simp [error, gronwallBound_ε0_δ0]
  have hnear : ∀ᶠ η in 𝓝[>] (0 : ℝ), error η < ε :=
    (hcont.continuousAt.eventually_lt continuousAt_const
      (show error 0 < ε by rwa [hzero])).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hsmall, hη⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hη' : 0 < η := hη
  intro bg bs
  let T := Set.Icc (start-stop) 0
  obtain ⟨m, hm⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
    (wait_compact fit bg bs (I := T) isCompact_Icc hK hη')
  refine ⟨m, m, fun level hg hs => ?_⟩
  let i : Native.Index x := ⟨bg, bs, level⟩
  have hw (t : ℝ) (ht : t ∈ I) (u : x.H.E) (hu : u ∈ K) :
      ‖i.wait (start-t) u - x.wait (start-t) u‖ ≤ η :=
    (hm level hg hs _ ⟨sub_le_sub_left ht.2 _, sub_nonpos.mpr ht.1⟩ u hu).le
  have hd := driven_error hab hB hη'.le ((flight i).ordered j) (a.flight j) v hbound
    (fun t ht => hw t ht _ (Or.inl ⟨t, ht, rfl⟩)) (fun t ht => hw t ht _ (Or.inr ⟨t, ht, rfl⟩))
  intro t ht
  refine (hd t ht).trans_lt ?_
  have hmono := gronwallBound_mono (δ := 0) le_rfl
    (div_nonneg (add_nonneg hη'.le (mul_nonneg hB hη'.le)) c.quantum.le)
    (div_nonneg hB c.quantum.le)
  exact (add_le_add le_rfl (hmono (sub_le_sub_right ht.2 start))).trans_lt hsmall

variable {T : PilotPlan w P N L C}

theorem terminal_sector_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    {ρ : State x.H} {base : ℝ} (hPrice : PilotPrice T ρ base)
    (F : NativePilot.Flights T) (i : Fin 6) (r : NativePilot.Prefix T i)
    (h : T.authorized i r.val) (j : Fin (T.arms i r.val).P)
    (v : x.H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun κ =>
      ‖(F κ i r h).U j (L*(T.arms i r.val).stop) v -
        (T.arms i r.val).U j (L*(T.arms i r.val).stop) v‖ < ε := by
  have ht : SwitchTrace ((T.arms i r.val).H j)
      (L*(T.arms i r.val).start) (L*(T.arms i r.val).stop) := by
    simpa only [pilotDrive, ite_eq_left h] using (hPrice.1 i r.val r.property j).switch
  intro bg bs
  obtain ⟨Ng, Ns, hN⟩ := sector_strong fit (fun κ => F κ i r h) j ht v hε bg bs
  exact ⟨Ng, Ns, fun κ hg hs => hN κ hg hs _ ⟨ht.ordered, le_rfl⟩⟩

private theorem wait_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed) (bg bs : ℕ)
    (t : ℝ) (v : x.H.E) :
    Tendsto (fun i : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      (Native.Index.wait ⟨bg, bs, i⟩ t) v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (x.wait t v)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp
    (QG.Scalar.Integration.nativeWait_uniform fit bg bs (T := {t}) isCompact_singleton v) ε hε] with i hi
  change dist (Native.Index.wait ⟨bg, bs, i⟩ t v) (x.wait t v) < ε
  rw [dist_comm]
  exact hi t (Set.mem_singleton _)

/-- Authorized Fourier sums and the single veto wait both converge on
the original field for the same prefix. -/
theorem branch_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    {ρ : State x.H} {base : ℝ} (hPrice : PilotPrice T ρ base)
    (F : NativePilot.Flights T) (bg bs : ℕ) (i : Fin 6)
    (r : NativePilot.Prefix T i) (m : ℕ) (v : x.H.E) :
    Tendsto (fun κ : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      NativePilot.branch T F ⟨bg, bs, κ⟩ i r m v)
      (levelGrid bg bs x.Q.cutoff.series.threshold).tail
      (𝓝 (PilotAdmission.branch T i r.val m v)) := by
  classical
  let a := T.arms i r.val
  by_cases h : T.authorized i r.val
  · simp only [NativePilot.branch, NativePilot.armBranch, PilotAdmission.branch, Arm.branch,
      dite_eq_left h, ite_eq_left h]
    by_cases hm : m < a.P
    · simp only [a] at hm
      simp only [ite_eq_left hm, sum_apply, smul_apply]
      apply tendsto_finsetSum
      intro j _
      apply Filter.Tendsto.const_smul
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      obtain ⟨Ng, Ns, hN⟩ := terminal_sector_strong fit hPrice F i r h j v hε bg bs
      exact (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mpr
        ⟨max Ng Ns, fun κ hg hs => by
          simpa only [unitaryOp, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry, dist_eq_norm] using
            hN κ ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hs)⟩
    · simp only [a] at hm
      simp only [ite_eq_right hm, zero_apply]
      exact tendsto_const_nhds
  · simp only [NativePilot.branch, PilotAdmission.branch, dite_eq_right h, ite_eq_right h]
    by_cases hm : m = 0
    · simpa only [ite_eq_left hm, unitaryOp, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using
        wait_strong fit bg bs (L*(a.stop-a.start)) v
    · simp only [ite_eq_right hm, zero_apply]
      exact tendsto_const_nhds

open QG.ScalarModel.Stations (prefixRecord)
open QG.Scalar.Laboratory.NativePilotBranches

private theorem branch_contract {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x) (i : Fin 6)
    (r : NativePilot.Prefix T i) {m : ℕ}
    (hm : m ∈ Finset.range (PilotAdmission.resultCount T i r.val)) :
    ‖NativePilot.branch T F κ i r m‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro v
  rw [one_mul]
  apply le_of_sq_le_sq _ (norm_nonneg v)
  rw [← stage_normalized hJ κ i r v]
  exact Finset.single_le_sum
    (f := fun n => ‖NativePilot.branch T F κ i r n v‖ ^ 2) (fun _ _ => sq_nonneg _) hm

private def preciseStage (T : PilotPlan w P N L C)
    (r : ↥T.records) (i : Fin 6) : Op x.H :=
  let previous := if i.val = 0 then T.ready else (T.arms ⟨i.val-1, by omega⟩ r.val).stop
  T.stage i r.val * unitaryOp (x.wait (L * ((T.arms i r.val).start - previous)))

private theorem unitaryOp_contract (U : Unitary x.H x.H) : ‖unitaryOp U‖ ≤ 1 :=
  U.toLinearIsometry.norm_toContinuousLinearMap_le

private theorem stage_contract {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (κ : Native.Index x)
    (r : ↥T.records) (i : Fin 6) :
    ‖stage F κ r i‖ ≤ 1 := by
  unfold stage
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  simpa only [one_mul] using mul_le_mul
    (branch_contract hJ κ i _ (outcome_mem_range r i)) (unitaryOp_contract _)
    (norm_nonneg _) zero_le_one

private theorem stage_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    {ρ : State x.H} {base : ℝ} (hPrice : PilotPrice T ρ base)
    {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (bg bs : ℕ) (r : ↥T.records) (i : Fin 6) (v : x.H.E) :
    Tendsto (fun κ : LevelSetting bg bs x.Q.cutoff.series.threshold =>
      stage F ⟨bg, bs, κ⟩ r i v) (levelGrid bg bs x.Q.cutoff.series.threshold).tail
      (𝓝 (preciseStage T r i v)) := by
  classical
  let p : NativePilot.Prefix T i := ⟨prefixRecord r.val i, Finset.mem_image_of_mem _ r.property⟩
  have hc : PilotAdmission.branch T i p.val (r.val i) = T.stage i r.val := by
    unfold PilotAdmission.branch PilotPlan.stage
    change (if T.authorized i (prefixRecord r.val i) then _ else _) = _
    rw [T.authorized_prefix, ← T.adaptive]
  unfold stage preciseStage
  simp only [mul_apply_eq_comp]
  apply movingInput (c := 1)
    (fun κ => branch_contract hJ ⟨bg, bs, κ⟩ i p (outcome_mem_range r i))
  · intro u
    rw [← hc]
    exact branch_strong fit hPrice F bg bs i p (r.val i) u
  · apply wait_strong fit

private theorem fold_reverse (l : List (Op x.H)) (A : Op x.H) :
    l.foldr (fun V W => W * V) A = A * l.reverse.prod := by
  induction l with
  | nil => simp
  | cons i l ih => simp [List.reverse_cons, List.prod_append, ih, mul_assoc]

/-- Every complete retained-record Kraus operator converges strongly,
including all interstage waits and the final wait to the reader. -/
theorem outcome_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    {ρ : State x.H} {base : ℝ} (hPrice : PilotPrice T ρ base)
    {F : NativePilot.Flights T} {J : NativePilot.Instruments x}
    (hJ : NativePilot.InstrumentLaw T F J) (r : ↥T.records) (v : x.H.E)
    {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth fun κ => ‖outcome F κ r v - T.outcome r.val v‖ < ε := by
  intro bg bs
  let t := L * (T.finish - (T.arms 5 r.val).stop)
  let R (l : List (Fin 6)) (κ : LevelSetting bg bs x.Q.cutoff.series.threshold) :=
    (l.map (stage F ⟨bg, bs, κ⟩ r)).foldr (fun A B => B * A) (unitaryOp ((Native.Index.mk bg bs κ).wait t))
  let R₀ (l : List (Fin 6)) :=
    (l.map (preciseStage T r)).foldr (fun A B => B * A) (unitaryOp (x.wait t))
  have hNorm (l : List (Fin 6)) (κ) : ‖R l κ‖ ≤ 1 := by
    induction l with
    | nil => exact unitaryOp_contract _
    | cons i l ih =>
      change ‖R l κ * stage F ⟨bg, bs, κ⟩ r i‖ ≤ 1
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
      simpa only [one_mul] using mul_le_mul ih (stage_contract hJ ⟨bg, bs, κ⟩ r i)
        (norm_nonneg _) zero_le_one
  have hStrong (l : List (Fin 6)) (u : x.H.E) :
      Tendsto (fun κ => R l κ u) (levelGrid bg bs x.Q.cutoff.series.threshold).tail
        (𝓝 (R₀ l u)) := by
    induction l generalizing u with
    | nil => exact wait_strong fit bg bs t u
    | cons i l ih =>
      change Tendsto (fun κ => R l κ (stage F ⟨bg, bs, κ⟩ r i u))
        (levelGrid bg bs x.Q.cutoff.series.threshold).tail (𝓝 (R₀ l (preciseStage T r i u)))
      exact movingInput (hNorm l) ih (stage_strong fit hPrice hJ bg bs r i u)
  have hEq (κ) : R (List.finRange 6) κ = outcome F ⟨bg, bs, κ⟩ r := by
    simp only [R, outcome, List.finRange, List.map_ofFn, Function.comp_def]
    rfl
  have hEq₀ : R₀ (List.finRange 6) = T.outcome r.val := by
    simp only [R₀, List.finRange, List.map_ofFn, Function.comp_def, fold_reverse]
    rfl
  have he := Metric.tendsto_nhds.mp (hStrong (List.finRange 6) v) ε hε
  simp only [hEq, hEq₀, dist_eq_norm] at he
  obtain ⟨m, hm⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp he
  exact ⟨m, m, hm⟩

end QG.Scalar.Laboratory.NativePilotStrong
