import QG.Scalar.Integration.Operations.DisabledLimits
import QG.Scalar.Measurements.Survey.Apparatus.NativeReceiverDrive
import QG.Spectral.Translations

/-! Compact reached-column convergence for the fixed-design native receiver. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory.NativeReceiverCompact

open QG.ScalarModel QG.Canonical QG.Cutoffs QG.Recognition QG.Witness
open QG.Scalar.Laboratory.NativeReceiverDrive

variable {c : Constants} {x : Realized c} {P : Apparatus x} {V : ℝ → Op P.H}
  {start stop : ℝ}

/-- The powered run and the published disabled run have identical free waits:
both use just the finite field wait transported by the designated embed and
the original equipment wait on the actual full apparatus. -/
theorem driven_free_eq_disabled {i : Native.Index x}
    (D : Native.Driven i P V start stop) (t : ℝ) :
    D.free t = (QG.Scalar.Integration.nativeDisabled P i start stop).free t := by
  apply unitaryOnTotal (pairTotal P.split)
  rintro ⟨v, a⟩
  rw [D.action, (QG.Scalar.Integration.nativeDisabled P i start stop).action]

/-- The signed free-wait convergence is uniform on compact sets of input columns at fixed
design. The native and continuum waits both act on the same full apparatus, including
equipment. -/
theorem free_uniform_on_compact (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (D : ∀ i, Native.Driven i P V start stop) (bg bs : ℕ)
    {T : Set ℝ} (hT : IsCompact T) {K : Set P.H.E} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ level in (levelGrid bg bs x.Q.cutoff.series.threshold).tail,
      ∀ t ∈ T, ∀ v ∈ K,
        ‖(D ⟨bg, bs, level⟩).free t v - P.free t v‖ < ε := by
  let η := ε / 3
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨A, _, hA, hcover⟩ := Metric.finite_approx_of_totallyBounded hK.totallyBounded η hη
  have hfinite := (eventually_all_finite hA).mpr fun v _ =>
    Metric.tendstoUniformlyOn_iff.mp
      (QG.Scalar.Integration.nativeDisabledFree_uniform fit P bg bs start stop hT v) η hη
  filter_upwards [hfinite] with i hi t ht v hv
  obtain ⟨a, ha, hnear⟩ := Set.mem_iUnion₂.mp (hcover hv)
  let N := (D ⟨bg, bs, i⟩).free t
  let F := P.free t
  have hclose : dist (F a) (N a) < η := by
    simpa only [N, F, driven_free_eq_disabled] using hi a ha t ht
  have hnear' : dist v a < η := Metric.mem_ball.mp hnear
  have htriangle : dist (N v) (F v) ≤ dist (N v) (N a) +
      (dist (N a) (F a) + dist (F a) (F v)) :=
    (dist_triangle _ (N a) _).trans (add_le_add_right (dist_triangle _ (F a) _) _)
  rw [N.isometry.dist_eq, F.isometry.dist_eq, dist_comm a v, dist_comm (N a) (F a)] at htriangle
  change ‖N v - F v‖ < ε
  rw [← dist_eq_norm]
  linarith only [htriangle, hnear', hclose, show 3 * η = ε by dsimp [η]; ring]

/-- At a fixed design, two compact sets of reached continuum columns supply
the full native driven comparison. The result controls all stops on the
original dated interval and every eligible level beyond the two floors. -/
theorem driven_eventuallyBoth_of_compact (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (D : ∀ i, Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (u : P.H.E) {K : Set P.H.E} (hK : IsCompact K)
    (reached : ∀ t ∈ Set.Icc start stop, U t u ∈ K ∧ V t (U t u) ∈ K)
    {B : ℝ} (hB : 0 ≤ B) (control : ∀ t ∈ Set.Icc start stop, ‖V t‖ ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ Set.Icc start stop, ‖(D i).U t u - U t u‖ < ε := by
  let error (η : ℝ) := η + gronwallBound 0 (B / c.hbar) ((η + B * η) / c.hbar) (stop - start)
  have hcont : Continuous error := continuous_id.add
    ((gronwallBound_continuous_ε 0 (B / c.hbar) (stop - start)).comp
      ((continuous_id.add (continuous_const.mul continuous_id)).div_const _))
  have hzero : error 0 = 0 := by simp [error, gronwallBound_ε0_δ0]
  have hnear : ∀ᶠ η in 𝓝[>] (0 : ℝ), error η < ε :=
    (hcont.continuousAt.eventually_lt continuousAt_const
      (show error 0 < ε by rwa [hzero])).filter_mono nhdsWithin_le_nhds
  obtain ⟨η, hsmall, hη⟩ := (hnear.and self_mem_nhdsWithin).exists
  have hη' : 0 < η := hη
  intro bg bs
  let T := Set.Icc (start - stop) 0
  obtain ⟨N, hN⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp
    (free_uniform_on_compact fit D bg bs (T := T) isCompact_Icc hK hη')
  refine ⟨N, N, fun level hg hs => ?_⟩
  let i : Native.Index x := ⟨bg, bs, level⟩
  have htime (t : ℝ) (ht : t ∈ Set.Icc start stop) : start - t ∈ T :=
    ⟨sub_le_sub_left ht.2 _, sub_nonpos.mpr ht.1⟩
  have hw (t : ℝ) (ht : t ∈ Set.Icc start stop) (v : P.H.E) (hv : v ∈ K) :
      ‖(D i).free (start - t) v - P.free (start - t) v‖ ≤ η :=
    (hN level hg hs _ (htime t ht) v hv).le
  have hmain := driven_gronwall_of_free (D i) hU u hB hη'.le hη'.le control
    (fun t ht => hw t ht _ (reached t ht).1) (fun t ht => hw t ht _ (reached t ht).2)
  intro t ht
  refine (hmain t ht).trans_lt ?_
  have hmono := gronwallBound_mono (δ := 0) le_rfl
    (div_nonneg (add_nonneg hη'.le (mul_nonneg hB hη'.le)) c.quantum.le)
    (div_nonneg hB c.quantum.le)
  exact (add_le_add_right (hmono (sub_le_sub_right ht.2 start)) η).trans_lt hsmall

private theorem free_continuous (P : Apparatus x) (u : P.H.E) :
    Continuous (fun t => P.free t u) := by
  refine continuous_iff_continuousAt.mpr fun t => strongOnTotal (pairTotal P.split) P.free
    (P.free t) ?_ u
  rintro ⟨v, a⟩
  let A (s : ℝ) := x.wait s v
  let B (s : ℝ) := P.A.bounded (forward c.hbar s) a
  have hA : Continuous A := waitContinuous x.C v
  have hB : ContinuousAt B t := by
    refine QG.Spectral.boundedTendsto P.A (forwardBB c.hbar) (forwardBB c.hbar t) a (C := 1) ?_ ?_
    · exact Eventually.of_forall fun s => ae_of_all _ fun e => by
        rw [forwardWave, waveNorm]
    · exact ae_of_all _ fun e =>
        (show Continuous (fun s => forward c.hbar s e) by unfold forward; fun_prop).tendsto t
  have hright (w : x.H.E) (a₀ a₁ : P.equipment.E) :
      P.split.pair w a₀ - P.split.pair w a₁ = P.split.pair w (a₀ - a₁) := by
    apply eqByTotal (pairTotal P.split)
    rintro ⟨z, b⟩
    simp only [P.split.inner, inner_sub_right, mul_sub]
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hlim : Tendsto (fun s => ‖v‖ * dist (B s) (B t) + dist (A s) (A t) * ‖B t‖)
      (𝓝 t) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, add_zero] using
      ((tendsto_iff_dist_tendsto_zero.mp hB).const_mul ‖v‖).add
        ((tendsto_iff_dist_tendsto_zero.mp (hA.continuousAt (x := t))).mul_const ‖B t‖)
  refine squeeze_zero (fun _ => dist_nonneg) (fun s => ?_) hlim
  rw [P.action, P.action]
  change dist (P.split.pair (A s) (B s)) (P.split.pair (A t) (B t)) ≤ _
  refine (dist_triangle _ (P.split.pair (A s) (B t)) _).trans_eq ?_
  rw [dist_eq_norm, dist_eq_norm, hright, pairNorm,
    show ‖A s‖ = ‖v‖ from (x.wait s).norm_map v]
  change ‖v‖ * ‖B s - B t‖ + ‖pairWith P.split (B t) (A s) - pairWith P.split (B t) (A t)‖ = _
  rw [← map_sub]
  change ‖v‖ * ‖B s - B t‖ + ‖P.split.pair (A s - A t) (B t)‖ = _
  rw [pairNorm, dist_eq_norm, dist_eq_norm]

private theorem reached_continuous
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U) (u : P.H.E) :
    ContinuousOn (fun t => U t u) (Set.Icc start stop) := by
  let I := Set.Icc start stop
  let η (t : ℝ) := P.free (start - t) (U t u)
  have hc := intervalIntegral.continuousOn_primitive_interval'
    (hU.2.2 stop ⟨hU.1, le_rfl⟩ u).1 Set.left_mem_uIcc
  rw [Set.uIcc_of_le hU.1] at hc
  have hη : ContinuousOn η I := (continuousOn_const.add (continuousOn_const.smul hc)).congr
    (fun t ht => (hU.2.2 t ht u).2)
  have hcont : Continuous (fun t : I => P.free (t.val - start) (η t.val)) :=
    continuousAction (fun t : I => P.free (t.val - start))
      (fun v => (free_continuous P v).comp (continuous_subtype_val.sub continuous_const))
      (continuousOn_iff_continuous_domRestrict.mp hη)
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply hcont.congr
  intro t
  change P.free (t.val - start) (P.free (start - t.val) (U t.val u)) = U t.val u
  rw [QG.Scalar.Integration.apparatus_free_add, show t.val - start + (start - t.val) = 0 by ring,
    QG.Scalar.Integration.apparatus_free_zero]

/-- A norm-continuous bounded control gives the two compact column sets on
the actual ordered continuum trajectory. -/
theorem driven_eventuallyBoth_of_continuous (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (D : ∀ i, Native.Driven i P V start stop)
    {U : ℝ → Unitary P.H P.H} (hU : Evolved P V start stop U)
    (hV : ContinuousOn V (Set.Icc start stop)) (u : P.H.E) {ε : ℝ} (hε : 0 < ε) :
    Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ Set.Icc start stop, ‖(D i).U t u - U t u‖ < ε := by
  let I := Set.Icc start stop
  let col (t : ℝ) := U t u
  let app (t : ℝ) := V t (col t)
  have hcol : ContinuousOn col I := reached_continuous hU u
  have happ : ContinuousOn app I := hV.clm_apply hcol
  have hI : IsCompact I := isCompact_Icc
  obtain ⟨B, hB⟩ := hI.bddAbove_image hV.norm
  exact driven_eventuallyBoth_of_compact fit D hU u
    ((hI.image_of_continuousOn hcol).union (hI.image_of_continuousOn happ))
    (fun t ht => ⟨Or.inl ⟨t, ht, rfl⟩, Or.inr ⟨t, ht, rfl⟩⟩)
    (le_max_left 0 B) (fun t ht => (hB ⟨t, ht, rfl⟩).trans (le_max_right 0 B)) hε

open QG.ScalarModel.Shares QG.Canonical.Stations
open QG.ScalarModel.Stations (Record envelope)

private theorem envelope_continuous {K : Hilbert} {h : ℝ → ℝ} {σ : ℝ}
    (hpulse : pulse h σ) (L t : ℝ) (A : Op K) :
    Continuous (envelope c L t σ h A) := by
  have he : envelope c L t σ h A = fun s => (c.hbar / L * h (s / L - t)) • A := by
    funext s
    by_cases hs : |s / L - t| ≤ σ
    · simp [envelope, hs]
    · have hz : h (s / L - t) = 0 :=
        image_eq_zero_of_notMem_tsupport (fun hm => hs (abs_le.mpr (hpulse.2.2.1 hm)))
      simp [envelope, hs, hz]
  rw [he]
  have hh : Continuous h := (hpulse.2.1 0).continuous
  exact (continuous_const.mul (hh.comp ((continuous_id.div_const L).sub continuous_const))).smul
    continuous_const

variable {w : Field x} {S : History → Tangent} {e : QG.Canonical.Background x}
  {b : ℝ} {χ : Test} {H : QG.ScalarModel.Null.Harmonics} {Q : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots Q k} {T : PilotPlan w Q N L C}

private theorem receiveDrive_continuous (D : Reader w S A T) (M : Mask) (r : Record) :
    Continuous (receiveDrive D M r) := by
  classical
  unfold receiveDrive authorizedSwitch
  apply continuous_finsetSum
  intro j _
  split
  · exact envelope_continuous D.pulseLaw _ _ _
  · exact continuous_const

/-- A supplied native receiver drive converges on the full installed
apparatus at fixed design, with one pair of count floors for every disk,
mask and stored record and every stop in each receiver interval. -/
theorem receiver_strong (fit : FullFit x.Q.cutoff x.C x.Q.embed)
    (net : Network w S Q) (n : ℕ) (L : ℝ) (h : net.scale n ≤ L)
    (drive : ∀ d, NativeStation.Reader.Drive ((net.system n L h).get d)) :
    NativeStation.Reader.Strong net n L h drive := by
  classical
  let I := net.system n L h
  let J := Σ d : Fin 5, Mask × ↥(I.pilot d).records
  intro v ε hε bg bs
  have hrow (p : J) : Native.EventuallyBoth (x := x) fun i =>
      ∀ t ∈ Set.Icc (L * (I.pilot p.1).finish) (L * Q.time),
        ‖(drive p.1 i p.2.1 p.2.2).U t (v p.1 p.2.1 p.2.2) -
          (I.get p.1).U p.2.1 p.2.2.val t (v p.1 p.2.1 p.2.2)‖ < ε :=
    driven_eventuallyBoth_of_continuous fit (fun i => drive p.1 i p.2.1 p.2.2)
      ((I.get p.1).evolve p.2.1 p.2.2.val p.2.2.property)
      (receiveDrive_continuous (I.get p.1) p.2.1 p.2.2.val).continuousOn _ hε
  have he (p : J) :
      ∀ᶠ i in (levelGrid bg bs x.Q.cutoff.series.threshold).tail,
        ∀ t ∈ Set.Icc (L * (I.pilot p.1).finish) (L * Q.time),
          ‖(drive p.1 ⟨bg, bs, i⟩ p.2.1 p.2.2).U t (v p.1 p.2.1 p.2.2) -
            (I.get p.1).U p.2.1 p.2.2.val t (v p.1 p.2.1 p.2.2)‖ < ε := by
    obtain ⟨Ng, Ns, hN⟩ := hrow p bg bs
    exact (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mpr
      ⟨max Ng Ns, fun i hg hs => hN i ((le_max_left _ _).trans hg) ((le_max_right _ _).trans hs)⟩
  have hall := (eventually_all_finite (Set.toFinite (Set.univ : Set J))).mpr fun p _ => he p
  obtain ⟨N, hN⟩ := (levelGrid bg bs x.Q.cutoff.series.threshold).rectangle.mp hall
  exact ⟨N, N, fun i hg hs d M r => hN i hg hs ⟨d, M, r⟩ (Set.mem_univ _)⟩


end QG.Scalar.Laboratory.NativeReceiverCompact
