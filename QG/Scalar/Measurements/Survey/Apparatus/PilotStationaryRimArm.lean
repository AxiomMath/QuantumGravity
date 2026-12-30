import QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution
import QG.Scalar.Measurements.Survey.Apparatus.PilotArmSubinterval
import QG.Scalar.Measurements.Survey.Apparatus.PilotRimLiteralOffset
import QG.Recognition.NecessaryContinuity

/-! The original stationary rim flight and its phase register. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Interval NNReal

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Recognition
open ScalarModel.Stations (levels gridScale)
open QG.Scalar.Scattering
open QG.Scalar.Scattering.StrongVolterra (Coefficient)
open QG.Scalar.Binding.ReceiptBoundedEvolution (propagator propagator_integral propagator_continuous)
open private interaction interaction_realInner from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptBoundedEvolution

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- A bounded self-adjoint switched drive on the actual field has a unitary
flight for the original free wait, initialized at the given physical date. -/
theorem pilotFlight_of_bounded_continuous {V : ℝ → Op x.H} {B : ℝ≥0}
    (hB : ∀ t, ‖V t‖ ≤ B) (hV : Continuous V) (hself : ∀ t, IsSelfAdjoint (V t))
    (a : ℝ) :
    ∃ U : ℝ → Unitary x.H x.H, (∀ v, Continuous (fun t => U t v)) ∧
      ∀ t v, let f := fun s => x.wait (a-s) (V s (U s v))
        IntervalIntegrable f volume a t ∧
          x.wait (a-t) (U t v) = v + (-Complex.I/c.hbar) • (∫ s in a..t, f s) := by
  let G : BoundedInteraction.Group x.H := ⟨x.wait, pilotWait_add, fun v =>
    Recognition.waitContinuous x.C v⟩
  let D : Coefficient x.H :=
    ⟨V, B, hB, fun v => hV.clm_apply continuous_const⟩
  let z : ℂ := -Complex.I / c.hbar
  have hz : z.re = 0 := by simp [z, Complex.div_re]
  let K := interaction G D z a
  have hK (t : ℝ) (v : x.H.E) : (⟪v, K.op t v⟫_ℂ).re = 0 :=
    interaction_realInner G D hself hz a t v
  let Q := propagator K hK a
  let U (t : ℝ) := (Q t).trans (G.U (t-a))
  have hU (v : x.H.E) : Continuous (fun t => U t v) :=
    G.continuous_joint.comp ((continuous_id.sub continuous_const).prodMk
      (propagator_continuous K hK a v))
  have hback (t : ℝ) (v : x.H.E) : x.wait (a-t) (U t v) = Q t v := by
    change G.U (a-t) (G.U (t-a) (Q t v)) = Q t v
    rw [G.add, show a-t+(t-a) = 0 by ring, G.zero]
  refine ⟨U, hU, fun t v => ?_⟩
  let f (s : ℝ) := x.wait (a-s) (V s (U s v))
  have hf : Continuous f :=
    G.continuous_joint.comp ((continuous_const.sub continuous_id).prodMk
      (D.continuous_apply (hU v)))
  change IntervalIntegrable f volume a t ∧ x.wait (a-t) (U t v) = v + z • ∫ s in a..t, f s
  refine ⟨hf.intervalIntegrable _ _, ?_⟩
  rw [hback, ← intervalIntegral.integral_smul]
  exact propagator_integral K hK a t v

private def rimAxis (i : Fin 6) (K : ℝ) (f : TT) : Amp :=
  if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
  else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)

private theorem rimAxis_valid (i : Fin 6) (K : ℝ) (f : TT) :
    Amplitude (rimAxis (c := c) i K f) := by
  unfold rimAxis
  split <;> rw [← Complex.coe_smul] <;>
    exact Boson.amplitude_smul _ (Boson.amplitude_valid c.quantum _)

private def rimSaturation (D : PilotSettings.Design) (p : ℕ) (s : ℝ) : ℂ :=
  ↑(Real.sqrt p * D.saturation (s / Real.sqrt p))

private theorem rimSaturation_norm_symmetric (D : PilotSettings.Design) (a : Amp)
    (p : ℕ) {B : ℝ} (hB : ∀ s, |D.saturation s| ≤ B) :
    ‖(w.Φ (dilate L a)).bounded (rimSaturation D p)‖ ≤ Real.sqrt p * B ∧
      IsSelfAdjoint ((w.Φ (dilate L a)).bounded (rimSaturation D p)) := by
  let F := rimSaturation D p
  have hcont : Continuous F := Complex.continuous_ofReal.comp
    (continuous_const.mul ((D.saturationSmooth 0).continuous.comp (by fun_prop)))
  have hnorm (s : ℝ) : ‖F s‖ ≤ Real.sqrt p * B := by
    simp only [F, rimSaturation, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact mul_le_mul_of_nonneg_left (hB _) (Real.sqrt_nonneg _)
  have hBorel : IsBoundedBorel F := ⟨hcont.measurable, _, hnorm⟩
  change ‖(w.Φ (dilate L a)).bounded F‖ ≤ _ ∧
    IsSelfAdjoint ((w.Φ (dilate L a)).bounded F)
  refine ⟨boundedNorm _ hBorel ((norm_nonneg _).trans (hnorm 0)) hnorm, ?_⟩
  rw [ContinuousLinearMap.isSelfAdjoint_iff', boundedAdj _ hBorel]
  congr 1
  funext s
  exact Complex.conj_ofReal _

private theorem rimOffset_dominates_pulse {h₀ : ℝ → ℝ} (train : RimBumpTrain h₀)
    {B k : ℝ} (hB : 0 ≤ B) (hk : ∀ j, B * |train.weight j| ≤ k) (u : ℝ) :
    |h₀ u| * B ≤ train.offsetProfile k u := by
  have hsum : |h₀ u| ≤ ∑ j, |train.weight j| * train.bump j u := by
    rw [congrFun train.pulse_eq u]
    simpa only [abs_mul, abs_of_nonneg (train.nonneg _ _)] using
      (Finset.abs_sum_le_sum_abs (fun j => train.weight j * train.bump j u) Finset.univ)
  calc
    |h₀ u| * B ≤ (∑ j, |train.weight j| * train.bump j u) * B :=
      mul_le_mul_of_nonneg_right hsum hB
    _ = ∑ j, (B * |train.weight j|) * train.bump j u := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    _ ≤ ∑ j, k * train.bump j u :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hk j) (train.nonneg j u)
    _ = train.offsetProfile k u := (Finset.mul_sum _ _ _).symm

private theorem rimQuadratic_nonneg (G : Op x.H) {offset force : ℝ}
    (hbound : |force| * ‖G‖ ≤ offset) (v : x.H.E) :
    0 ≤ (⟪v, (offset • (1 : Op x.H) + force • G) v⟫_ℂ).re := by
  have hInner : |(⟪v, G v⟫_ℂ).re| ≤ ‖G‖ * ‖v‖ ^ 2 := calc
    _ ≤ ‖⟪v, G v⟫_ℂ‖ := Complex.abs_re_le_norm _
    _ ≤ ‖v‖ * ‖G v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖G‖ * ‖v‖) := mul_le_mul_of_nonneg_left (G.le_opNorm v) (norm_nonneg _)
    _ = _ := by ring
  have hTerm : |force * (⟪v, G v⟫_ℂ).re| ≤ offset * ‖v‖ ^ 2 := calc
    _ = |force| * |(⟪v, G v⟫_ℂ).re| := abs_mul _ _
    _ ≤ |force| * (‖G‖ * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hInner (abs_nonneg _)
    _ = (|force| * ‖G‖) * ‖v‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbound (sq_nonneg _)
  have hReal :
      (⟪v, (offset • (1 : Op x.H) + force • G) v⟫_ℂ).re =
        offset * ‖v‖ ^ 2 + force * (⟪v, G v⟫_ℂ).re := by
    simp [one_apply_eq_self, ← Complex.coe_smul, inner_self_eq_norm_sq_to_K,
      ← Complex.ofReal_pow, Complex.mul_re]
  rw [hReal]
  linarith [(abs_le.mp hTerm).1]

private theorem scaled_profile_zero {g : ℝ → ℝ} (hg : tsupport g ⊆ Ioo 0 1)
    {start τ t : ℝ} (hτ : 0 < τ) (ht : t ∉ Icc start (start + τ)) :
    g ((t-start)/τ) = 0 := by
  apply image_eq_zero_of_notMem_tsupport
  intro hm
  obtain ⟨h0, h1⟩ := hg hm
  exact ht ⟨by linarith [(div_pos_iff_of_pos_right hτ).mp h0],
    by linarith [(div_lt_iff₀ hτ).mp h1]⟩

/-- Construct the stationary rim arm on the supplied TT tensor and scheduled
start, using the original rounded phase grid and common unsigned offset. -/
theorem exists_pilotStationaryRimArm (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (D : PilotSettings.Design) (i : Fin 6) (hi : i.val < 2) (f : TT)
    {K : ℝ} (hK : 0 < K) (start : ℝ) {h₀ : ℝ → ℝ} (shape : ScalarModel.Stations.probeShape h₀)
    (train : RimBumpTrain h₀) (sample : ℝ → ℝ)
    (hsmooth : ∀ m : ℕ, ContDiff ℝ m sample) (hsupport : tsupport sample ⊆ Ioo 0 1)
    (hsampled : ∃ j : Fin (levels N i K), sample ((j.val : ℝ) / levels N i K) ≠ 0)
    {B : ℝ} (hB : ∀ s, |D.saturation s| ≤ B)
    (hOffset : ∀ j, B * |train.weight j| ≤ D.offset i) :
    ∃ a : Arm w L,
      a.start = start ∧ a.P = levels N i K ∧ a.P = ⌊(N : ℝ)^4 * gridScale N / K⌋₊ ∧
      K * (a.stop - a.start) = D.rimX (decide (i ≠ 0)) * gridScale N ∧
      a.h = (fun t => h₀ ((t-a.start)/(a.stop-a.start))/(a.stop-a.start)) ∧
      (∀ t, a.axis t = if i = 0 then Real.sqrt (c.hbar/K) • amplitude c.hbar ((f,0),0)
        else Real.sqrt (c.hbar*K) • amplitude c.hbar (0,f,0)) ∧
      (∀ t, a.cut t = 1) ∧
      (∀ t, a.generator t = (w.Φ (dilate L (a.axis t))).bounded
        (fun r => ↑(Real.sqrt a.P * D.saturation (r/Real.sqrt a.P)))) ∧
      RimLiteralOffset a train (D.offset i) ∧
      a.sample = sample ∧ (∀ j : Fin a.P,
        a.weights j = sample ((j.val : ℝ) / a.P) /
          Real.sqrt (∑ k : Fin a.P, sample ((k.val : ℝ) / a.P)^2)) ∧
      (∀ j v, Continuous (fun t => a.U j t v)) ∧
      (∀ r < a.P, a.branch r =
        ∑ j, ((a.weights j / Real.sqrt a.P : ℝ) * cis (-2*Real.pi*r*j.val/a.P)) •
          unitaryOp (a.U j (L*a.stop))) := by
  let p := levels N i K
  let τ := D.rimX (decide (i ≠ 0)) * gridScale N / K
  have hz : 0 < gridScale N := Real.rpow_pos_of_pos (Nat.cast_pos.mpr hN) _
  have hτ : 0 < τ := div_pos (mul_pos (D.rimXPositive _) hz) hK
  have hdiff : start + τ - start = τ := by ring
  let h (t : ℝ) := h₀ ((t-start)/τ)/τ
  have hh (n : ℕ) : ContDiff ℝ n h :=
    ((shape.1 n).comp (by fun_prop)).div_const _
  have hSupp : tsupport h ⊆ Icc start (start+τ) := by
    apply closure_minimal _ isClosed_Icc
    intro t ht
    by_contra ht'
    exact ht (by simp [h, scaled_profile_zero shape.2.1 hτ ht'])
  let axis := rimAxis (c := c) i K f
  let gen := (w.Φ (dilate L axis)).bounded (rimSaturation D p)
  obtain ⟨hGen, hSymm⟩ := rimSaturation_norm_symmetric (w := w) (L := L) D axis p hB
  let offset (t : ℝ) := (c.hbar / L * ((p : ℝ) / τ)) *
    train.offsetProfile (D.offset i) ((t / L - start) / τ)
  let force (j : Fin p) (t : ℝ) := -c.hbar/L * Real.sqrt j.val * h (t/L)
  let V (j : Fin p) (t : ℝ) := offset t • (1 : Op x.H) + force j t • gen
  have hOff : 0 ≤ c.hbar / L * ((p : ℝ) / τ) :=
    mul_nonneg (div_nonneg c.quantum.le hL.le) (div_nonneg (Nat.cast_nonneg _) hτ.le)
  have hDom (j : Fin p) (t : ℝ) : |force j t| * ‖gen‖ ≤ offset t := by
    let u := (t/L-start)/τ
    have hMono : Real.sqrt j.val * ‖gen‖ ≤ (p : ℝ) * B := calc
      _ ≤ Real.sqrt p * (Real.sqrt p * B) :=
        mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)) hGen
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = _ := by rw [← mul_assoc, ← pow_two, Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      |force j t| * ‖gen‖ =
          (c.hbar/L/τ) * ((Real.sqrt j.val * ‖gen‖) * |h₀ u|) := by
        simp only [force, h, u, abs_mul, abs_div, abs_neg, abs_of_pos c.quantum,
          abs_of_pos hL, abs_of_pos hτ, abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ (c.hbar/L/τ) * (((p : ℝ) * B) * |h₀ u|) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hMono (abs_nonneg _))
          (div_nonneg (div_nonneg c.quantum.le hL.le) hτ.le)
      _ = (c.hbar/L*((p : ℝ)/τ)) * (|h₀ u| * B) := by ring
      _ ≤ offset t := mul_le_mul_of_nonneg_left
        (rimOffset_dominates_pulse train ((abs_nonneg _).trans (hB 0)) hOffset u) hOff
  have hV (j : Fin p) : Continuous (V j) := by
    have hoff : Continuous offset := continuous_const.mul
      ((train.offsetProfile_smooth (D.offset i)).continuous.comp (by fun_prop))
    have hforce : Continuous (force j) := continuous_const.mul ((hh 0).continuous.comp (by fun_prop))
    exact (hoff.smul continuous_const).add (hforce.smul continuous_const)
  have hSym (j : Fin p) (t : ℝ) : IsSelfAdjoint (V j t) := by
    have hStar : star gen = gen := hSymm.star_eq
    simp [V, IsSelfAdjoint, star_add, star_smul, hStar]
  have hCompact (j : Fin p) : HasCompactSupport (V j) := by
    refine (isCompact_Icc (a := L*start) (b := L*(start+τ))).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_Icc)
    intro t ht
    by_contra ho
    have ho' : t/L ∉ Icc start (start+τ) := by
      intro hm
      exact ho ⟨by simpa only [mul_comm L] using (le_div_iff₀ hL).mp hm.1,
        by simpa only [mul_comm L] using (div_le_iff₀ hL).mp hm.2⟩
    exact ht (by simp [V, offset, force, h, scaled_profile_zero shape.2.1 hτ ho',
      scaled_profile_zero (train.offsetProfile_support (D.offset i)) hτ ho'])
  have hFlight (j : Fin p) :
      ∃ U : ℝ → Unitary x.H x.H, (∀ v, Continuous (fun t => U t v)) ∧
        ∀ t v, let g := fun s => x.wait (L*start-s) (V j s (U s v))
          IntervalIntegrable g volume (L*start) t ∧
            x.wait (L*start-t) (U t v) =
              v + (-Complex.I/c.hbar) • (∫ s in (L*start)..t, g s) := by
    obtain ⟨M, hM⟩ := (hCompact j).exists_bound_of_continuous (hV j)
    exact pilotFlight_of_bounded_continuous (x := x) (B := M.toNNReal)
      (fun t => (hM t).trans M.le_coe_toNNReal) (hV j) (hSym j) (L*start)
  choose U hU hFlight using hFlight
  let mass := ∑ j : Fin p, sample ((j.val : ℝ)/p)^2
  have hMass : 0 < mass := by
    obtain ⟨j, hj⟩ := hsampled
    exact (sq_pos_of_ne_zero hj).trans_le
      (Finset.single_le_sum (f := fun k : Fin p => sample ((k.val : ℝ)/p)^2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ j))
  let weights (j : Fin p) := sample ((j.val : ℝ)/p) / Real.sqrt mass
  have hnorm : (∑ j, weights j ^ 2) = 1 := by
    simp_rw [weights, div_pow]
    rw [← Finset.sum_div, Real.sq_sqrt hMass.le, div_self hMass.ne']
  let a : Arm w L :=
    { start := start
      stop := start + τ
      forward := lt_add_of_pos_right _ hτ
      h := h
      axis := fun _ => axis
      valid := ⟨hh, hSupp, fun _ => rimAxis_valid _ _ _⟩
      P := p
      sample := sample
      bump := ⟨hsmooth, hsupport⟩
      weights := weights
      normalized := ⟨hnorm, (Real.sqrt mass)⁻¹, inv_pos.mpr (Real.sqrt_pos.2 hMass),
        fun _ => by simp only [weights, div_eq_mul_inv, mul_comm]⟩
      generator := fun _ => gen
      H := V
      cut := fun _ => 1
      projection := fun _ => by simp
      offset := offset
      force := fun j t => ⟨by simp [V, force], rimQuadratic_nonneg gen (hDom j t)⟩
      U := U
      flight := fun j t _ v => hFlight j t v }
  refine ⟨a, rfl, rfl, ?_, ?_, ?_, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_, rfl,
    fun _ => rfl, hU, ?_⟩
  · simp [a, p, levels, hi]
  · change K * (start + τ - start) = _
    rw [hdiff, mul_comm, div_mul_cancel₀ _ hK.ne']
  · change h = (fun t => h₀ ((t-start)/(start+τ-start))/(start+τ-start))
    rw [hdiff]
  · change offset = fun t => (c.hbar / L * ((p : ℝ) / (start+τ-start))) *
      train.offsetProfile (D.offset i) ((t/L-start)/(start+τ-start))
    rw [hdiff]
  · intro r hr
    simp only [Arm.branch, ite_eq_left hr]

end QG.Scalar.Laboratory.NativePilotAdmission
