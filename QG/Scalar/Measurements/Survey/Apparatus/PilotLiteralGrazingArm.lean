import QG.Scalar.Measurements.Survey.Apparatus.PilotStationaryRimArm
import QG.Scalar.Measurements.Survey.Apparatus.PilotPairedCoefficientExtension
import QG.Scalar.Measurements.Survey.Apparatus.PilotReachedGrazingJets

/-! The two original grazing switches on the fixed registered oscillator cuts. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Interval Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel hiding raise
open ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources PilotSettings Recognition
open ScalarModel.Stations (armPair levels)
open private rimQuadratic_nonneg from QG.Scalar.Measurements.Survey.Apparatus.PilotStationaryRimArm
open private contDiffOne_extension_of_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotPairedCoefficientExtension
open private grazingOccupations grazingTransfer upward downward ladder_eq mem_grazingOccupations
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingCompression
open private occupationColumns_total occupationTotal columnMap columnMap_adjoint raise lower
  from QG.Scalar.BlackHoles.Records.OpticalTransport.CappedOccupationLift

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

private theorem literalGrazing_linearCut {ι : Type} [Fintype ι]
    (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ) (u : ι → Bool → ℝ) :
    linearCut T u cap cut (grazingCompression T cut cap u) := by
  intro n v
  rw [ladder_eq, map_sum]
  simp only [grazingCompression, grazingTransfer, sum_apply, add_apply, smul_apply,
    ContinuousLinearMap.comp_apply, columnMap_adjoint]
  have hCol (m : ι → ℕ) :
      (∑ i, (upward u m i • cut (columnMap T.toColumns (raise m i) (if m = n then v else 0)) +
        downward u m i • cut (columnMap T.toColumns (lower m i) (if m = n then v else 0)))) =
      if m = n then ∑ i, (upward u n i • cut (T.V (raise n i) v) +
          downward u n i • cut (T.V (lower n i) v)) else 0 := by
    by_cases hm : m = n
    · subst m
      simp only [ite_true]
      rfl
    · simp [hm]
  simp_rw [hCol, Finset.sum_ite_eq', mem_grazingOccupations, map_add, map_smul, occupationTotal,
    Nat.cast_sum]

private theorem literalGrazing_sandwich {ι : Type} [Fintype ι]
    (T : OscFrame w ι) (cut : Op x.H) (cap : ℝ) (u : ι → Bool → ℝ)
    (hproj : cut * cut = cut)
    (hcut : ∀ n v, cut (T.V n v) = if (∑ i, (n i : ℝ)) ≤ cap then T.V n v else 0) :
    cut * grazingCompression T cut cap u * cut = grazingCompression T cut cap u := by
  apply onTotal (occupationColumns_total T.toColumns)
  rintro ⟨n, v⟩
  let G := grazingCompression T cut cap u
  change cut (G (cut (T.V n v))) = G (T.V n v)
  have hCol := literalGrazing_linearCut T cut cap u n v
  change G (T.V n v) = _ at hCol
  rw [hcut, hCol]
  by_cases hn : (∑ i, (n i : ℝ)) ≤ cap
  · rw [ite_eq_left hn, ite_eq_left hn, hCol, ite_eq_left hn]
    exact DFunLike.congr_fun hproj _
  · simp [hn]

private theorem literalGrazing_endBump (D : Design) {N : ℕ} (hN : 0 < N) (i : Fin 6) :
    (∀ n : ℕ, ContDiff ℝ n (D.endBump N i)) ∧
      (∀ t, 0 ≤ D.endBump N i t) ∧ (∫ t, D.endBump N i t) = 1 := by
  let W := D.width i / (N : ℝ)
  have hW : 0 < W := div_pos (D.widthPositive i) (Nat.cast_pos.mpr hN)
  refine ⟨fun n => ((D.bumpSmooth i n).comp (by fun_prop)).div_const W,
    fun t => div_nonneg (D.bumpNonnegative i _) hW.le, ?_⟩
  change (∫ t, D.bump i (t / W) / W) = 1
  simp_rw [div_eq_mul_inv, mul_comm _ W⁻¹]
  rw [integral_const_mul, Measure.integral_comp_mul_left, inv_inv,
    abs_of_pos hW, D.bumpUnit, smul_eq_mul, mul_one, inv_mul_cancel₀ hW.ne']

private theorem literalGrazing_bump_zero {u : ℝ → ℝ} {date : Bool → ℝ} {side : Bool}
    {t : ℝ} (ht : t ∉ bumpDates u (date side)) : u (t-date side) = 0 :=
  image_eq_zero_of_notMem_tsupport (f := fun s => u (s-date side)) ht

private theorem literalGrazing_abs_pair {u : ℝ → ℝ} {date : Bool → ℝ}
    (hu : ∀ t, 0 ≤ u t) (hd : Disjoint (bumpDates u (date false)) (bumpDates u (date true))) (t : ℝ) :
    |u (t-date false) - u (t-date true)| = u (t-date false) + u (t-date true) := by
  by_cases ht : t ∈ bumpDates u (date false)
  · rw [literalGrazing_bump_zero (date := date) (side := true) (fun hy => disjoint_left.mp hd ht hy),
      sub_zero, add_zero, abs_of_nonneg (hu _)]
  · rw [literalGrazing_bump_zero (date := date) (side := false) ht,
      zero_sub, zero_add, abs_neg, abs_of_nonneg (hu _)]

private def grazingAt {A : Type} [Zero A] (u : ℝ → ℝ) (date : Bool → ℝ)
    (f : Bool → ℝ → A) (t : ℝ) : A :=
  if t ∈ bumpDates u (date false) then f false t
  else if t ∈ bumpDates u (date true) then f true t else 0

private theorem grazingAt_eq {A : Type} [Zero A] {u : ℝ → ℝ} {date : Bool → ℝ}
    (hd : Disjoint (bumpDates u (date false)) (bumpDates u (date true)))
    (f : Bool → ℝ → A) (side : Bool) {t : ℝ} (ht : t ∈ bumpDates u (date side)) :
    grazingAt u date f t = f side t := by
  cases side with
  | false => simp [grazingAt, ht]
  | true =>
    have hf : t ∉ bumpDates u (date false) := fun h => disjoint_left.mp hd h ht
    simp [grazingAt, hf, ht]

private theorem literalGrazing_pulse_product {u : ℝ → ℝ} {date : Bool → ℝ}
    (hd : Disjoint (bumpDates u (date false)) (bumpDates u (date true)))
    (G : Bool → ℝ → Op x.H) (t : ℝ) :
    (u (t-date false) - u (t-date true)) • grazingAt u date G t =
      u (t-date false) • G false t - u (t-date true) • G true t := by
  by_cases hf : t ∈ bumpDates u (date false)
  · have ht : t ∉ bumpDates u (date true) := fun ht => disjoint_left.mp hd hf ht
    simp [grazingAt, hf, literalGrazing_bump_zero ht]
  · simp only [grazingAt, hf, ite_false, literalGrazing_bump_zero hf, zero_sub, zero_smul, neg_smul]
    split
    · rfl
    · rename_i ht
      simp [literalGrazing_bump_zero ht]

private theorem literalGrazing_axis_valid (E : BumpFrame w) (K t : ℝ) :
    Amplitude (synthesis (E.q K) (E.p K) (E.coefficients t)) := by
  unfold synthesis
  apply Finset.sum_induction _ Amplitude (fun _ _ => Boson.amplitude_add) Boson.zero_amplitude
  intro j _
  apply Boson.amplitude_add
  · unfold BumpFrame.q
    simp only [← Complex.coe_smul]
    exact Boson.amplitude_smul _ (Boson.amplitude_smul _ (Boson.amplitude_valid c.quantum _))
  · unfold BumpFrame.p
    simp only [← Complex.coe_smul]
    exact Boson.amplitude_smul _ (Boson.amplitude_smul _ (Boson.amplitude_valid c.quantum _))

private theorem literalGrazing_axis_span (E : BumpFrame w) (K t : ℝ) :
    synthesis (E.q K) (E.p K) (E.coefficients t) ∈
      Submodule.span ℝ (range (E.q K) ∪ range (E.p K)) := by
  apply Submodule.sum_mem _
  intro j _
  exact Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl (mem_range_self j))))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr (mem_range_self j))))

/-- Construct the original two-ended arm with its exact occupation cuts and
coefficient paths. Regularity and bounds are needed only on the powered dates. -/
theorem exists_pilotLiteralGrazingArm (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (D : Design) (i : Fin 6) (hi : 2 ≤ i.val) {C K start stop : ℝ} (hC : 0 ≤ C)
    (hforward : start < stop) (E : Bool → BumpFrame w) (date : Bool → ℝ)
    (horder : date false < date true)
    (hDates : ∀ side, bumpDates (D.endBump N i) (date side) ⊆ Icc start stop)
    (hDisjoint : Disjoint (bumpDates (D.endBump N i) (date false)) (bumpDates (D.endBump N i) (date true)))
    (hProjection : ∀ side, (E side).cut * (E side).cut = (E side).cut ∧ IsSelfAdjoint (E side).cut)
    (hNumber : ∀ side (n : Fin (E side).n → ℕ) v, (E side).cut ((E side).frame.V n v) =
      if (∑ j, (n j : ℝ)) ≤ C * levels N i K then (E side).frame.V n v else 0)
    (coefficients : (side : Bool) → ℝ → Fin (E side).n → Bool → ℝ)
    (hMatch : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
      (E side).coefficients t = coefficients side t)
    (hRegular : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) → ContDiffAt ℝ 1 (coefficients side) t)
    (hOffset : ∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
      2 * ‖grazingQuadratureVector ((E side).coefficients t)‖ * Real.sqrt C ≤ D.offset i)
    (sample : ℝ → ℝ) (hsmooth : ∀ m : ℕ, ContDiff ℝ m sample) (hsupport : tsupport sample ⊆ Ioo 0 1)
    (hsampled : ∃ j : Fin (levels N i K), sample ((j.val : ℝ) / levels N i K) ≠ 0) :
    ∃ a : Arm w L,
      a.start = start ∧ a.stop = stop ∧ a.P = levels N i K ∧ a.P = ⌊(N : ℝ)^(7/4:ℝ)⌋₊ ∧
      armPair (D.endBump N i) (date false) (date true) a.h ∧
      (∀ t, a.offset t = c.hbar/L * D.offset i * a.P * |a.h (t/L)|) ∧
      (∀ side t, t ∈ bumpDates (D.endBump N i) (date side) →
        a.cut t = (E side).cut ∧
        a.axis t ∈ Submodule.span ℝ (range ((E side).q K) ∪ range ((E side).p K)) ∧
        a.axis t = synthesis ((E side).q K) ((E side).p K) ((E side).coefficients t) ∧
        linearCut (E side).frame ((E side).coefficients t) (C*a.P) (E side).cut
          ((E side).cut * a.generator t * (E side).cut)) ∧
      (∀ j, ContDiff ℝ 1 (a.H j)) ∧
      a.sample = sample ∧ (∀ j : Fin a.P, a.weights j = sample ((j.val : ℝ)/a.P) /
        Real.sqrt (∑ k : Fin a.P, sample ((k.val : ℝ)/a.P)^2)) := by
  let p := levels N i K
  let u := D.endBump N i
  let h (s : ℝ) := u (s-date false) - u (s-date true)
  obtain ⟨hu, huPos, huUnit⟩ := literalGrazing_endBump D hN i
  have hh (m : ℕ) : ContDiff ℝ m h := ((hu m).comp (by fun_prop)).sub ((hu m).comp (by fun_prop))
  have hSupp : tsupport h ⊆ Icc start stop := by
    apply closure_minimal _ isClosed_Icc
    intro s hs
    by_contra hout
    apply hs
    change u (s-date false) - u (s-date true) = 0
    rw [literalGrazing_bump_zero (u := u) (date := date) (side := false) (fun ht => hout (hDates false ht)),
      literalGrazing_bump_zero (u := u) (date := date) (side := true) (fun ht => hout (hDates true ht)), sub_zero]
  let axis := grazingAt u date (fun side t =>
    synthesis ((E side).q K) ((E side).p K) ((E side).coefficients t))
  let cut := grazingAt u date (fun side _ => (E side).cut)
  let G (side : Bool) (s : ℝ) :=
    grazingCompression (E side).frame (E side).cut (C*p) ((E side).coefficients s)
  let gen := grazingAt u date G
  have hGenActive (s : ℝ) : cut s * gen s * cut s = gen s := by
    by_cases hf : s ∈ bumpDates u (date false)
    · simp only [cut, gen, grazingAt, ite_eq_left hf]
      exact literalGrazing_sandwich _ _ _ _ (hProjection false).1 (hNumber false)
    · by_cases ht : s ∈ bumpDates u (date true)
      · simp only [cut, gen, grazingAt, ite_eq_right hf, ite_eq_left ht]
        exact literalGrazing_sandwich _ _ _ _ (hProjection true).1 (hNumber true)
      · simp [cut, gen, grazingAt, hf, ht]
  have hAxis (s : ℝ) : Amplitude (axis s) := by
    unfold axis grazingAt
    split
    · exact literalGrazing_axis_valid _ _ _
    · split
      · exact literalGrazing_axis_valid _ _ _
      · exact Boson.zero_amplitude
  have hProj (s : ℝ) : cut s * cut s = cut s ∧ IsSelfAdjoint (cut s) := by
    unfold cut grazingAt
    split
    · exact hProjection false
    · split
      · exact hProjection true
      · simp
  have hcap : 0 ≤ C * (p : ℝ) := mul_nonneg hC (Nat.cast_nonneg _)
  have hBound (side : Bool) {s : ℝ} (hs : s ∈ bumpDates u (date side)) :
      ‖G side s‖ ≤ D.offset i * Real.sqrt p := calc
    ‖G side s‖ ≤ 2 * ‖grazingQuadratureVector ((E side).coefficients s)‖ * Real.sqrt (C*p) :=
      grazingCompression_sharp_norm _ _ _ hcap (hNumber side) _
    _ = (2 * ‖grazingQuadratureVector ((E side).coefficients s)‖ * Real.sqrt C) * Real.sqrt p := by
      rw [Real.sqrt_mul hC]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (hOffset side s hs) (Real.sqrt_nonneg _)
  have hGenBound (s : ℝ) : ‖gen s‖ ≤ D.offset i * Real.sqrt p := by
    unfold gen grazingAt
    split
    · rename_i hf
      exact hBound false hf
    · split
      · rename_i ht
        exact hBound true ht
      · rw [norm_zero]
        exact mul_nonneg (D.offsetPositive i).le (Real.sqrt_nonneg _)
  have hGenSym (s : ℝ) : IsSelfAdjoint (gen s) := by
    unfold gen grazingAt
    split
    · exact grazingCompression_selfAdjoint _ _ _ hcap (hNumber false) _
    · split
      · exact grazingCompression_selfAdjoint _ _ _ hcap (hNumber true) _
      · simp
  let offset (t : ℝ) := c.hbar/L * D.offset i * (p : ℝ) * |h (t/L)|
  let k (j : Fin p) := -c.hbar/L * Real.sqrt j.val
  let V (j : Fin p) (t : ℝ) := offset t • (1 : Op x.H) + (k j * h (t/L)) • gen (t/L)
  have hDom (j : Fin p) (t : ℝ) : |k j * h (t/L)| * ‖gen (t/L)‖ ≤ offset t := by
    have hJ : Real.sqrt j.val * ‖gen (t/L)‖ ≤ D.offset i * p := calc
      _ ≤ Real.sqrt p * (D.offset i * Real.sqrt p) :=
        mul_le_mul (Real.sqrt_le_sqrt (Nat.cast_le.mpr j.isLt.le)) (hGenBound (t/L))
          (norm_nonneg _) (Real.sqrt_nonneg _)
      _ = D.offset i * (Real.sqrt p)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg _)]
    calc
      _ = (c.hbar/L * |h (t/L)|) * (Real.sqrt j.val * ‖gen (t/L)‖) := by
        simp only [k, abs_mul, abs_div, abs_neg, abs_of_pos c.quantum, abs_of_pos hL,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        ring
      _ ≤ (c.hbar/L * |h (t/L)|) * (D.offset i * p) :=
        mul_le_mul_of_nonneg_left hJ (mul_nonneg (div_nonneg c.quantum.le hL.le) (abs_nonneg _))
      _ = offset t := by unfold offset; ring
  have hSym (j : Fin p) (t : ℝ) : IsSelfAdjoint (V j t) := by
    simp [V, IsSelfAdjoint, star_add, star_smul, (hGenSym (t/L)).star_eq]
  have hCoeffCompact (side : Bool) : IsCompact (bumpDates u (date side)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) (hDates side)
  have hExtensions (side : Bool) :=
    contDiffOne_extension_of_compact (hCoeffCompact side) (hRegular side)
  choose coeff hCoeff using hExtensions
  let Ge (side : Bool) (s : ℝ) :=
    grazingCompression (E side).frame (E side).cut (C*p) (coeff side s)
  have hBump (side : Bool) (s : ℝ) :
      u (s-date side) • G side s = u (s-date side) • Ge side s := by
    by_cases hs : s ∈ bumpDates u (date side)
    · change _ = u (s-date side) • grazingCompression _ _ _ (coeff side s)
      rw [((hCoeff side).2 s hs).eq_of_nhds, ← hMatch side s hs]
    · simp [literalGrazing_bump_zero hs]
  have hSmoothV (j : Fin p) : ContDiff ℝ 1 (V j) := by
    have hOff : ContDiff ℝ 1 offset := by
      have hEq : offset = fun t => c.hbar/L * D.offset i * (p : ℝ) *
          (u (t/L-date false) + u (t/L-date true)) := by
        funext t
        exact congrArg _ (literalGrazing_abs_pair huPos hDisjoint (t/L))
      rw [hEq]
      exact contDiff_const.mul (((hu 1).comp (by fun_prop)).add ((hu 1).comp (by fun_prop)))
    have hprod (side : Bool) : ContDiff ℝ 1 (fun t => u (t/L-date side) • Ge side (t/L)) := by
      have hG : ContDiff ℝ 1 (Ge side) :=
        (grazingCompressionCLM (E side).frame (E side).cut (C*p)).contDiff.comp (hCoeff side).1
      exact ((hu 1).comp (by fun_prop)).smul (hG.comp (by fun_prop))
    have hEq : V j = fun t => offset t • (1 : Op x.H) + k j •
        (u (t/L-date false) • Ge false (t/L) - u (t/L-date true) • Ge true (t/L)) := by
      funext t
      change offset t • (1 : Op x.H) + (k j * h (t/L)) • gen (t/L) = _
      rw [show (k j * h (t/L)) • gen (t/L) = k j • (h (t/L) • gen (t/L)) from
        (smul_smul (k j) (h (t/L)) (gen (t/L))).symm]
      rw [show h (t/L) • gen (t/L) = _ from literalGrazing_pulse_product hDisjoint G _,
        hBump false, hBump true]
    rw [hEq]
    exact (hOff.smul contDiff_const).add ((contDiff_const (c := k j)).smul ((hprod false).sub (hprod true)))
  have hCompact (j : Fin p) : HasCompactSupport (V j) := by
    refine (isCompact_Icc (a := L*start) (b := L*stop)).of_isClosed_subset
      isClosed_closure (closure_minimal ?_ isClosed_Icc)
    intro t ht
    by_contra hout
    have ho : t/L ∉ tsupport h := by
      intro hm
      obtain ⟨ha,hb⟩ := hSupp hm
      exact hout ⟨by simpa only [mul_comm L] using (le_div_iff₀ hL).mp ha,
        by simpa only [mul_comm L] using (div_le_iff₀ hL).mp hb⟩
    exact ht (by simp [V, offset, image_eq_zero_of_notMem_tsupport ho])
  have hFlight (j : Fin p) :
      ∃ U : ℝ → Unitary x.H x.H, (∀ v, Continuous (fun t => U t v)) ∧
        ∀ t v, let g := fun s => x.wait (L*start-s) (V j s (U s v))
          IntervalIntegrable g volume (L*start) t ∧
            x.wait (L*start-t) (U t v) =
              v + (-Complex.I/c.hbar) • (∫ s in (L*start)..t, g s) := by
    obtain ⟨M, hM⟩ := (hCompact j).exists_bound_of_continuous (hSmoothV j).continuous
    exact pilotFlight_of_bounded_continuous (x := x) (B := M.toNNReal)
      (fun t => (hM t).trans M.le_coe_toNNReal) (hSmoothV j).continuous (hSym j) (L*start)
  choose U _ hFlight using hFlight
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
      stop := stop
      forward := hforward
      h := h
      axis := axis
      valid := ⟨hh, hSupp, hAxis⟩
      P := p
      sample := sample
      bump := ⟨hsmooth, hsupport⟩
      weights := weights
      normalized := ⟨hnorm, (Real.sqrt mass)⁻¹, inv_pos.mpr (Real.sqrt_pos.2 hMass),
        fun _ => by simp only [weights, div_eq_mul_inv, mul_comm]⟩
      generator := gen
      H := V
      cut := cut
      projection := hProj
      offset := offset
      force := fun j t => ⟨by rw [hGenActive], rimQuadratic_nonneg _ (hDom j t)⟩
      U := U
      flight := fun j t _ v => hFlight j t v }
  refine ⟨a, rfl, rfl, rfl, ?_, ⟨horder, hu, huPos, huUnit, rfl⟩, fun _ => rfl, ?_,
    hSmoothV, rfl, fun _ => rfl⟩
  · simp [a, p, levels, Nat.not_lt.mpr hi]
  · intro side t ht
    have hCut : cut t = (E side).cut := grazingAt_eq hDisjoint _ side ht
    have hAx : axis t = synthesis ((E side).q K) ((E side).p K) ((E side).coefficients t) :=
      grazingAt_eq hDisjoint _ side ht
    refine ⟨hCut, ?_, hAx, ?_⟩
    · change axis t ∈ _
      rw [hAx]
      exact literalGrazing_axis_span _ _ _
    change linearCut _ _ _ _ ((E side).cut * gen t * (E side).cut)
    rw [← hCut, hGenActive, show gen t = G side t from grazingAt_eq hDisjoint _ side ht, hCut]
    exact literalGrazing_linearCut _ _ _ _

section Endpoints

variable {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C K ε : ℝ}

/-- The arm laws supplied by the switch constructor combine with the exact
localization and placement tests in the original endpoint contract. -/
theorem literalGrazing_endpointWindow (a : Arm w L) (prediction : P.box) (disk : Fin 5)
    (y p : ℝ → Space3) (u : ℝ → ℝ) (d : ℝ) (E : BumpFrame w) (band : Annulus)
    (hDate : d ∈ Icc a.start a.stop) (hDates : bumpDates u d ⊆ Icc a.start a.stop)
    (hSize : 0 < E.n ∧ (E.n : ℝ) ≤ C*(N:ℝ)^(3/4:ℝ))
    (hLabels : ∀ j, E.frame.q j = dilate L (E.q K j) ∧ E.frame.p j = dilate L (E.p K j))
    (hDrive : ∀ t ∈ bumpDates u d, a.cut t = E.cut ∧
      a.axis t ∈ Submodule.span ℝ (range (E.q K) ∪ range (E.p K)) ∧
      a.axis t = synthesis (E.q K) (E.p K) (E.coefficients t) ∧
      linearCut E.frame (E.coefficients t) (C*a.P) E.cut (E.cut * a.generator t * E.cut))
    (hNumber : ∀ (n : Fin E.n → ℕ) v, E.cut (E.frame.V n v) =
      if (∑ j, (n j : ℝ)) ≤ C*a.P then E.frame.V n v else 0)
    (hGeometry : ∀ j,
      let G := P.D prediction.val
      tensorSite (E.tensor j) ⊆ Metric.ball (y d) (C/N) ∧
      frequencyTail ε (pairedCarriers (p d) (C*K/N)) (E.q K j) ∧
      frequencyTail ε (pairedCarriers (p d) (C*K/N)) (E.p K j) ∧
      angularTail H ε band (E.q K j) ∧ angularTail H ε band (E.p K j) ∧
      StationPlacement.fits G G.domain (Ioc 0 G.rim) (P.disks disk) (C*b/N) (bumpDates u d)
        (fun _ => tensorSite (E.tensor j))) :
    EndpointWindow P disk N C K ε a prediction y p u d E band := by
  refine ⟨hDate, hDates, hSize.1, hSize.2, hLabels, hDrive, ?_, hGeometry⟩
  simpa only [Nat.cast_sum] using hNumber

/-- The unchanged coefficient values are exactly the paired-flight law once
the original site and prediction are attached to the arm. -/
theorem literalGrazing_pairedFlight (S : History → Tangent) (T : PilotPlan w P N L C)
    (i : Fin 6) (r : ScalarModel.Stations.Record) {y p : ℝ → Space3} {u : ℝ → ℝ}
    {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (f : Amp)
    (hf : Amplitude f) (hNorm : normAmp f ≤ C)
    (hMatch : ∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t =
        coordinates ((E side).q (T.K i)) ((E side).p (T.K i))
          ((S [(P.z (T.predict i r).val,t)]).direct f)) :
    pairedFlight S T i r := by
  unfold pairedFlight
  rw [site]
  exact ⟨f, hf, hNorm, hMatch⟩

end Endpoints

section Transport

open Boson QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet DifferenceProof
open private endpointAxisPair_jet scaledLabelCore from QG.Scalar.Measurements.Survey.Apparatus.PilotPairedFrameJets
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

/-- The original single-history transport supplies the coefficient regularity
and norm bound before the arm has been inserted into a pilot plan. -/
theorem literalGrazing_transported_coefficients (F : EinsteinFlow c) (S : History → Tangent)
    (z : Label) (E : Bool → BumpFrame w) {K A T lo hi B Bvalue C : ℝ}
    (I : F.TangentInterval A (energyData c z) T) (hlo : -T ≤ lo) (hhi : hi ≤ T)
    (hB : 1 ≤ B) (hValue : 0 ≤ Bvalue)
    (bounded : ∀ t ∈ Icc lo hi, ∀ a, Amplitude a →
      normAmp ((S [(z,t)]).direct a) ≤ B * normAmp a)
    (matched : ∀ t ∈ Icc lo hi, ∀ v, AmpCore c v →
      (S [(z,t)]).direct (toAmp c v) =ᵐ[volume] toAmp c (F.tangent (energyData c z) v t))
    (strong : ∀ a, Amplitude a →
      ContinuousOn (fun t => ampLp ((S [(z,t)]).direct a)) (Icc lo hi))
    (values : ∀ side v, normAmp (synthesis ((E side).q K) ((E side).p K) v) ≤
      Bvalue * ‖grazingQuadratureVector v‖)
    {a : Amp} (ha : Amplitude a) (hNorm : normAmp a ≤ C) :
    ∀ side t, t ∈ Ioo lo hi →
      let U := fun s => coordinates ((E side).q K) ((E side).p K) ((S [(z,s)]).direct a)
      ContDiffAt ℝ 1 U t ∧ ‖grazingQuadratureVector (U t)‖ ≤ Bvalue * B * C := by
  let R (t : ℝ) := S [(z,t)]
  let U (side : Bool) (t : ℝ) := coordinates ((E side).q K) ((E side).p K) ((R t).direct a)
  have hAxis (side : Bool) (j : Fin (E side).n) (slot : Bool) :=
    endpointAxisPair_jet F z (E side) K I hlo hhi R hB bounded matched strong ha j slot
  have hC (side : Bool) : ContDiffOn ℝ 1 (U side) (Ioo lo hi) := by
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro slot
    cases slot
    · simpa [U, coordinates] using ((contDiffOn_const (c := (-2 : ℝ))).mul (hAxis side j true).1)
    · simpa [U, coordinates] using ((contDiffOn_const (c := (2 : ℝ))).mul (hAxis side j false).1)
  intro side t ht
  have hA := mapValid (R t).continuous.1 ha
  have hDirect := (bounded t (Ioo_subset_Icc_self ht) a ha).trans
    (mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hB))
  have hq (j : Fin (E side).n) : Amplitude ((E side).q K j) := by
    have h := scaledLabelCore (c := c) (Real.sqrt (c.hbar/K)) (((E side).tensor j,0),0)
    exact amplitude_congr h.2 h.1.2
  have hp (j : Fin (E side).n) : Amplitude ((E side).p K j) := by
    have h := scaledLabelCore (c := c) (Real.sqrt (c.hbar*K)) (0,(E side).tensor j,0)
    exact amplitude_congr h.2 h.1.2
  refine ⟨(hC side t ht).contDiffAt (isOpen_Ioo.mem_nhds ht), ?_⟩
  calc
    ‖grazingQuadratureVector (U side t)‖ ≤ Bvalue * normAmp ((R t).direct a) :=
      pilotCoordinates_norm_le_of_synthesis _ _ hq hp hValue (values side) hA
    _ ≤ Bvalue * (B * C) := mul_le_mul_of_nonneg_left hDirect hValue
    _ = _ := by ring

end Transport

end QG.Scalar.Laboratory.NativePilotAdmission
