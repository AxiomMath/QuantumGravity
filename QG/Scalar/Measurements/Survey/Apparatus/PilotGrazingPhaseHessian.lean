import QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.Prod

/-! The second parameter derivative of the actual ordered grazing phase. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Classical Topology

namespace QG.Scalar.Laboratory.PilotGrazingPhaseHessian

open ScalarModel ScalarModel.Null Canonical Canonical.Stations Canonical.StationSources
open ScalarModel.Stations (Record armPair)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}
  {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {S : History → Tangent}
  {T : PilotPlan w P N L C}

abbrev DatePair := ℝ × ℝ
abbrev PhaseDiff := Param →L[ℝ] ℝ
abbrev PhaseHessian := Param →L[ℝ] PhaseDiff

/-- The signed product in the exact phase sample without its skew kernel. -/
def orderedWeight (h : ℝ → ℝ) (p : DatePair) : ℝ :=
  if p.2 < p.1 then h p.1 * h p.2 else 0

private def pulseMajorant (h : ℝ → ℝ) (p : DatePair) : ℝ :=
  ‖h p.1‖ * ‖h p.2‖

private theorem norm_orderedWeight_le (h : ℝ → ℝ) (p : DatePair) :
    ‖orderedWeight h p‖ ≤ pulseMajorant h p := by
  unfold orderedWeight pulseMajorant
  split
  · exact le_of_eq (norm_mul _ _)
  · rw [norm_zero]
    positivity

private theorem installed_grazing_pair (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) :
    armPair u (date false) (date true) (T.arms i r).h := by
  have h := (T.limits.2.2 i r).2.2
  unfold Window at h
  rw [site] at h
  rcases h with ⟨_, _, _, _, _, _, _, _, hPair, _⟩
  exact hPair

/-- The weighted skew sees only the two original endpoint supports. -/
theorem grazing_powered_dates_of_weight (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) {times : DatePair}
    (h : orderedWeight (T.arms i r).h times ≠ 0) :
    times.2 < times.1 ∧ (∃ side, times.1 ∈ bumpDates u (date side)) ∧
      (∃ side, times.2 ∈ bumpDates u (date side)) := by
  obtain ⟨_, _, _, _, heq⟩ := installed_grazing_pair (T := T) i r site
  have hDates (t : ℝ) (ht : (T.arms i r).h t ≠ 0) : ∃ side, t ∈ bumpDates u (date side) := by
    by_contra hf
    push Not at hf
    have hz (side : Bool) : u (t - date side) = 0 :=
      image_eq_zero_of_notMem_tsupport (f := fun a => u (a - date side)) (hf side)
    apply ht
    rw [heq]
    change u (t - date false) - u (t - date true) = 0
    rw [hz false, hz true, sub_self]
  unfold orderedWeight at h
  split at h
  · exact ⟨‹times.2 < times.1›, hDates _ (left_ne_zero_of_mul h), hDates _ (right_ne_zero_of_mul h)⟩
  · exact (h rfl).elim

/-- The unit positive endpoint pulses give a uniform total variation of
at most two for the actual signed grazing pulse. -/
theorem grazing_pulse_mass (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) :
    Integrable (T.arms i r).h volume ∧ (∫ t, ‖(T.arms i r).h t‖) ≤ 2 := by
  let a := T.arms i r
  have hInt : Integrable a.h volume :=
    (a.valid.1 0).continuous.integrable_of_hasCompactSupport
      (isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) a.valid.2.1)
  obtain ⟨_, hu, hpos, hunit, heq⟩ := installed_grazing_pair (T := T) i r site
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩
  have huInt : Integrable u volume :=
    (hu 0).continuous.integrable_of_hasCompactSupport
      ((isCompact_closedBall 0 (C / N)).of_isClosed_subset (isClosed_tsupport _)
        (hs.trans Metric.ball_subset_closedBall))
  have hshift (d : ℝ) : Integrable (fun t => u (t - d)) volume ∧
      (∫ t, u (t - d)) = 1 := by
    exact ⟨huInt.comp_sub_right d, (integral_sub_right_eq_self u d).trans hunit⟩
  refine ⟨hInt, ?_⟩
  calc
    (∫ t, ‖a.h t‖) ≤ ∫ t, u (t - date false) + u (t - date true) := by
      apply integral_mono hInt.norm ((hshift _).1.add (hshift _).1)
      intro t
      rw [show a.h = _ from heq]
      simpa only [Pi.add_apply, Real.norm_of_nonneg (hpos _)] using
        norm_sub_le (u (t - date false)) (u (t - date true))
    _ = 2 := by rw [integral_add (hshift _).1 (hshift _).1, (hshift _).2, (hshift _).2]; norm_num

private theorem twice_under_integral
    {U : Set Param} (hU : IsOpen U) {β : Param} (hβ : β ∈ U)
    (f : Param → DatePair → ℝ) (df : Param → DatePair → PhaseDiff)
    (d2f : Param → DatePair → PhaseHessian)
    (bounds : Fin 3 → DatePair → ℝ)
    (intBound : ∀ j, Integrable (bounds j) volume)
    (meas : ∀ q ∈ U, AEStronglyMeasurable (f q) volume ∧
      AEStronglyMeasurable (df q) volume ∧ AEStronglyMeasurable (d2f q) volume)
    (bounded : ∀ p q, q ∈ U → ‖f q p‖ ≤ bounds 0 p ∧
      ‖df q p‖ ≤ bounds 1 p ∧ ‖d2f q p‖ ≤ bounds 2 p)
    (jets : ∀ p q, q ∈ U → HasFDerivAt (fun z => f z p) (df q p) q ∧
      HasFDerivAt (fun z => df z p) (d2f q p) q) :
    HasFDerivAt (fun z => ∫ p, f z p) (∫ p, df β p) β ∧
      HasFDerivAt (fderiv ℝ (fun z => ∫ p, f z p)) (∫ p, d2f β p) β := by
  have first (q : Param) (hq : q ∈ U) :
      HasFDerivAt (fun z => ∫ p, f z p) (∫ p, df q p) q := by
    have hNear : ∀ᶠ z in 𝓝 q, z ∈ U := hU.mem_nhds hq
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hq)
      (hNear.mono fun z hz => (meas z hz).1)
      ((intBound 0).mono' (meas q hq).1 (Eventually.of_forall fun p => (bounded p q hq).1))
      (meas q hq).2.1 (Eventually.of_forall fun p z hz => (bounded p z hz).2.1)
      (intBound 1) (Eventually.of_forall fun p z hz => (jets p z hz).1)
  have hNear : ∀ᶠ z in 𝓝 β, z ∈ U := hU.mem_nhds hβ
  have second : HasFDerivAt (fun z => ∫ p, df z p) (∫ p, d2f β p) β := by
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le (hU.mem_nhds hβ)
      (hNear.mono fun z hz => (meas z hz).2.1)
      ((intBound 1).mono' (meas β hβ).2.1 (Eventually.of_forall fun p => (bounded p β hβ).2.1))
      (meas β hβ).2.2 (Eventually.of_forall fun p z hz => (bounded p z hz).2.2)
      (intBound 2) (Eventually.of_forall fun p z hz => (jets p z hz).2)
  exact ⟨first β hβ, second.congr_of_eventuallyEq
    (hNear.mono fun q hq => (first q hq).fderiv)⟩

/-- The unweighted skew of the two actual returned commands. -/
def returnedSkew (S : History → Tangent) (P : Prior e χ b H) (a : Arm w L)
    (β : Param) (p : DatePair) : ℝ :=
  (pairAmp (returnedAxis S P a β p.1) (returnedAxis S P a β p.2)).im

/-- Move both returns forward from zero to the later date by symplectic
invariance. The earlier registered command then makes a single relative
flight, while the later registered command is a fixed test. -/
theorem returnedSkew_eq_relative_flight (a : Arm w L) (β : Param) (p : DatePair) :
    returnedSkew S P a β p = (pairAmp (a.axis p.1)
      ((S [(P.z β, p.1)]).direct ((S [(P.z β, p.2)]).inverse (a.axis p.2)))).im := by
  let R := S [(P.z β, p.1)]
  let g := returnedAxis S P a β
  have hvalid (t : ℝ) : Amplitude (g t) :=
    ((S [(P.z β, t)]).continuous.2.choose_spec _ (a.valid.2.2 t)).1
  change (pairAmp (g p.1) (g p.2)).im = (pairAmp (a.axis p.1) (R.direct (g p.2))).im
  rw [← R.symplectic _ _ (hvalid p.1) (hvalid p.2)]
  exact congrArg Complex.im
    (Boson.realFrame_pair_congr ((R.onto _ (a.valid.2.2 p.1)).1) EventuallyEq.rfl)

/-- Twice differentiate the original phase sample on an open neighborhood
of the point. The pulse is fixed and jets are only required when it powers
both ordered times. -/
theorem grazing_phase_hessian (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E)
    {U : Set Param} (hU : IsOpen U) {β : Param} (hβ : β ∈ U)
    (dQ : Param → DatePair → PhaseDiff) (d2Q : Param → DatePair → PhaseHessian)
    (M : Fin 3 → ℝ) (hM : ∀ j, 0 ≤ M j)
    (meas : let a := T.arms i r
      ∀ q ∈ U, AEStronglyMeasurable (fun p => orderedWeight a.h p • returnedSkew S P a q p) volume ∧
        AEStronglyMeasurable (fun p => orderedWeight a.h p • dQ q p) volume ∧
        AEStronglyMeasurable (fun p => orderedWeight a.h p • d2Q q p) volume)
    (bounds : let a := T.arms i r
      ∀ p q, q ∈ U → orderedWeight a.h p ≠ 0 →
        ‖returnedSkew S P a q p‖ ≤ M 0 ∧ ‖dQ q p‖ ≤ M 1 ∧ ‖d2Q q p‖ ≤ M 2 * (T.K i)^2)
    (jets : let a := T.arms i r
      ∀ p q, q ∈ U → orderedWeight a.h p ≠ 0 →
        HasFDerivAt (fun z => returnedSkew S P a z p) (dQ q p) q ∧
        HasFDerivAt (fun z => dQ z p) (d2Q q p) q) :
    let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M 2 * (T.K i)^2 := by
  let a := T.arms i r
  let W := orderedWeight a.h
  let B := pulseMajorant a.h
  let K := T.K i
  let B0 : Fin 3 → ℝ := ![M 0, M 1, M 2 * K^2]
  let F (q : Param) (p : DatePair) := W p • returnedSkew S P a q p
  let DF (q : Param) (p : DatePair) := W p • dQ q p
  let D2F (q : Param) (p : DatePair) := W p • d2Q q p
  obtain ⟨hInt, hMass⟩ := grazing_pulse_mass (T := T) i r site
  have hB : Integrable B volume := hInt.norm.mul_prod hInt.norm
  have hB0 : ∀ j, 0 ≤ B0 j := by
    intro j
    fin_cases j
    · exact hM 0
    · exact hM 1
    · exact mul_nonneg (hM 2) (sq_nonneg _)
  have hWeighted {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      {z : G} {p : DatePair} {m : ℝ} (hm : 0 ≤ m) (hz : W p ≠ 0 → ‖z‖ ≤ m) :
      ‖W p • z‖ ≤ m * B p := by
    by_cases h : W p = 0
    · rw [h, zero_smul, norm_zero]
      exact mul_nonneg hm (by dsimp only [B, pulseMajorant]; positivity)
    · rw [norm_smul, mul_comm m]
      exact mul_le_mul (norm_orderedWeight_le a.h p) (hz h) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hBounds (p : DatePair) (q : Param) (hq : q ∈ U) :
      ‖F q p‖ ≤ B0 0 * B p ∧ ‖DF q p‖ ≤ B0 1 * B p ∧ ‖D2F q p‖ ≤ B0 2 * B p :=
    ⟨hWeighted (G := ℝ) (z := returnedSkew S P a q p) (hB0 0) (fun hz => (bounds p q hq hz).1),
      hWeighted (G := PhaseDiff) (z := dQ q p) (hB0 1) (fun hz => (bounds p q hq hz).2.1),
      hWeighted (G := PhaseHessian) (z := d2Q q p) (hB0 2) (fun hz => (bounds p q hq hz).2.2)⟩
  have hJets (p : DatePair) (q : Param) (hq : q ∈ U) :
      HasFDerivAt (fun z => F z p) (DF q p) q ∧ HasFDerivAt (fun z => DF z p) (D2F q p) q := by
    by_cases h : W p = 0
    · constructor
      · change HasFDerivAt (fun z => W p • returnedSkew S P a z p) (W p • dQ q p) q
        rw [h, zero_smul ℝ]
        simpa using (hasFDerivAt_const (x := q) (c := (0 : ℝ)))
      · change HasFDerivAt (fun z => W p • dQ z p) (W p • d2Q q p) q
        have hzero (z : PhaseDiff) : (0 : ℝ) • z = 0 := zero_smul _ _
        have htwo (z : PhaseHessian) : (0 : ℝ) • z = 0 := by
          apply ContinuousLinearMap.ext
          intro v
          apply ContinuousLinearMap.ext
          intro w
          simp only [smul_apply, zero_apply, smul_eq_mul, zero_mul]
        simpa only [h, hzero, htwo] using (hasFDerivAt_const (x := q) (c := (0 : PhaseDiff)))
    · constructor
      · change HasFDerivAt (W p • fun z => returnedSkew S P a z p) (W p • dQ q p) q
        exact (jets p q hq h).1.const_smul (W p)
      · change HasFDerivAt (W p • fun z => dQ z p) (W p • d2Q q p) q
        exact (jets p q hq h).2.const_smul (W p)
  obtain ⟨hF, hD⟩ := twice_under_integral hU hβ F DF D2F (fun j p => B0 j * B p)
      (fun j => hB.const_mul (B0 j)) meas hBounds hJets
  have hPhase : (fun z => ∫ p, F z p) = fun z => Canonical.Stations.phase S P a z := by
    funext z
    unfold Canonical.Stations.phase ScalarModel.Stations.phaseSample
    congr 1
    funext p
    simp only [F, W, orderedWeight, returnedSkew]
    split <;> simp
  rw [hPhase] at hF hD
  refine ⟨hF.differentiableAt, hD.differentiableAt, ?_⟩
  rw [hD.fderiv]
  have hInt2 : Integrable (fun p => B0 2 * B p) volume := hB.const_mul _
  have hdom := integral_mono_of_nonneg (Eventually.of_forall fun p => norm_nonneg (D2F β p))
    hInt2 (Eventually.of_forall fun p => (hBounds p β hβ).2.2)
  have hmass0 : 0 ≤ ∫ t, ‖a.h t‖ := integral_nonneg fun _ => norm_nonneg _
  have hmass2 : (∫ p, B p) ≤ 4 := by
    rw [show (fun p => B p) = fun p : DatePair => ‖a.h p.1‖ * ‖a.h p.2‖ from rfl,
      Measure.volume_eq_prod, integral_prod_mul (fun t => ‖a.h t‖) (fun t => ‖a.h t‖)]
    nlinarith [mul_self_le_mul_self hmass0 hMass]
  calc
    ‖∫ p, D2F β p‖ ≤ ∫ p, ‖D2F β p‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, B0 2 * B p := hdom
    _ ≤ _ := by
      rw [integral_const_mul]
      exact (mul_le_mul_of_nonneg_left hmass2 (hB0 2)).trans_eq (by dsimp [B0, K]; ring)

open PilotChordInverse (leftArm rightArm domain phasePair divisor)

/-- Both original grazing rows use the same carrier scale, with the
canonical window comparison giving an explicit ratio. -/
theorem grazing_pair_carrier_le (r : Record) {l : Fin 3} (hl : 0 < l.val) (hC : 0 < C) :
    T.K (rightArm l) ≤ C^2 * T.K (leftArm l) := by
  have hi : ¬ (leftArm l).val < 2 := by change ¬ 2*l.val < 2; omega
  have hj : ¬ (rightArm l).val < 2 := by change ¬ 2*l.val+1 < 2; omega
  have hLower := ((T.limits.2.2 (leftArm l) r).2.2).2.1
  have hUpper := ((T.limits.2.2 (rightArm l) r).2.2).2.2.1
  simp only [ScalarModel.Stations.frequency, ite_eq_right hi, ite_eq_right hj] at hLower hUpper
  calc
    _ ≤ C * (N : ℝ) ^ (9/4 : ℝ) := hUpper
    _ ≤ C * (T.K (leftArm l) * C) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hC).mp hLower) hC.le
    _ = _ := by ring

/-- Transfer scalar second derivatives to the exact normalized phase pair
of the original chord consumer. The domain contains its whole reached
closed ball intersected with the original prior. -/
theorem grazing_phasePair_hessian (r : Record) {l : Fin 3} (hl : 0 < l.val)
    (hK : 0 ≤ T.K (leftArm l)) {R M : ℝ}
    (carrier : T.K (rightArm l) ≤ R * T.K (leftArm l)) (hM : 0 ≤ M)
    {U : Set Param} (hU : IsOpen U) (reached : domain T l r ⊆ U)
    (rows : ∀ i ∈ ({leftArm l, rightArm l} : Finset (Fin 6)),
      let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
      ∀ β ∈ U, DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
        ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M * (T.K i)^2)
    {β : Param} (hβ : β ∈ domain T l r) :
    let f := phasePair S T r (leftArm l) (rightArm l)
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M * max 1 (R^2) * (T.K (leftArm l))^2 := by
  let ψ := fun i z => Canonical.Stations.phase S P (T.arms i r) z
  let a := leftArm l
  let b := rightArm l
  let φ := phasePair S T r a b
  have ha : ¬ a.val < 2 := by change ¬ 2*l.val < 2; omega
  have hb : ¬ b.val < 2 := by change ¬ 2*l.val+1 < 2; omega
  have heq : φ = fun z => (ψ a z, ψ b z) := by
    funext z
    simp [φ, ψ, phasePair, divisor, ha, hb]
  have hrows₀ := rows a (by simp [a])
  have hrows₁ := rows b (by simp [b])
  have hβU := reached hβ
  have hφ : DifferentiableAt ℝ φ β := by
    rw [heq]
    exact (hrows₀ β hβU).1.prodMk (hrows₁ β hβU).1
  let E : PhaseDiff × PhaseDiff →L[ℝ] (Param →L[ℝ] Param) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  have hE (s t : PhaseDiff) : E (s,t) = s.prod t := rfl
  have hNear : ∀ᶠ z in 𝓝 β, z ∈ U := hU.mem_nhds hβU
  have hFirst : (fun z => E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z)) =ᶠ[𝓝 β] fderiv ℝ φ :=
    hNear.mono fun z hz => by
      change E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z) = fderiv ℝ φ z
      rw [heq, hE, (hrows₀ z hz).1.fderiv_prodMk (hrows₁ z hz).1]
  let D₀ := fderiv ℝ (fderiv ℝ (ψ a)) β
  let D₁ := fderiv ℝ (fderiv ℝ (ψ b)) β
  have hD : HasFDerivAt (fderiv ℝ φ) (E.comp (D₀.prod D₁)) β :=
    (E.hasFDerivAt.comp β (((hrows₀ β hβU).2.1.hasFDerivAt).prodMk
      ((hrows₁ β hβU).2.1.hasFDerivAt))).congr_of_eventuallyEq hFirst.symm
  have hK₁ : 0 ≤ T.K b := by
    have hsep : 2 * T.K a < T.K b := T.separated a b (by change 2*l.val < 2*l.val+1; omega)
    linarith
  have hRight : (T.K b)^2 ≤ R^2 * (T.K a)^2 := by
    calc
      _ ≤ (R * T.K a)^2 := by simpa only [pow_two] using mul_self_le_mul_self hK₁ carrier
      _ = _ := by ring
  refine ⟨hφ, hD.differentiableAt, ?_⟩
  change ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ _
  rw [hD.fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hE,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  apply max_le
  · apply (D₀.le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (hrows₀ β hβU).2.2.trans
    nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_left 1 (R^2)))]
  · apply (D₁.le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (hrows₁ β hβU).2.2.trans
    nlinarith [mul_le_mul_of_nonneg_left hRight hM,
      mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_right 1 (R^2)))]

end QG.Scalar.Laboratory.PilotGrazingPhaseHessian
