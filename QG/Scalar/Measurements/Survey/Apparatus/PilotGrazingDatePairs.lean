import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient

/-! Assemble the candidate derivatives of the original powered ordered date pairs. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ContDiff Interval InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingDatePairs

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow Canonical.Stations
  Canonical.StationSources QG.Scalar.Fields QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet PilotGrazingFlightInsertions PilotGrazingPhaseHessian
  PilotGrazingAmbient NativePilotAdmission
open ScalarModel.Stations (Record)
open PilotChordInverse (leftArm rightArm domain phasePair)
open QG.Scalar.Geometry.DifferenceProof
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private boundedReal_dist tangent_inverse_continuousOn from QG.Scalar.Geometry.Flow.StrongTransport
open private grazingAxisCore from QG.Scalar.Measurements.Survey.Apparatus.PilotPairedFrameJets
open private tangent_inverse_agrees from QG.Scalar.Fields.Peierls.WaitMarkedTangent
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C} {S : History → Tangent}

private theorem candidateLine_hasDerivAt (β a : Param) :
    HasDerivAt (fun h : ℝ => β + h • a) a 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const a).const_add β

/-- Measurability of the dated observations passes to the actual ambient
candidate derivative on an open neighborhood. Only the two coordinate
directions of the canonical real parameter are needed. -/
theorem measurable_candidate_fderiv
    {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {f : Param → DatePair → G} (meas : ∀ y ∈ O, Measurable (f y))
    (diff : ∀ p, DifferentiableAt ℝ (fun y => f y p) β) :
    Measurable (fun p => fderiv ℝ (fun y => f y p) β) := by
  let δ (n : ℕ) : ℝ := 1 / (↑n + 1)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hδ' : Tendsto δ atTop (𝓝[≠] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hδ, .of_forall fun n => (show 0 < δ n by dsimp [δ]; positivity).ne'⟩
  have hDir (a : Param) : Measurable (fun p => fderiv ℝ (fun y => f y p) β a) := by
    let y (n : ℕ) := β + δ n • a
    have ht : Tendsto y atTop (𝓝 β) := by
      change Tendsto ((fun h : ℝ => β + h • a) ∘ δ) atTop (𝓝 β)
      simpa only [zero_smul, add_zero] using ((candidateLine_hasDerivAt β a).continuousAt.tendsto.comp hδ)
    have hNear : ∀ᶠ n in atTop, y n ∈ O := ht.eventually (hO.mem_nhds hβ)
    let Q (n : ℕ) (p : DatePair) := (δ n)⁻¹ •
      (f (if y n ∈ O then y n else β) p - f β p)
    have hQ (n : ℕ) : Measurable (Q n) :=
      measurable_const.smul ((meas _ (by split <;> assumption)).sub (meas β hβ))
    apply measurable_of_tendsto_metrizable hQ
    apply tendsto_pi_nhds.mpr
    intro p
    have hd := (diff p).hasFDerivAt.comp_hasDerivAt_of_eq 0
      (candidateLine_hasDerivAt β a) (by simp)
    have h := hd.tendsto_slope_zero.comp hδ'
    apply h.congr'
    filter_upwards [hNear] with n hn
    simp [Q, y, hn]
  let E₀ : G →L[ℝ] Param →L[ℝ] G :=
    (ContinuousLinearMap.smulRightL ℝ Param G) (ContinuousLinearMap.fst ℝ ℝ ℝ)
  let E₁ : G →L[ℝ] Param →L[ℝ] G :=
    (ContinuousLinearMap.smulRightL ℝ Param G) (ContinuousLinearMap.snd ℝ ℝ ℝ)
  have heq (p : DatePair) :
      E₀ (fderiv ℝ (fun y => f y p) β (1, 0)) +
      E₁ (fderiv ℝ (fun y => f y p) β (0, 1)) = fderiv ℝ (fun y => f y p) β := by
    apply ContinuousLinearMap.ext
    intro a
    change a.1 • (fderiv ℝ (fun y => f y p) β (1, 0)) +
      a.2 • (fderiv ℝ (fun y => f y p) β (0, 1)) = fderiv ℝ (fun y => f y p) β a
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    ext <;> simp
  have hc : Continuous (fun z : G × G => E₀ z.1 + E₁ z.2) := by fun_prop
  convert hc.measurable.comp ((hDir (1, 0)).prodMk (hDir (0, 1))) using 1
  exact funext fun p => (heq p).symm

/-- The weighted value is the only date measurability hypothesis needed
by the canonical phase Hessian. The two weighted jet maps are actual
ambient Fréchet derivatives, including on zero-weight date pairs. -/
theorem grazing_phase_hessian_of_weighted_value
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {B₀ B₁ B₂ : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hB₂ : 0 ≤ B₂)
    (meas : let a := T.arms i r
      ∀ z ∈ O, Measurable (fun q => orderedWeight a.h q • returnedSkew S P a z q))
    (smooth : let a := T.arms i r
      ∀ q, orderedWeight a.h q ≠ 0 →
        ContDiffOn ℝ 2 (fun z => returnedSkew S P a z q) O)
    (bounds : let a := T.arms i r
      ∀ q z, z ∈ O → orderedWeight a.h q ≠ 0 →
        ‖returnedSkew S P a z q‖ ≤ B₀ ∧
        ‖fderiv ℝ (fun p => returnedSkew S P a p q) z‖ ≤ B₁ ∧
        ‖fderiv ℝ (fderiv ℝ (fun p => returnedSkew S P a p q)) z‖ ≤ B₂ * (T.K i)^2) :
    let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * B₂ * (T.K i)^2 := by
  let a := T.arms i r
  let W := orderedWeight a.h
  let skew (q : DatePair) (z : Param) := returnedSkew S P a z q
  let weighted (z : Param) (q : DatePair) := W q • skew q z
  let dQ (z : Param) (q : DatePair) := fderiv ℝ (skew q) z
  let d2Q (z : Param) (q : DatePair) := fderiv ℝ (fderiv ℝ (skew q)) z
  have hd (q : DatePair) (z : Param) (hz : z ∈ O) (hq : W q ≠ 0) :=
    ((smooth q hq).differentiableOn (by decide) z hz).differentiableAt (hO.mem_nhds hz)
  have hd₂ (q : DatePair) (z : Param) (hz : z ∈ O) (hq : W q ≠ 0) := by
    exact (((smooth q hq).fderiv_of_isOpen (m := 1) hO (by decide)).differentiableOn one_ne_zero z hz).differentiableAt
      (hO.mem_nhds hz)
  have h₁ (q : DatePair) (z : Param) (hz : z ∈ O) :
      HasFDerivAt (fun p => weighted p q) (W q • dQ z q) z := by
    by_cases hq : W q = 0
    · simpa only [weighted, hq, zero_smul] using (hasFDerivAt_const (x := z) (c := (0 : ℝ)))
    · change HasFDerivAt (W q • skew q) (W q • dQ z q) z
      exact (hd q z hz hq).hasFDerivAt.const_smul (W q)
  have h₂ (q : DatePair) (z : Param) (hz : z ∈ O) :
      HasFDerivAt (fun p => W q • dQ p q) (W q • d2Q z q) z := by
    by_cases hq : W q = 0
    · have hzero (v : PhaseHessian) : (0 : ℝ) • v = 0 := by
        apply ContinuousLinearMap.ext
        intro a
        apply ContinuousLinearMap.ext
        intro b
        simp only [smul_apply, zero_apply, smul_eq_mul, zero_mul]
      have hzero₁ (v : PhaseDiff) : (0 : ℝ) • v = 0 := zero_smul _ _
      simpa only [hq, hzero₁, hzero] using (hasFDerivAt_const (x := z) (c := (0 : PhaseDiff)))
    · change HasFDerivAt (W q • fderiv ℝ (skew q)) (W q • d2Q z q) z
      exact (hd₂ q z hz hq).hasFDerivAt.const_smul (W q)
  have hm₁ (z : Param) (hz : z ∈ O) : Measurable (fun q => W q • dQ z q) := by
    have hm := measurable_candidate_fderiv hO hz meas (fun q => (h₁ q z hz).differentiableAt)
    convert hm using 1
    exact funext fun q => (h₁ q z hz).fderiv.symm
  have hm₂ (z : Param) (hz : z ∈ O) : Measurable (fun q => W q • d2Q z q) := by
    have hm := measurable_candidate_fderiv hO hz hm₁ (fun q => (h₂ q z hz).differentiableAt)
    convert hm using 1
    exact funext fun q => (h₂ q z hz).fderiv.symm
  apply grazing_phase_hessian i r site hO hβ dQ d2Q ![B₀, B₁, B₂]
  · intro j
    fin_cases j
    · exact hB₀
    · exact hB₁
    · exact hB₂
  · exact fun z hz => ⟨(meas z hz).aestronglyMeasurable, (hm₁ z hz).aestronglyMeasurable,
      (hm₂ z hz).aestronglyMeasurable⟩
  · exact bounds
  · exact fun q z hz hq => ⟨(hd q z hz hq).hasFDerivAt, (hd₂ q z hz hq).hasFDerivAt⟩

private theorem ampLp_finset {I : Type*} (s : Finset I) {v : I → Amp}
    (hv : ∀ i, Amplitude (v i)) :
    Amplitude (∑ i ∈ s, v i) ∧ ampLp (∑ i ∈ s, v i) = ∑ i ∈ s, ampLp (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact ⟨amplitude_add (hv i) ih.1, (ampLp_add (hv i) ih.1).trans (congrArg (_ + ·) ih.2)⟩

private theorem bounded_inverse_continuousOn {K : ℝ} {J : Set ℝ}
    {R : ℝ → Tangent} (hK : 1 ≤ K) (bounds : ∀ t ∈ J, TangentBound K (R t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) J)
    {v : ℝ → Amp} (hv : ∀ t, Amplitude (v t))
    (cv : ContinuousOn (fun t => ampLp (v t)) J) :
    ContinuousOn (fun t => ampLp ((R t).inverse (v t))) J := by
  intro s hs
  have hK₀ : 0 < K := zero_lt_one.trans_le hK
  have hinv := tangent_inverse_continuousOn hK bounds strong (hv s) s hs
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hnear := Metric.tendsto_nhds.mp (cv s hs) (ε / (2 * K)) (by positivity)
  have hnear' := Metric.tendsto_nhds.mp hinv (ε / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hnear, hnear'] with t ht hv' hi'
  have hdist := boundedReal_dist (R t).continuous.2
    (fun f hf => ((bounds t ht).2 f hf).2) (hv t) (hv s)
  calc
    _ ≤ dist (ampLp ((R t).inverse (v t))) (ampLp ((R t).inverse (v s))) +
        dist (ampLp ((R t).inverse (v s))) (ampLp ((R s).inverse (v s))) := dist_triangle _ _ _
    _ ≤ K * dist (ampLp (v t)) (ampLp (v s)) +
        dist (ampLp ((R t).inverse (v s))) (ampLp ((R s).inverse (v s))) :=
      add_le_add_left hdist _
    _ < K * (ε / (2 * K)) + ε / 2 := add_lt_add (mul_lt_mul_of_pos_left hv' hK₀) hi'
    _ = ε := by field_simp [hK₀.ne']; ring

/-- The actual bank coefficients are continuous on each powered support
from the paired-flight law at the fixed prediction and strong transport. -/
theorem grazing_powered_coefficients_continuous
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (flight : pairedFlight S T i r)
    (strong : ∀ a, Amplitude a → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct a)) (Icc 0 P.time)) :
    ∀ side, ContinuousOn (E side).coefficients (bumpDates u (date side)) := by
  unfold pairedFlight at flight
  rw [site] at flight
  obtain ⟨f, hf, _, hcoef⟩ := flight
  let R (t : ℝ) := S [(P.z (T.predict i r).val, t)]
  have hdate := (pilotGrazing_poweredDates site).2
  intro j
  apply continuousOn_pi.mpr
  intro k
  apply continuousOn_pi.mpr
  intro slot
  let test := if slot then (E j).q (T.K i) k else (E j).p (T.K i) k
  have htest : Amplitude test := by
    have h := grazingAxisCore (E j) (T.K i) k (!slot)
    have h' := amplitude_congr h.2 h.1.2
    cases slot <;> simpa [test] using h'
  have hpair : ContinuousOn (fun t => (pairAmp test ((R t).direct f)).im) (Icc 0 P.time) := by
    have h := (continuousOn_const (c := ampLp test)).inner (𝕜 := ℂ) (strong f hf)
    apply (Complex.continuous_im.continuousOn.comp h (mapsTo_univ _ _)).congr
    intro t _
    rw [Function.comp_apply, ampLp_inner htest (mapValid (R t).continuous.1 hf)]
  let scale : ℝ := if slot then 2 else -2
  apply (continuousOn_const (c := scale) |>.mul (hpair.mono (fun _ ht => Ioo_subset_Icc_self (hdate j ht)))).congr
  intro t ht
  have h := congrFun (congrFun (hcoef j t ht) k) slot
  cases slot <;> simpa [Canonical.PilotSettings.coordinates, scale, test, R] using h

private theorem grazing_axis_ampLp_continuousOn
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E) (side : Bool)
    (hc : ContinuousOn (E side).coefficients (bumpDates u (date side))) :
    ContinuousOn (fun t => ampLp ((T.arms i r).axis t)) (bumpDates u (date side)) := by
  let E' := E side
  let q := E'.q (T.K i)
  let p := E'.p (T.K i)
  have hq (j : Fin E'.n) : Amplitude (q j) := by
    have h := grazingAxisCore E' (T.K i) j false
    exact amplitude_congr h.2 h.1.2
  have hp (j : Fin E'.n) : Amplitude (p j) := by
    have h := grazingAxisCore E' (T.K i) j true
    exact amplitude_congr h.2 h.1.2
  have hc' (j : Fin E'.n) (b : Bool) : ContinuousOn (fun t => (E'.coefficients t) j b)
      (bumpDates u (date side)) := continuousOn_pi.mp (continuousOn_pi.mp hc j) b
  have hcomplex (j : Fin E'.n) (b : Bool) : ContinuousOn
      (fun t => (E'.coefficients t j b : ℂ)) (bumpDates u (date side)) :=
    Complex.continuous_ofReal.continuousOn.comp (hc' j b) (mapsTo_univ _ _)
  have hsum : ContinuousOn (fun t => ∑ j : Fin E'.n,
      ((E'.coefficients t j false : ℂ) • ampLp (q j) + (E'.coefficients t j true : ℂ) • ampLp (p j)))
      (bumpDates u (date side)) :=
    continuousOn_finsetSum _ fun j _ =>
      ((hcomplex j false).smul continuousOn_const).add ((hcomplex j true).smul continuousOn_const)
  apply hsum.congr
  intro t ht
  have hAxis := ((grazingWindow_data T i r site).1 side).2.2.2.2.2.1 t ht
  simp only at *
  rw [hAxis.2.2.1]
  unfold Canonical.PilotSettings.synthesis
  have h := (ampLp_finset Finset.univ (fun j =>
    amplitude_add (amplitude_smul (E'.coefficients t j false) (hq j))
      (amplitude_smul (E'.coefficients t j true) (hp j)))).2
  have heq : ampLp (∑ j : Fin E'.n,
      (E'.coefficients t j false • q j + E'.coefficients t j true • p j)) =
      ∑ j : Fin E'.n, ampLp ((E'.coefficients t j false : ℂ) • q j + (E'.coefficients t j true : ℂ) • p j) := by
    simpa only [Complex.coe_smul] using h
  rw [heq]
  apply Finset.sum_congr rfl
  intro j _
  exact (ampLp_add (amplitude_smul (E'.coefficients t j false) (hq j))
      (amplitude_smul (E'.coefficients t j true) (hp j))).trans
      (congrArg₂ (· + ·) (ampLp_smul (E'.coefficients t j false) (hq j))
        (ampLp_smul (E'.coefficients t j true) (hp j)))

/-- At a matched regular candidate, time continuity of the inverse
singleton acting on the actual two banks gives the weighted date-pair
measurability required by the ordered phase. -/
theorem grazing_weighted_value_measurable
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (flight : pairedFlight S T i r)
    (predicted : ∀ a, Amplitude a → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct a)) (Icc 0 P.time))
    {β : Param} {K : ℝ} (hK : 1 ≤ K)
    (bounds : ∀ t ∈ Icc 0 P.time, TangentBound K (S [(P.z β, t)]))
    (strong : ∀ a, Amplitude a → ContinuousOn
      (fun t => ampLp ((S [(P.z β, t)]).direct a)) (Icc 0 P.time)) :
    Measurable (fun q => orderedWeight (T.arms i r).h q • returnedSkew S P (T.arms i r) β q) := by
  let a := T.arms i r
  let D (side : Bool) := bumpDates u (date side)
  let R (t : ℝ) := S [(P.z β, t)]
  let W := orderedWeight a.h
  let skew (q : DatePair) := returnedSkew S P a β q
  have hdate (b : Bool) : D b ⊆ Icc 0 P.time :=
    fun _ ht => Ioo_subset_Icc_self ((pilotGrazing_poweredDates site).2 b ht)
  have hvalid (t : ℝ) : Amplitude (returnedAxis S P a β t) :=
    mapValid (R t).continuous.2 (a.valid.2.2 t)
  have hC (b : Bool) : ContinuousOn (fun t => ampLp (returnedAxis S P a β t)) (D b) :=
    bounded_inverse_continuousOn hK (fun t ht => bounds t (hdate b ht))
      (fun f hf => (strong f hf).mono (hdate b)) a.valid.2.2
      (grazing_axis_ampLp_continuousOn i r site b
        (grazing_powered_coefficients_continuous i r site flight predicted b))
  have hPair (j : Bool × Bool) : ContinuousOn skew (D j.1 ×ˢ D j.2) := by
    have h₁ : MapsTo Prod.fst (D j.1 ×ˢ D j.2) (D j.1) := fun _ h => h.1
    have h₂ : MapsTo Prod.snd (D j.1 ×ˢ D j.2) (D j.2) := fun _ h => h.2
    have h := ((hC j.1).comp continuousOn_fst h₁).inner (𝕜 := ℂ)
      ((hC j.2).comp continuousOn_snd h₂)
    apply (Complex.continuous_im.continuousOn.comp h (mapsTo_univ _ _)).congr
    intro z _
    exact congrArg Complex.im (ampLp_inner (hvalid z.1) (hvalid z.2)).symm
  have hClosed (j : Bool) : IsClosed (D j) := isClosed_tsupport _
  have hm (j : Bool × Bool) : Measurable ((D j.1 ×ˢ D j.2).indicator skew) := by
    convert (hPair j).measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      ((hClosed j.1).prod (hClosed j.2)).measurableSet using 1
    funext z
    by_cases h : z ∈ D j.1 ×ˢ D j.2 <;> simp [Set.indicator, Set.piecewise, h]
  have hW : Measurable W :=
    (((a.valid.1 0).continuous.measurable.comp measurable_fst).mul
      ((a.valid.1 0).continuous.measurable.comp measurable_snd)).piecewise
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hDisj := (grazingWindow_data T i r site).2.2.1
  have hside (z : ℝ) (j k : Bool) (hj : z ∈ D j) (hk : z ∈ D k) : j = k := by
    cases j <;> cases k
    · rfl
    · exact (Set.disjoint_left.mp hDisj hj hk).elim
    · exact (Set.disjoint_left.mp hDisj hk hj).elim
    · rfl
  have heq (z : DatePair) :
      W z * (∑ j : Bool × Bool, ((D j.1 ×ˢ D j.2).indicator skew) z) = W z • skew z := by
    by_cases hz : W z = 0
    · simp only [hz, zero_mul, zero_smul]
    obtain ⟨_, ⟨j, hj⟩, ⟨k, hk⟩⟩ := grazing_powered_dates_of_weight i r site hz
    rw [Finset.sum_eq_single (j,k)]
    · rw [indicator_of_mem (show z ∈ D j ×ˢ D k from ⟨hj, hk⟩)]
      rfl
    · intro l _ hl
      apply indicator_of_notMem
      intro he
      apply hl
      exact Prod.ext (hside _ _ _ he.1 hj) (hside _ _ _ he.2 hk)
    · simp
  have hmSum := Finset.measurable_sum (Finset.univ : Finset (Bool × Bool)) fun j _ => hm j
  convert hW.mul hmSum using 1
  exact funext fun z => (heq z).symm

private theorem candidateLine_local {O : Set Param} (hO : IsOpen O) {β : Param}
    (hβ : β ∈ O) (a : Param) :
    ∃ ρ > 0, MapsTo (fun h : ℝ => β + h • a) (Ioo (-ρ) ρ) O := by
  have hc : Continuous (fun h : ℝ => β + h • a) := by fun_prop
  have hmem : (fun h : ℝ => β + h • a) ⁻¹' O ∈ 𝓝 (0 : ℝ) :=
    (hO.preimage hc).mem_nhds (by simpa using hβ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  refine ⟨ρ, hρ, fun h hh => hball ?_⟩
  simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using abs_lt.mpr hh

/-- At every point of the registered chart, the exact derivative along a
candidate direction is the signed fixed-bank first insertion. -/
theorem registered_first_tested (F : EinsteinFlow c) {d A δ D s t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hs : |s| < D) (ht : |t| < D)
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O) (a : Param)
    {z : Param → Amp} {v : Amp} {Yₐ : ℝ → Amp} (test : Label) {skew : Param → ℝ}
    (hx : F.KernelDomain z O δ D) (hv : SmoothEnergy v)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2))
      (O ×ˢ Ioo (-D) D))
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (Yₐ q) ∧ ∀ m, HasDerivAt
      (fun h : ℝ => coordinates m (F.flow (z (β + h • a)) q)) (coordinates m (Yₐ q)) 0)
    (ca : ∀ m, ContinuousOn (coordinates m ∘ Yₐ) (Ioo (-D) D))
    (readout : EqOn skew (fun p =>
      endpointRead c test (coordinates 0 (energyFlight F (z p) s t v))) O) :
    HasDerivAt (fun h : ℝ => skew (β + h • a))
      (∫ q in s..t, -(c.hbar⁻¹ * (pairAmp
        (gradientRate F (F.flow (z β) q) (Yₐ q) (energyFlight F (z β) s q v))
        (energyFlight F (z β) t q (energyData c test))).re)) 0 := by
  obtain ⟨ρ, hρ, hline⟩ := candidateLine_local hO hβ a
  let z' (h : ℝ) := z (β + h • a)
  have hX : F.KernelDomain z' (Ioo (-ρ) ρ) δ D := fun h hh => hx _ (hline hh)
  have cX (m : ℕ) : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z' p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D) :=
    (cx m).comp (f := fun p : ℝ × ℝ => (β + p.1 • a, p.2)) (by fun_prop)
      (fun _ hq => ⟨hline hq.1, hq.2⟩)
  have hmatch : (fun h : ℝ => skew (β + h • a)) =ᶠ[𝓝 0] fun h =>
      endpointRead c test (coordinates 0 (energyFlight F (z' h) s t v)) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with h hh
    exact readout (hline hh)
  have hZ := hx β hβ
  have hint := first_insertion_intervalIntegrable F W hδ hD hs ht hZ.1 hZ.2.1 hv hZ.2.2
    (fun q hq => (ha q hq).1) ca
  have hzero : z' 0 = z β := by simp [z']
  have hInt : IntervalIntegrable (fun q => coordinates 0 (energyFlight F (z' 0) q t
      (vectorField (gradientRate F (F.flow (z' 0) q) (Yₐ q) (energyFlight F (z' 0) s q v)))))
      volume s t := by simpa only [hzero] using hint
  simpa only [hzero] using literal_skew_first_tested F W hδ hD hρ hs ht test hX hv cX ha hmatch hInt

/-- The closed time window of a registered candidate supplies the same
physical direct and inverse transport and its strong time continuity. -/
theorem registered_singleton_date_transport (F : EinsteinFlow c) :
    ∃ d > 0, ∃ τ > 0, ∃ K ≥ 1,
      e.flow = F.flow → e.small ≤ d → e.time ≤ τ → Canonical.Linearizes e S →
      ∀ {z : Label}, Canonical.Regular e [(z, P.time)] →
      (∀ t ∈ Icc 0 P.time, TangentBound K (S [(z, t)])) ∧
      ∀ f, Amplitude f → ContinuousOn (fun t => ampLp ((S [(z, t)]).direct f)) (Icc 0 P.time) := by
  obtain ⟨d, hd, _, τ, hτ, _, K, hK, h⟩ := matchedEinstein_singleton_direct F
  refine ⟨d, hd, τ, hτ, K, hK, ?_⟩
  intro hF hSmall hTime hS z hReg
  obtain ⟨R, hR, hStrong⟩ := h e hF hSmall hTime S hS hReg
  rw [uIcc_of_le P.future.1.le] at hR hStrong
  refine ⟨fun t ht => ⟨hK, fun f hf => ?_⟩, hStrong⟩
  have hd := (hR t ht).2.1 f hf
  have hi := tangent_inverse_agrees
    (fun z' => (hR t ht).2.1 _ (amplitude_valid c.quantum z')) hf
  exact ⟨(normCongr hd).le.trans (((hR t ht).1.2 f hf).1),
    (normCongr hi).le.trans (((hR t ht).1.2 f hf).2)⟩

/-- The actual solved-family derivative in one constant candidate
direction, with its jointly continuously differentiable coordinates. -/
structure SolvedDirection (F : EinsteinFlow c) (z : Param → Amp) (O : Set Param)
    (D : ℝ) (a : Param) where
  value : Param × ℝ → Amp
  smooth : ∀ p ∈ O ×ˢ Ioo (-D) D, SmoothEnergy (value p)
  joint : ∀ m, ContDiffOn ℝ 1 (coordinates m ∘ value) (O ×ˢ Ioo (-D) D)
  derivative : ∀ β ∈ O, ∀ q ∈ Ioo (-D) D, ∀ m,
    HasDerivAt (fun h : ℝ => coordinates m (F.flow (z (β + h • a)) q))
      (coordinates m (value (β, q))) 0

/-- On the registered signed slab, the actual first tested derivative
differentiates again with the uniform two-bank bound. -/
theorem registered_mixed_tested (F : EinsteinFlow c)
    {d A δ D s t J A₁ B V K E₀ E₁ L₀ L₁ : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hs : |s| < D) (ht : |t| < D) (hst : s ≤ t) (hJ : t - s ≤ J)
    (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {a b : Param} {z : Param → Amp} {early : Amp} (test : Label) {skew : Param → ℝ}
    (hx : F.KernelDomain z O δ D) (he : SmoothEnergy early)
    (he₀ : normAmp early ≤ E₀ * Real.sqrt K) (he₁ : xNorm 1 early ≤ E₁ * (K * Real.sqrt K))
    (hl₀ : normAmp (energyData c test) ≤ L₀ * Real.sqrt K)
    (hl₁ : xNorm 1 (energyData c test) ≤ L₁ * (K * Real.sqrt K))
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2))
      (O ×ˢ Ioo (-D) D))
    (Yₐ : SolvedDirection F z O D a) (Yᵦ : SolvedDirection F z O D b)
    (Yₐᵦ : Param × ℝ → Amp)
    (mixed : ∀ p ∈ O, ∀ q ∈ Ioo (-D) D, HasDerivAt
      (fun h : ℝ => coordinates 2 (Yₐ.value (p + h • b, q))) (coordinates 2 (Yₐᵦ (p, q))) 0)
    (readout : EqOn skew (fun p =>
      endpointRead c test (coordinates 0 (energyFlight F (z p) s t early))) O)
    (smooth : ContDiffOn ℝ 2 skew O)
    (flight : ∀ p ∈ O, ∀ i ∈ Icc s t, ∀ j ∈ Icc s t, ∀ w, SmoothEnergy w →
      SmoothEnergy (energyFlight F (z p) i j w) ∧
      normAmp (energyFlight F (z p) i j w) ≤ A * normAmp w ∧
      xNorm 1 (energyFlight F (z p) i j w) ≤ A₁ * xNorm 1 w)
    (rates : ∀ p ∈ O, ∀ q ∈ Icc s t, ∀ w, SmoothEnergy w →
      let Y := F.flow (z p) q
      let g := gradientRate F Y (Yₐ.value (p, q)) w
      let g₂ := gradientSecondRate F Y (Yᵦ.value (p, q)) (Yₐ.value (p, q)) (Yₐᵦ (p, q)) w
      let vel := vectorField (gradientRate F Y (Yᵦ.value (p, q)) w)
      SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp w ∧
      normAmp g₂ ≤ 2 * B * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w) :
    let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
    ∃ value, HasDerivAt (fun h : ℝ => fderiv ℝ skew (β + h • b) a) value 0 ∧
      ‖value‖ ≤ c.hbar⁻¹ * ((2 * B * A * E₀) * (A * L₀) * K +
        ((B * A * E₀) * (C * L₁) + (B * C * E₁) * (A * L₀)) * K^2) * (t - s) := by
  let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
  let κ := c.hbar⁻¹ * ((2 * B * A * E₀) * (A * L₀) * K +
        ((B * A * E₀) * (C * L₁) + (B * C * E₁) * (A * L₀)) * K^2)
  let I := Ioo (-D) D
  let late := energyData c test
  let p (h : ℝ) := β + h • b
  let Y (h q : ℝ) := F.flow (z (p h)) q
  let f (h q : ℝ) := -(c.hbar⁻¹ * (pairAmp
    (gradientRate F (Y h q) (Yₐ.value (p h,q)) (energyFlight F (z (p h)) s q early))
    (energyFlight F (z (p h)) t q late)).re)
  let g (h : ℝ) := fderiv ℝ skew (p h) a
  have hLate : SmoothEnergy late := CarrierLabels.smoothLabels c test
  have hDates : Icc s t ⊆ I := by
    rw [← uIcc_of_le hst]
    exact ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht)
  obtain ⟨σ, hσ, hstrip⟩ := candidateLine_local hO hβ b
  have hfirst : g =ᶠ[𝓝 0] fun h => ∫ q in s..t, f h q := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hσ) hσ] with h hh
    have hp : p h ∈ O := hstrip hh
    have hdir := registered_first_tested F W hδ hD hs ht hO hp a test hx he cx
      (Yₐ := fun q => Yₐ.value (p h, q))
      (fun q hq => ⟨Yₐ.smooth _ ⟨hp, hq⟩, Yₐ.derivative _ hp q hq⟩)
      (fun m => (Yₐ.joint m).continuousOn.comp (f := fun q => (p h,q))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp, hq⟩)) readout
    have hd := (smooth.differentiableOn (by decide) _ hp).differentiableAt (hO.mem_nhds hp)
    exact (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (candidateLine_hasDerivAt (p h) a) (by simp)).unique hdir
  have hC (r : ℝ) (hr : |r| < D) (v : Amp) (hv : SmoothEnergy v) (m : ℕ) :
      ContDiffOn ℝ 1 (fun q : Param × ℝ => coordinates m (energyFlight F (z q.1) r q.2 v))
        (O ×ˢ I) := by
    have hx' : F.KernelDomain (fun q : Param × ℝ => z q.1) (O ×ˢ I) δ D :=
      fun q hq => hx q.1 hq.1
    have cx' (j : ℕ) : ContDiffOn ℝ 1
        (fun q : (Param × ℝ) × ℝ => coordinates j (F.flow (z q.1.1) q.2))
        ((O ×ˢ I) ×ˢ I) :=
      (cx j).comp (f := fun q : (Param × ℝ) × ℝ => (q.1.1,q.2)) (by fun_prop)
        (fun _ hq => ⟨hq.1.1,hq.2⟩)
    exact EinsteinFlow.KernelRegular.moving (W.kernel_regular hδ hD 1) (hO.prod isOpen_Ioo)
      hx' (v := fun _ => v) (fun _ _ => hv) cx' (fun _ => contDiffOn_const)
      (s := fun _ => r) (t := Prod.snd) contDiffOn_const contDiffOn_snd
      (fun _ _ => abs_lt.mp hr) (fun _ hq => hq.2) m
  have hTested : ContDiffOn ℝ 1 (fun q : Param × ℝ => -(c.hbar⁻¹ * (pairAmp
      (gradientRate F (F.flow (z q.1) q.2) (Yₐ.value q) (energyFlight F (z q.1) s q.2 early))
      (energyFlight F (z q.1) t q.2 late)).re)) (O ×ˢ I) := by
    apply tested_first_integrand_contDiffOn F _ _ (cx 2) (Yₐ.joint 2)
      (hC s hs early he 2) (hC t ht late hLate 0)
    · intro q hq
      have hh : |q.2| ≤ F.time / δ := by linarith [abs_lt.mpr hq.2, abs_nonneg q.2]
      have h := (W.interval hδ (hx _ hq.1).1 (hx _ hq.1).2.1).solved.2 q.2 (abs_le.mp hh)
      exact ⟨h.1.1, h.1.2.trans_le F.subset⟩
    · intro q hq
      have h := hx q.1 hq.1
      exact W.kernel_smooth hδ h.1 h.2.1 hD h.2.2 ht.le (abs_lt.mpr hq.2).le hLate 0
  have cs : ContDiffOn ℝ 1 (fun q : ℝ × ℝ => f q.1 q.2) (Ioo (-σ) σ ×ˢ I) :=
    hTested.comp (f := fun q : ℝ × ℝ => (p q.1, q.2)) (by dsimp [p]; fun_prop)
      (fun _ hq => ⟨hstrip hq.1, hq.2⟩)
  have hbnd (q : ℝ) (hq : q ∈ Ioc s t) (h : ℝ) (hh : h ∈ Ioo (-σ) σ) :
      ∃ v, HasDerivAt (fun u => f u q) v h ∧ ‖v‖ ≤ κ := by
    have hp : p h ∈ O := hstrip hh
    have hq' := Ioc_subset_Icc_self hq
    obtain ⟨ρ, hρ, hline⟩ := candidateLine_local hO hp b
    let z' (u : ℝ) := z (p h + u • b)
    have hzero : z' 0 = z (p h) := by simp [z']
    have cX (m : ℕ) : ContDiffOn ℝ 1 (fun r : ℝ × ℝ => coordinates m (F.flow (z' r.1) r.2))
        (Ioo (-ρ) ρ ×ˢ I) :=
      (cx m).comp (f := fun r : ℝ × ℝ => (p h + r.1 • b, r.2)) (by fun_prop)
        (fun _ hr => ⟨hline hr.1, hr.2⟩)
    have hleft : uIcc s q ⊆ Icc s t := by
      rw [uIcc_of_le hq.1.le]
      exact Icc_subset_Icc le_rfl hq.2
    have hright : uIcc t q ⊆ Icc s t := by
      rw [uIcc_comm, uIcc_of_le hq.2]
      exact Icc_subset_Icc hq.1.le le_rfl
    have hlen₁ : |q - s| ≤ J := by rw [abs_of_nonneg (sub_nonneg.mpr hq.1.le)]; linarith [hq.2]
    have hlen₂ : |q - t| ≤ J := by rw [abs_of_nonpos (sub_nonpos.mpr hq.2)]; linarith [hq.1]
    have h := tested_mixed_flight_bound F W hδ hD hρ hA₁ hB hV hK hE₀ hE₁
      hDates (left_mem_Icc.mpr hst) hq' (right_mem_Icc.mpr hst) hleft hright hlen₁ hlen₂
      (z := z') (a := fun u q => Yₐ.value (p h + u • b, q))
      (b := fun q => Yᵦ.value (p h,q)) (dY := fun q => Yₐᵦ (p h,q))
      (fun _ hr => hx _ (hline hr)) he hLate he₀ he₁ hl₀ hl₁ cX
      (fun q hq => ⟨Yᵦ.smooth _ ⟨hp,hq⟩, Yᵦ.derivative _ hp q hq⟩)
      (mixed _ hp _ (hDates hq'))
      (by rw [hzero]; exact flight _ hp)
      (by simpa only [hzero, zero_smul, add_zero] using rates _ hp)
    obtain ⟨r, hr, hnorm⟩ := h
    refine ⟨r, ?_, hnorm⟩
    have hshift := hr.comp_of_eq h ((hasDerivAt_id' h).sub_const h) (sub_self h).symm
    apply (hshift.congr_deriv (by simp)).congr_of_eventuallyEq
    apply Eventually.of_forall
    intro u
    have heq : p h + (u - h) • b = p u := by dsimp [p]; rw [sub_smul]; abel
    simp only [Function.comp_apply, f, Y, z', heq]
  obtain ⟨hd, hn⟩ := literal_skew_mixed_of_smooth_tested hst hσ isOpen_Ioo hDates hfirst cs hbnd
  exact ⟨_, hd, hn⟩

/-- Joint regularity of the solved family constructs the two actual
directions and the derivative of the first direction along the second. -/
theorem solved_directions_of_joint (F : EinsteinFlow c)
    {z : Param → Amp} {O : Set Param} {D : ℝ} (hO : IsOpen O)
    (hY : ∀ p ∈ O ×ˢ Ioo (-D) D, SmoothEnergy (F.flow (z p.1) p.2))
    (cY : ∀ m, ContDiffOn ℝ 3 (fun p : Param × ℝ => coordinates m (F.flow (z p.1) p.2))
      (O ×ˢ Ioo (-D) D)) (a b : Param) :
    ∃ Yₐ : SolvedDirection F z O D a, ∃ _Yᵦ : SolvedDirection F z O D b,
      ∃ Yₐᵦ : Param × ℝ → Amp,
        (∀ p ∈ O ×ˢ Ioo (-D) D, SmoothEnergy (Yₐᵦ p)) ∧
        ∀ β ∈ O, ∀ q ∈ Ioo (-D) D, ∀ m, HasDerivAt
          (fun h : ℝ => coordinates m (Yₐ.value (β + h • b, q))) (coordinates m (Yₐᵦ (β, q))) 0 := by
  have ho : IsOpen (O ×ˢ Ioo (-D) D) := hO.prod isOpen_Ioo
  obtain ⟨Y₁, h₁, c₁, d₁⟩ := scale_direction (n := 2) ho hY cY (a, 0)
  obtain ⟨Y₂, h₂, c₂, d₂⟩ := scale_direction (n := 2) ho hY cY (b, 0)
  obtain ⟨Y₁₂, h₁₂, _, d₁₂⟩ := scale_direction (n := 1) ho h₁ c₁ (b, 0)
  have shift (β v : Param) (q h : ℝ) : (β,q) + h • (v,0) = (β + h • v,q) := by
    apply Prod.ext
    · rfl
    · simp
  refine ⟨⟨Y₁, h₁, fun m => (c₁ m).of_le (by decide), ?_⟩,
    ⟨Y₂, h₂, fun m => (c₂ m).of_le (by decide), ?_⟩, Y₁₂, h₁₂, ?_⟩
  · exact fun β hβ q hq m => by simpa only [shift] using d₁ (β,q) ⟨hβ,hq⟩ m
  · exact fun β hβ q hq m => by simpa only [shift] using d₂ (β,q) ⟨hβ,hq⟩ m
  · exact fun β hβ q hq m => by simpa only [shift] using d₁₂ (β,q) ⟨hβ,hq⟩ m

set_option maxHeartbeats 4000000 in
/-- The order-four base and order-three coordinate jet prices on the
registered chart supply the actual rates used by the powered row. -/
theorem registered_gradient_rates (F : EinsteinFlow c) {M : ℝ} (hM : 0 ≤ M) :
    ∃ r > 0, r ≤ F.gradient.radius ∧ ∃ B ≥ 0, ∃ V ≥ 0,
      ∀ {z : Param → Amp} {O : Set Param} {D time : ℝ},
      let Y (p : Param × ℝ) := F.flow (z p.1) p.2
      let U := O ×ˢ Ioo (-D) D
      let C := Real.sqrt (Fintype.card Component)
      IsOpen O → Icc 0 time ⊆ Ioo (-D) D →
      (∀ p ∈ U, SmoothEnergy (Y p)) →
      (∀ m, ContDiffOn ℝ 3 (coordinates m ∘ Y) U) →
      (∀ p ∈ U, inBall r (Y p) ∧ xNorm 4 (Y p) ≤ M) →
      (∀ p ∈ U, ∀ a : Param, ‖a‖ = 1 →
        C * ‖fderiv ℝ (coordinates 3 ∘ Y) p (a,0)‖ ≤ M) →
      (∀ p ∈ U, ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
        C * ‖fderiv ℝ (fderiv ℝ (coordinates 3 ∘ Y)) p (b,0) (a,0)‖ ≤ M) →
      ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      ∃ Yₐ : SolvedDirection F z O D a, ∃ Yᵦ : SolvedDirection F z O D b,
      ∃ Yₐᵦ : Param × ℝ → Amp,
        (∀ p ∈ O, ∀ q ∈ Ioo (-D) D, HasDerivAt
          (fun h : ℝ => coordinates 2 (Yₐ.value (p + h • b, q))) (coordinates 2 (Yₐᵦ (p, q))) 0) ∧
        ∀ p ∈ O, ∀ q ∈ Icc 0 time, ∀ w, SmoothEnergy w →
          let g := gradientRate F (Y (p,q)) (Yₐ.value (p,q)) w
          let g₂ := gradientSecondRate F (Y (p,q)) (Yᵦ.value (p,q)) (Yₐ.value (p,q)) (Yₐᵦ (p,q)) w
          let vel := vectorField (gradientRate F (Y (p,q)) (Yᵦ.value (p,q)) w)
          SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp w ∧
          normAmp g₂ ≤ 2 * B * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w := by
  obtain ⟨r, hr, hrF, B, hB, V, hV, hg⟩ := gradient_rate_bounds F hM
  refine ⟨r, hr, hrF, B, hB, V, hV, ?_⟩
  intro z O D time
  dsimp only
  intro hO htime hY cY hbase hfirst hmixed a b ha hb
  obtain ⟨Yₐ, Yᵦ, Yₐᵦ, hYₐᵦ, hdₐᵦ⟩ := solved_directions_of_joint F hO hY cY a b
  refine ⟨Yₐ, Yᵦ, Yₐᵦ, (fun p hp q hq => hdₐᵦ p hp q hq 2), ?_⟩
  let Y (p : Param × ℝ) := F.flow (z p.1) p.2
  let U := O ×ˢ Ioo (-D) D
  have hU : IsOpen U := hO.prod isOpen_Ioo
  have hline (p v : Param) (q : ℝ) :
      HasDerivAt (fun h : ℝ => (p + h • v, q)) (v,0) 0 :=
    (candidateLine_hasDerivAt p v).prodMk (hasDerivAt_const 0 q)
  have hcoordinate {v : Param} (V : SolvedDirection F z O D v)
      (p : Param) (q : ℝ) (hp : p ∈ O) (hq : q ∈ Ioo (-D) D) :
      coordinates 3 (V.value (p,q)) = fderiv ℝ (coordinates 3 ∘ Y) (p,q) (v,0) := by
    have hmem : (p,q) ∈ U := ⟨hp,hq⟩
    have hd : DifferentiableAt ℝ (coordinates 3 ∘ Y) (p,q) :=
      ((cY 3).differentiableOn (by decide) _ hmem).differentiableAt (hU.mem_nhds hmem)
    have hd' : HasDerivAt (fun h : ℝ => coordinates 3 (Y (p + h • v,q)))
        (fderiv ℝ (coordinates 3 ∘ Y) (p,q) (v,0)) 0 :=
      hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline p v q) (by simp)
    exact (V.derivative p hp q hq 3).unique hd'
  intro p hp q hq w hw
  have hq' := htime hq
  have hp' : (p,q) ∈ U := ⟨hp,hq'⟩
  have h₁ : xNorm 3 (Yₐ.value (p,q)) ≤ M :=
    (xNorm_le_coordinates (Yₐ.smooth _ hp' 3)).trans (by
      rw [hcoordinate Yₐ p q hp hq']
      exact hfirst _ hp' a ha)
  have h₂ : xNorm 3 (Yᵦ.value (p,q)) ≤ M :=
    (xNorm_le_coordinates (Yᵦ.smooth _ hp' 3)).trans (by
      rw [hcoordinate Yᵦ p q hp hq']
      exact hfirst _ hp' b hb)
  have h₁₂ : xNorm 3 (Yₐᵦ (p,q)) ≤ M := by
    have cD := (cY 3).fderiv_of_isOpen (m := 1) hU (by decide)
    have hd := (cD.differentiableOn one_ne_zero _ hp').differentiableAt (hU.mem_nhds hp')
    have hder := (hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (hline p b q) (by simp)).clm_apply
      (hasDerivAt_const (0 : ℝ) (a,0))
    have hder' : HasDerivAt (fun h : ℝ => coordinates 3 (Yₐ.value (p + h • b,q)))
        (fderiv ℝ (fderiv ℝ (coordinates 3 ∘ Y)) (p,q) (b,0) (a,0)) 0 := by
      apply (hder.congr_deriv (by simp [Y])).congr_of_eventuallyEq
      obtain ⟨ρ,hρ,hu⟩ := candidateLine_local hO hp b
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with h hh
      exact hcoordinate Yₐ _ q (hu hh) hq'
    exact (xNorm_le_coordinates (hYₐᵦ _ hp' 3)).trans (by
      rw [(hdₐᵦ p hp q hq' 3).unique hder']
      exact hmixed _ hp' a b ha hb)
  have h₁' := Yₐ.smooth _ hp'
  have h₂' := Yᵦ.smooth _ hp'
  have hm := hYₐᵦ _ hp'
  have hr₁ := hg (hbase _ hp').1 (hY _ hp') (hbase _ hp').2 h₁' h₁ h₂' h₂ hm h₁₂ hw
  have hr₂ := hg (hbase _ hp').1 (hY _ hp') (hbase _ hp').2 h₂' h₂ h₁' h₁ hm h₁₂ hw
  exact ⟨hr₁.1, hr₂.2.1, hr₁.2.2.1, hr₂.2.2.2.1, hr₂.2.2.2.2⟩

/-- The original skew is bounded by the physical endpoint norm and the
uniform return bound. This is the order-zero date-pair majorant. -/
theorem returnedSkew_norm_bound (a : Arm w L) (β : Param) (q : DatePair)
    {K Z : ℝ} (ht : TangentBound K (S [(P.z β, q.1)]))
    (hs : TangentBound K (S [(P.z β, q.2)]))
    (hl : normAmp (a.axis q.1) ≤ Z) (he : normAmp (a.axis q.2) ≤ Z) :
    ‖returnedSkew S P a β q‖ ≤ (K * Z)^2 := by
  have hK := zero_le_one.trans ht.1
  have hZ := (Real.sqrt_nonneg _).trans he
  let l := returnedAxis S P a β q.1
  let e := returnedAxis S P a β q.2
  have hL := mapValid (S [(P.z β, q.1)]).continuous.2 (a.valid.2.2 q.1)
  have hE := mapValid (S [(P.z β, q.2)]).continuous.2 (a.valid.2.2 q.2)
  rw [returnedSkew, Real.norm_eq_abs]
  calc
    _ ≤ normAmp l * normAmp e := (Complex.abs_im_le_norm _).trans (pair_bound hL hE)
    _ ≤ (K * Z) * (K * Z) :=
      mul_le_mul ((ht.2 _ (a.valid.2.2 q.1)).2.trans (mul_le_mul_of_nonneg_left hl hK))
        ((hs.2 _ (a.valid.2.2 q.2)).2.trans (mul_le_mul_of_nonneg_left he hK))
        (Real.sqrt_nonneg _) (mul_nonneg hK hZ)
    _ = _ := by ring

/-- The actual earliest and latest fixed labels give the literal skew
readout at every candidate of the registered neighborhood. -/
theorem grazing_powered_pair_readout (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    {O : Set Param} (hx : F.KernelDomain (fun β => energyData c (P.z β)) O δ D)
    (matched : ∀ β ∈ O, ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
      (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z β)) v q))
    {q : DatePair} {earlier later : Bool}
    (he : q.2 ∈ bumpDates u (date earlier)) (hl : q.1 ∈ bumpDates u (date later))
    (hs : |q.2| < D) (ht : |q.1| < D) :
    let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
    let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
    EqOn (fun β => returnedSkew S P (T.arms i r) β q) (fun β =>
      endpointRead c zₜ (coordinates 0 (energyFlight F (energyData c (P.z β)) q.2 q.1 (energyData c zₛ)))) O := by
  dsimp only
  intro β hβ
  obtain ⟨hSmooth, hEntrance, hSlab⟩ := hx β hβ
  have he' := (grazing_endpoint_label i r site earlier he).2
  have hl' := (grazing_endpoint_label i r site later hl).1
  have hdates := (pilotGrazing_poweredDates site).2
  have hdist := abs_sub q.1 q.2
  have hD₀ : 0 < D := (abs_nonneg _).trans_lt hs
  exact literal_skew_readout F S (T.arms i r) β q he' (Eventually.of_forall (congrFun hl'))
    (W.interval hδ hSmooth hEntrance) (W.at_date hδ hSmooth hEntrance hD hSlab hs.le)
    (by linarith) (by linarith) (by linarith) (fun t ht v hv => by
      simp only [mem_insert_iff, mem_singleton_iff] at ht
      rcases ht with rfl | rfl
      · exact matched β hβ _ (Ioo_subset_Icc_self (hdates earlier he)) v hv
      · exact matched β hβ _ (Ioo_subset_Icc_self (hdates later hl)) v hv)

/-- The tested first integral costs order zero at each original bank. -/
theorem first_tested_integral_bound (F : EinsteinFlow c) {s t K E₀ L₀ A B : ℝ}
    (hst : s ≤ t) (hK : 0 ≤ K) (hA : 0 ≤ A) (hB : 0 ≤ B)
    {z early late : Amp} {Yₐ : ℝ → Amp}
    (he₀ : normAmp early ≤ E₀ * Real.sqrt K) (hl₀ : normAmp late ≤ L₀ * Real.sqrt K)
    (flight : ∀ q ∈ Icc s t,
      let u := energyFlight F z s q early
      let v := energyFlight F z t q late
      SmoothEnergy u ∧ SmoothEnergy v ∧ normAmp u ≤ A * normAmp early ∧ normAmp v ≤ A * normAmp late)
    (rate : ∀ q ∈ Icc s t,
      let u := energyFlight F z s q early
      let g := gradientRate F (F.flow z q) (Yₐ q) u
      SmoothEnergy g ∧ normAmp g ≤ B * normAmp u) :
    ‖∫ q in s..t, -(c.hbar⁻¹ * (pairAmp
        (gradientRate F (F.flow z q) (Yₐ q) (energyFlight F z s q early))
        (energyFlight F z t q late)).re)‖ ≤ c.hbar⁻¹ * (B * A * E₀ * (A * L₀)) * K * (t - s) := by
  rw [← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro q hq
  rw [uIoc_of_le hst] at hq
  have hq' := Ioc_subset_Icc_self hq
  let u := energyFlight F z s q early
  let v := energyFlight F z t q late
  let g := gradientRate F (F.flow z q) (Yₐ q) u
  have h₁ := flight q hq'
  have h₂ := rate q hq'
  have hu : normAmp u ≤ A * (E₀ * Real.sqrt K) :=
    h₁.2.2.1.trans (mul_le_mul_of_nonneg_left he₀ hA)
  have hv : normAmp v ≤ A * (L₀ * Real.sqrt K) :=
    h₁.2.2.2.trans (mul_le_mul_of_nonneg_left hl₀ hA)
  have hg : normAmp g ≤ B * (A * (E₀ * Real.sqrt K)) :=
    h₂.2.trans (mul_le_mul_of_nonneg_left hu hB)
  have hℏ := inv_nonneg.mpr c.quantum.le
  change ‖-(c.hbar⁻¹ * (pairAmp g v).re)‖ ≤ _
  rw [Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hℏ]
  calc
    _ ≤ c.hbar⁻¹ * (normAmp g * normAmp v) := mul_le_mul_of_nonneg_left
      ((Complex.abs_re_le_norm _).trans
        (pair_bound (amplitude_norm_of_order (h₂.1 0)).1 (amplitude_norm_of_order (h₁.2.1 0)).1)) hℏ
    _ ≤ c.hbar⁻¹ * ((B * (A * (E₀ * Real.sqrt K))) * (A * (L₀ * Real.sqrt K))) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hg hv (Real.sqrt_nonneg _) ((Real.sqrt_nonneg _).trans hg)) hℏ
    _ = _ := by linear_combination c.hbar⁻¹ * B * A * E₀ * (A * L₀) * Real.sq_sqrt hK

/-- Apply the actual signed candidate variations to every powered pair
of the original row and differentiate its canonical ordered phase. -/
theorem grazing_phase_hessian_of_registered_flight (F : EinsteinFlow c)
    {d A δ D J A₁ B V E₀ E₁ R Z Kphys : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (hJ : P.time ≤ J) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hR : 0 ≤ R) (hKphys : 1 ≤ Kphys)
    (i : Fin 6) (r : Record) (hcarrier : T.K i ≤ R * (T.K i)^2)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (paired : pairedFlight S T i r)
    (hdates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    (moments : ∀ side t, t ∈ bumpDates u (date side) →
      let z := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
      normAmp (energyData c z) ≤ E₀ * Real.sqrt (T.K i) ∧
      xNorm 1 (energyData c z) ≤ E₁ * (T.K i * Real.sqrt (T.K i)) ∧
      normAmp ((T.arms i r).axis t) ≤ Z)
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    (hseed : ∀ β ∈ O, Seed c χ β (P.z β)) (hpos : ∀ β ∈ O, 0 < β.1)
    (hx : F.KernelDomain (fun β => energyData c (P.z β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (P.z q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (matched : ∀ β ∈ O, ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
      (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z β)) v q))
    (physical : ∀ β ∈ O, (∀ t ∈ Icc 0 P.time, TangentBound Kphys (S [(P.z β, t)])) ∧
      ∀ f, Amplitude f → ContinuousOn (fun t => ampLp ((S [(P.z β, t)]).direct f)) (Icc 0 P.time))
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    (flight : ∀ p ∈ O, ∀ i ∈ Icc 0 P.time, ∀ j ∈ Icc 0 P.time, ∀ w, SmoothEnergy w →
      let z := energyData c (P.z p)
      SmoothEnergy (energyFlight F z i j w) ∧
      normAmp (energyFlight F z i j w) ≤ A * normAmp w ∧
      xNorm 1 (energyFlight F z i j w) ≤ A₁ * xNorm 1 w)
    (rates : ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      let z := fun β => energyData c (P.z β)
      ∃ Yₐ : SolvedDirection F z O D a, ∃ Yᵦ : SolvedDirection F z O D b,
      ∃ Yₐᵦ : Param × ℝ → Amp,
        (∀ p ∈ O, ∀ q ∈ Ioo (-D) D, HasDerivAt
          (fun h : ℝ => coordinates 2 (Yₐ.value (p + h • b, q))) (coordinates 2 (Yₐᵦ (p, q))) 0) ∧
        ∀ p ∈ O, ∀ q ∈ Icc 0 P.time, ∀ w, SmoothEnergy w →
          let Y := F.flow (z p) q
          let g := gradientRate F Y (Yₐ.value (p, q)) w
          let g₂ := gradientSecondRate F Y (Yᵦ.value (p, q)) (Yₐ.value (p, q)) (Yₐᵦ (p, q)) w
          let vel := vectorField (gradientRate F Y (Yᵦ.value (p, q)) w)
          SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp w ∧
          normAmp g₂ ≤ 2 * B * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w) :
    let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
    let M := c.hbar⁻¹ * ((2 * B * A * E₀) * (A * E₀) * R +
      ((B * A * E₀) * (C * E₁) + (B * C * E₁) * (A * E₀))) * J
    let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M * (T.K i)^2 := by
  dsimp only
  let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
  let M₀ := (Kphys * Z)^2
  let M₁ := c.hbar⁻¹ * (B * A * E₀ * (A * E₀)) * T.K i * J
  let M₂ := c.hbar⁻¹ * ((2 * B * A * E₀) * (A * E₀) * R +
      ((B * A * E₀) * (C * E₁) + (B * C * E₁) * (A * E₀))) * J
  let z (β : Param) := energyData c (P.z β)
  have hA := zero_le_one.trans W.bound
  have hK := (grazingCarrier_positive site).le
  have hℏ := inv_nonneg.mpr c.quantum.le
  have hJ₀ := P.future.1.le.trans hJ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hsmooth (q : DatePair) (hpow : orderedWeight (T.arms i r).h q ≠ 0) :
      ContDiffOn ℝ 2 (fun β => returnedSkew S P (T.arms i r) β q) O := by
    obtain ⟨_, ⟨later, hl⟩, ⟨earlier, he⟩⟩ := grazing_powered_dates_of_weight i r site hpow
    exact (grazing_skew_smooth_on F S i r site W hδ hD₀ hD hO hseed hpos hx cx matched
      (hdates earlier he) (hdates later hl) hpow).of_le (by simp)
  apply grazing_phase_hessian_of_weighted_value i r site hO hβ
    (B₀ := M₀) (B₁ := M₁) (B₂ := M₂) (sq_nonneg _) (by dsimp [M₁]; positivity) hM₂
    (fun p hp => grazing_weighted_value_measurable i r site paired predicted hKphys
      (physical p hp).1 (physical p hp).2) hsmooth
  dsimp only
  intro q p hp hpow
  obtain ⟨horder, ⟨later, hl⟩, ⟨earlier, he⟩⟩ := grazing_powered_dates_of_weight i r site hpow
  let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
  let skew (β : Param) := returnedSkew S P (T.arms i r) β q
  have hS := Ioo_subset_Icc_self ((pilotGrazing_poweredDates site).2 earlier he)
  have hT := Ioo_subset_Icc_self ((pilotGrazing_poweredDates site).2 later hl)
  have hsub : Icc q.2 q.1 ⊆ Icc 0 P.time := Icc_subset_Icc hS.1 hT.2
  have hs := abs_lt.mpr (hdates earlier he)
  have ht := abs_lt.mpr (hdates later hl)
  have hLen : q.1 - q.2 ≤ J := by linarith [hS.1, hT.2]
  have heE := CarrierLabels.smoothLabels c zₛ
  have hlE := CarrierLabels.smoothLabels c zₜ
  have heM := moments earlier q.2 he
  have hlM := moments later q.1 hl
  have hread := grazing_powered_pair_readout F W hδ hD i r site hx matched he hl hs ht
  have cs := hsmooth q hpow
  refine ⟨returnedSkew_norm_bound (T.arms i r) p q ((physical p hp).1 _ hT)
    ((physical p hp).1 _ hS) hlM.2.2 heM.2.2, ?_, ?_⟩
  · apply ContinuousLinearMap.opNorm_le_of_unit_norm (by dsimp [M₁]; positivity)
    intro a ha
    obtain ⟨Yₐ, _, _, _, hrates⟩ := rates a a ha ha
    have hfirst := registered_first_tested F W hδ hD hs ht hO hp a zₜ hx heE cx
      (Yₐ := fun q => Yₐ.value (p,q))
      (fun q hq => ⟨Yₐ.smooth _ ⟨hp,hq⟩, Yₐ.derivative p hp q hq⟩)
      (fun m => (Yₐ.joint m).continuousOn.comp (f := fun q => (p,q))
        (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hp,hq⟩)) hread
    have hd := (cs.differentiableOn (by decide) p hp).differentiableAt (hO.mem_nhds hp)
    rw [(hd.hasFDerivAt.comp_hasDerivAt_of_eq 0 (candidateLine_hasDerivAt p a) (by simp)).unique hfirst]
    have hbnd := first_tested_integral_bound F horder.le hK hA hB
      (z := z p) (Yₐ := fun q => Yₐ.value (p,q)) heM.1 hlM.1
      (fun q hq => by
        have he' := flight p hp _ hS _ (hsub hq) _ heE
        have hl' := flight p hp _ hT _ (hsub hq) _ hlE
        exact ⟨he'.1, hl'.1, he'.2.1, hl'.2.1⟩)
      (fun q hq => by
        have he' := flight p hp _ hS _ (hsub hq) _ heE
        have hr := hrates p hp _ (hsub hq) _ he'.1
        exact ⟨hr.1, hr.2.2.1⟩)
    exact hbnd.trans (mul_le_mul_of_nonneg_left hLen (by positivity))
  · apply (ambient_hessian_bound_of_directions hO hp cs (mul_nonneg hM₂ (sq_nonneg _)) ?_).2.2
    intro a b ha hb
    obtain ⟨Yₐ, Yᵦ, Yₐᵦ, hmixed, hrates⟩ := rates a b ha hb
    obtain ⟨v, hv, hvb⟩ := registered_mixed_tested F W hδ hD hs ht horder.le hLen hA₁ hB hV hK
      hE₀ hE₁ hO hp zₜ hx heE heM.1 heM.2.1 hlM.1 hlM.2.1 cx Yₐ Yᵦ Yₐᵦ hmixed hread cs
      (fun p hp s hs t ht => flight p hp s (hsub hs) t (hsub ht))
      (fun p hp q hq => hrates p hp q (hsub hq))
    refine ⟨v, hv, hvb.trans ?_⟩
    calc
      _ ≤ c.hbar⁻¹ * ((2 * B * A * E₀) * (A * E₀) * T.K i +
          ((B * A * E₀) * (C * E₁) + (B * C * E₁) * (A * E₀)) * (T.K i)^2) * J := by
        gcongr
      _ ≤ c.hbar⁻¹ * ((2 * B * A * E₀) * (A * E₀) * (R * (T.K i)^2) +
          ((B * A * E₀) * (C * E₁) + (B * C * E₁) * (A * E₀)) * (T.K i)^2) * J := by
        gcongr
      _ = _ := by dsimp [M₂]; ring

/-- Transfer the two literal grazing rows on their local ambient neighborhoods
to the canonical chord phase pair at a candidate of the original reached set. -/
theorem grazing_phasePair_hessian_of_local_rows (r : Record) {l : Fin 3}
    (hl : 0 < l.val) (hC : 0 < C) (hK : 0 ≤ T.K (leftArm l))
    {M : ℝ} (hM : 0 ≤ M) {β : Param} (_hβ : β ∈ domain T l r)
    (rows : ∀ i ∈ ({leftArm l, rightArm l} : Finset (Fin 6)),
      let f := fun z => Canonical.Stations.phase S P (T.arms i r) z
      ∃ O : Set Param, IsOpen O ∧ β ∈ O ∧
        ∀ z ∈ O, DifferentiableAt ℝ f z ∧ DifferentiableAt ℝ (fderiv ℝ f) z ∧
          ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ 4 * M * (T.K i)^2) :
    let f := phasePair S T r (leftArm l) (rightArm l)
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M * max 1 (C^4) * (T.K (leftArm l))^2 := by
  let ψ i z := Canonical.Stations.phase S P (T.arms i r) z
  let a := leftArm l
  let b := rightArm l
  let φ := phasePair S T r a b
  have ha : ¬ a.val < 2 := by change ¬ 2*l.val < 2; omega
  have hb : ¬ b.val < 2 := by change ¬ 2*l.val+1 < 2; omega
  have heq : φ = fun z => (ψ a z, ψ b z) := by
    funext z
    simp [φ, ψ, phasePair, PilotChordInverse.divisor, ha, hb]
  obtain ⟨O₀, hO₀, hβ₀, h₀⟩ := rows a (by simp [a])
  obtain ⟨O₁, hO₁, hβ₁, h₁⟩ := rows b (by simp [b])
  have hφ : DifferentiableAt ℝ φ β := by
    rw [heq]
    exact (h₀ β hβ₀).1.prodMk (h₁ β hβ₁).1
  let E : PhaseDiff × PhaseDiff →L[ℝ] (Param →L[ℝ] Param) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  have hE (s t : PhaseDiff) : E (s,t) = s.prod t := rfl
  have hFirst : (fun z => E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z)) =ᶠ[𝓝 β] fderiv ℝ φ := by
    filter_upwards [hO₀.mem_nhds hβ₀, hO₁.mem_nhds hβ₁] with z hz₀ hz₁
    change E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z) = fderiv ℝ φ z
    rw [heq, hE, (h₀ z hz₀).1.fderiv_prodMk (h₁ z hz₁).1]
  let D₀ := fderiv ℝ (fderiv ℝ (ψ a)) β
  let D₁ := fderiv ℝ (fderiv ℝ (ψ b)) β
  have hD : HasFDerivAt (fderiv ℝ φ) (E.comp (D₀.prod D₁)) β :=
    (E.hasFDerivAt.comp β (((h₀ β hβ₀).2.1.hasFDerivAt).prodMk
      ((h₁ β hβ₁).2.1.hasFDerivAt))).congr_of_eventuallyEq hFirst.symm
  have hK₁ : 0 ≤ T.K b := by
    have hsep : 2 * T.K a < T.K b := T.separated a b (by change 2*l.val < 2*l.val+1; omega)
    linarith
  have hRight : (T.K b)^2 ≤ C^4 * (T.K a)^2 := by
    calc
      _ ≤ (C^2 * T.K a)^2 := by
        simpa only [pow_two] using mul_self_le_mul_self hK₁ (grazing_pair_carrier_le r hl hC)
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
    apply (h₀ β hβ₀).2.2.trans
    nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_left 1 (C^4)))]
  · apply (D₁.le_opNorm v).trans
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    apply (h₁ β hβ₁).2.2.trans
    nlinarith [mul_le_mul_of_nonneg_left hRight hM,
      mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_right 1 (C^4)))]

end QG.Scalar.Laboratory.PilotGrazingDatePairs
