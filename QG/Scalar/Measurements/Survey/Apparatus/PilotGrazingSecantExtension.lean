import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs

/-! A canonical seed-flight extension for the original grazing chord secants. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ContDiff Interval InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingSecantExtension

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow Canonical.Stations
  Canonical.StationSources QG.Scalar.Fields QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet PilotGrazingFlightInsertions PilotGrazingPhaseHessian
  PilotGrazingAmbient PilotGrazingDatePairs PilotChordInverse
  QG.Scalar.Geometry.DifferenceProof NativePilotAdmission
open ScalarModel.Stations (Record)
open private grazingSynthesisLabel grazingLabel_eq_sum amplitudeLinear weightedAmpLinear
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private radialSquared from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingAmbient
open private label_toAmp_amplitude xWeight_order_zero from QG.Scalar.Fields.Probes.Moments.ResponseClassical
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
open private candidateLine_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open private norm_triangle grazing_divisors from QG.Scalar.Measurements.Survey.Apparatus.PilotChordInverse
open private pulseMajorant norm_orderedWeight_le twice_under_integral
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C} {S : History → Tangent}

/-- The canonical seed extension itself is a smooth energy family on the
positive first-parameter half-space, independently of the ambient prior. -/
theorem seed_smooth_on (c : Constants) (χ : Test) (O : Set Param)
    (hpos : ∀ β ∈ O, 0 < β.1) :
    TangentBuffer.SmoothFamily (fun β => energyData c (seedLabel c χ β)) O := by
  let a (β : Param) := Real.sqrt (β.1 / (Real.pi * c.G))
  let z₀ := momentumPulse χ
  let z₁ := momentumPulse (radialSquared χ)
  let u₀ := energyData c z₀
  let u₁ := energyData c z₁
  have hu₀ := CarrierLabels.smoothLabels c z₀
  have hu₁ := CarrierLabels.smoothLabels c z₁
  have ha : ContDiffOn ℝ ∞ a O := by
    apply ((contDiff_fst.div_const _).contDiffOn.sqrt fun β hβ => ?_)
    exact (div_pos (hpos β hβ) (mul_pos Real.pi_pos c.gravity)).ne'
  refine ⟨fun β _ => CarrierLabels.smoothLabels c (seedLabel c χ β), fun m => ?_⟩
  apply ((ha.smul contDiffOn_const).add
    ((contDiffOn_snd.neg.mul ha).smul contDiffOn_const) :
    ContDiffOn ℝ ∞ (fun β => a β • coordinates m u₀ + (-β.2 * a β) • coordinates m u₁) O).congr
  intro β _
  have hb : energyData c (seedLabel c χ β) = a β • u₀ + (-β.2 * a β) • u₁ := by
    funext k
    simp only [seedLabel, energyData, toEnergy, weightedAmp, amplitude_add_label, amplitude_smul_label,
      Pi.add_apply, Pi.smul_apply, smul_add, a, z₀, z₁, u₀, u₁]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  rw [Function.comp_apply, hb, coordinates_add (x_smul _ (hu₀ m)) (x_smul _ (hu₁ m)),
    coordinates_smul _ (hu₀ m), coordinates_smul _ (hu₁ m)]
  rfl

/-- Read the actual installed earlier bank through the signed seed flight
and test it against the actual installed later bank. -/
def seedFlightRead (F : EinsteinFlow c) (χ : Test) (K : ℝ) (E : Bool → BumpFrame w)
    (earlier later : Bool) (β : Param) (q : DatePair) : ℝ :=
  let zₛ := grazingSynthesisLabel (E earlier) K ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) K ((E later).coefficients q.1)
  endpointRead c zₜ (coordinates 0 (energyFlight F (energyData c (seedLabel c χ β))
    q.2 q.1 (energyData c zₛ)))

/-- The extension uses the canonical weight and the two actual date supports.
Only the nonzero-weight part contributes to the integral. -/
def seedFlightSkew (F : EinsteinFlow c) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (β : Param) (q : DatePair) : ℝ :=
  if h : orderedWeight (T.arms i r).h q ≠ 0 then
    let sides := grazing_powered_dates_of_weight i r site h
    seedFlightRead F χ (T.K i) E sides.2.2.choose sides.2.1.choose β q
  else 0

/-- Ambient scalar phase extension for the original powered row. -/
def seedFlightPhase (F : EinsteinFlow c) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (β : Param) : ℝ :=
  ∫ q, orderedWeight (T.arms i r).h q • seedFlightSkew F i r site β q

/-- The original prior supplies regular singletons on its closed box.
The canonical linearization matches them to the signed flow under the
original size and time margins. -/
theorem prior_box_singleton_registration (F : EinsteinFlow c) :
    ∃ d > 0, ∃ τ > 0,
      e.flow = F.flow → e.small ≤ d → e.time ≤ τ → Canonical.Linearizes e S →
      ∀ β ∈ P.box,
        (∀ t ∈ Icc 0 P.time, ∀ v, AmpCore c v →
          (S [(P.z β, t)]).direct (toAmp c v) =ᵐ[volume]
            toAmp c (F.tangent (energyData c (P.z β)) v t)) ∧
        ∀ f, Amplitude f → ContinuousOn
          (fun t => ampLp ((S [(P.z β, t)]).direct f)) (Icc 0 P.time) := by
  obtain ⟨d, hd, _, τ, hτ, _, K, _, hmatch⟩ := matchedEinstein_singleton_direct F
  refine ⟨d, hd, τ, hτ, ?_⟩
  intro hF hsize htime hS β hβ
  obtain ⟨_, _, _, _, _, _, _, hreg⟩ := (P.D β).regular
  have hT := hreg P.time (P.future.2 β hβ (right_mem_Icc.mpr P.future.1.le))
  obtain ⟨R, hR, hc⟩ := hmatch e hF hsize htime S hS hT
  rw [uIcc_of_le P.future.1.le] at hR hc
  exact ⟨fun t ht => (hR t ht).2.2, hc⟩

/-- The unchanged phase on the box is the signed seed-flight phase
whenever the original singletons are matched at the powered dates. -/
theorem seedFlightPhase_eqOn_phase (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    {U : Set Param} (hU : U ⊆ P.box)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) U δ D)
    (matched : ∀ β ∈ U, ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
      (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z β)) v q)) :
    EqOn (seedFlightPhase F i r site) (Canonical.Stations.phase S P (T.arms i r)) U := by
  intro β hβ
  have hz : P.z β = seedLabel c χ β := prior_seed_on_box (P := P) (hU hβ)
  have hx' : F.KernelDomain (fun β => energyData c (P.z β)) {β} δ D := by
    intro z h
    have : z = β := h
    subst z
    simpa only [hz] using hx β hβ
  have hmatch' (z : Param) (hz' : z ∈ ({β} : Set Param)) :
      ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
        (S [(P.z z, q)]).direct (toAmp c v) =ᵐ[volume]
          toAmp c (F.tangent (energyData c (P.z z)) v q) := by
    have : z = β := hz'
    subst z
    exact matched β hβ
  unfold seedFlightPhase
  rw [phase_eq_ordered_skew]
  apply integral_congr_ae
  filter_upwards with q
  have hweight : (if q.2 < q.1 then
        (1/2 : ℝ) * (T.arms i r).h q.1 * (T.arms i r).h q.2 *
          (2 * (pairAmp (returnedAxis S P (T.arms i r) β q.1)
            (returnedAxis S P (T.arms i r) β q.2)).im) else 0) =
        orderedWeight (T.arms i r).h q • returnedSkew S P (T.arms i r) β q := by
    unfold orderedWeight returnedSkew
    split
    · simp only [smul_eq_mul]
      ring
    · simp only [smul_eq_mul, zero_mul]
  rw [hweight]
  by_cases h : orderedWeight (T.arms i r).h q = 0
  · simp only [h, zero_smul]
  unfold seedFlightSkew
  rw [dite_eq_left h]
  let sides := grazing_powered_dates_of_weight i r site h
  have hl := sides.2.1.choose_spec
  have he := sides.2.2.choose_spec
  have hread := grazing_powered_pair_readout F W hδ hD i r site hx' hmatch' he hl
    (abs_lt.mpr (dates _ he)) (abs_lt.mpr (dates _ hl)) (show β ∈ ({β} : Set Param) by simp)
  exact congrArg (orderedWeight (T.arms i r).h q • ·)
    (by simpa only [seedFlightRead, hz] using hread.symm)

/-- On each powered date pair, the seed extension is ambient smooth in
the candidate using the signed Einstein kernel with the actual fixed banks. -/
theorem seedFlightSkew_smooth_on (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    {O : Set Param} (hO : IsOpen O) (hpos : ∀ β ∈ O, 0 < β.1)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (hbase : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D)) (q : DatePair) :
    ContDiffOn ℝ ∞ (fun β => seedFlightSkew F i r site β q) O := by
  by_cases h : orderedWeight (T.arms i r).h q = 0
  · simpa only [seedFlightSkew, h, ne_eq, not_true_eq_false, dite_false] using
      (contDiffOn_const : ContDiffOn ℝ ∞ (fun _ : Param => (0 : ℝ)) O)
  let sides := grazing_powered_dates_of_weight i r site h
  let earlier := sides.2.2.choose
  let later := sides.2.1.choose
  let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
  have hk := W.kernel_smooth_family_on hδ hD₀ hD hO hx (seed_smooth_on c χ O hpos)
    (v := fun _ => energyData c zₛ)
    ⟨fun _ _ => CarrierLabels.smoothLabels _ _, fun _ => contDiffOn_const⟩ hbase 0
  have hqₛ := dates earlier sides.2.2.choose_spec
  have hqₜ := dates later sides.2.1.choose_spec
  have hv := hk.comp (f := fun β => (β, q.2, q.1))
    (contDiffOn_id.prodMk contDiffOn_const) (fun β hβ => ⟨hβ, hqₛ, hqₜ⟩)
  rw [show (fun β => seedFlightSkew F i r site β q) =
      (fun β => seedFlightRead F χ (T.K i) E earlier later β q) by
        funext β
        simp only [seedFlightSkew, dite_eq_left h, earlier, later] ]
  exact (endpointRead c zₜ).contDiff.comp_contDiffOn hv

private theorem bank_coordinates_continuous (R : Label →ₗ[ℝ] Amp) (m : ℕ)
    (hR : ∀ z, X m (R z)) (E : BumpFrame w) (K : ℝ) :
    Continuous (fun v : Fin E.n → Bool → ℝ => coordinates m (R (grazingSynthesisLabel E K v))) := by
  let z₀ (j : Fin E.n) : Label := Real.sqrt (c.hbar / K) • (((E.tensor j, 0), 0) : Label)
  let z₁ (j : Fin E.n) : Label := Real.sqrt (c.hbar * K) • ((0, E.tensor j, 0) : Label)
  have he (v : Fin E.n → Bool → ℝ) :
      coordinates m (R (grazingSynthesisLabel E K v)) =
        ∑ j, (v j false • coordinates m (R (z₀ j)) + v j true • coordinates m (R (z₁ j))) := by
    have hlabel : grazingSynthesisLabel E K v = ∑ j, (v j false • z₀ j + v j true • z₁ j) :=
      grazingLabel_eq_sum E K v
    rw [hlabel, map_sum, (coordinates_sum Finset.univ (fun j => hR _)).2.1]
    apply Finset.sum_congr rfl
    intro j _
    simp only [map_add, map_smul, coordinates_add (x_smul _ (hR _)) (x_smul _ (hR _)),
      coordinates_smul _ (hR _)]
  simp_rw [he]
  apply continuous_finsetSum
  intro j _
  have hc (b : Bool) : Continuous (fun v : Fin E.n → Bool → ℝ => v j b) :=
    (show Continuous (fun g : Bool → ℝ => g b) from continuous_apply b).comp (continuous_apply j)
  exact ((hc false).smul continuous_const).add ((hc true).smul continuous_const)

private theorem endpointRead_eq_coordinate_pair (z : Label) (v : Phase) :
    endpointRead c z v =
      ∑ i, (⟪coordinates 0 (toAmp c (amplitude c.hbar z)) i, v i⟫_ℂ).im := by
  simp only [endpointRead, ellPhase, smul_apply, smul_eq_mul, sum_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]
  change (-1 / 2 : ℝ) * (-2 * _) = _
  simp only [mul_neg, ← mul_assoc, neg_div, neg_mul, neg_neg]
  norm_num

/-- Strong time continuity of the fixed prediction supplies the actual
coefficient paths. The smooth signed kernel then gives continuity of the
seed read on each product of powered supports. -/
theorem seedFlightRead_continuousOn_dates (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    (paired : pairedFlight S T i r)
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    {O : Set Param} {β : Param} (hβ : β ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (hbase : ∀ m, ContinuousOn
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D)) (earlier later : Bool) :
    ContinuousOn (seedFlightRead F χ (T.K i) E earlier later β)
      (bumpDates u (date later) ×ˢ bumpDates u (date earlier)) := by
  let z := energyData c (seedLabel c χ β)
  let Dₛ := bumpDates u (date earlier)
  let Dₜ := bumpDates u (date later)
  let J := Ioo (-D) D
  let V := Fin (E earlier).n → Bool → ℝ
  let input (v : V) := energyData c (grazingSynthesisLabel (E earlier) (T.K i) v)
  let toEnergyMap : Label →ₗ[ℝ] Amp :=
    (weightedAmpLinear (fun k => Real.sqrt (c.hbar * ‖k‖))).restrictScalars ℝ ∘ₗ amplitudeLinear c
  let toReadMap : Label →ₗ[ℝ] Amp :=
    (weightedAmpLinear (fun k => (Real.sqrt (c.hbar * ‖k‖))⁻¹)).restrictScalars ℝ ∘ₗ amplitudeLinear c
  have hinput (m : ℕ) : Continuous (coordinates m ∘ input) :=
    bank_coordinates_continuous toEnergyMap m (fun z => CarrierLabels.smoothLabels c z m) _ _
  have hR (z : Label) : X 0 (toReadMap z) := by
    change X 0 (toAmp c (amplitude c.hbar z))
    simpa only [X, xWeight_order_zero] using label_toAmp_amplitude c z
  have hRead := bank_coordinates_continuous toReadMap 0 hR (E later) (T.K i)
  have hcoeff := grazing_powered_coefficients_continuous i r site paired predicted
  have hk := W.kernel_regular_zero hδ hD (x := fun _ : V => z) (v := input)
    (O := Set.univ) isOpen_univ (fun _ _ => hx β hβ) (fun _ _ => CarrierLabels.smoothLabels _ _)
    (fun m => contDiffOn_zero.mpr ((hbase m).comp (f := fun q : V × ℝ => (β,q.2))
      (continuous_const.prodMk continuous_snd).continuousOn (fun _ hq => ⟨hβ,hq.2⟩)))
    (fun m => contDiffOn_zero.mpr (hinput m).continuousOn) 0
  let lift (q : DatePair) : V × (ℝ × ℝ) := ((E earlier).coefficients q.2, q.2, q.1)
  have hcLift : ContinuousOn lift (Dₜ ×ˢ Dₛ) :=
    ((hcoeff earlier).comp continuousOn_snd (fun _ hq => hq.2)).prodMk
      (continuousOn_snd.prodMk continuousOn_fst)
  have hcFlight := hk.continuousOn.comp (f := lift) hcLift
    (fun _ hq => show lift _ ∈ univ ×ˢ (J ×ˢ J) from
      ⟨mem_univ _, dates earlier hq.2, dates later hq.1⟩)
  have hFst : MapsTo Prod.fst (Dₜ ×ˢ Dₛ) Dₜ := fun _ hq => hq.1
  have hcTest := hRead.comp_continuousOn ((hcoeff later).comp continuousOn_fst hFst)
  unfold seedFlightRead
  simp_rw [endpointRead_eq_coordinate_pair]
  apply continuousOn_finsetSum
  intro j _
  exact Complex.continuous_im.comp_continuousOn
    (((continuous_apply j).comp_continuousOn hcTest).inner
      ((continuous_apply j).comp_continuousOn hcFlight))

/-- The extended row's weighted values are Borel measurable in the dates.
Off the reached set the argument uses the seed Einstein chart and needs
strong physical transport only at the original prediction. -/
theorem seedFlight_weighted_value_measurable (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    (paired : pairedFlight S T i r)
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    {O : Set Param} {β : Param} (hβ : β ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (hbase : ∀ m, ContinuousOn
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D)) :
    Measurable (fun q => orderedWeight (T.arms i r).h q • seedFlightSkew F i r site β q) := by
  let a := T.arms i r
  let B (j : Bool) := bumpDates u (date j)
  let Q (j : Bool × Bool) := B j.1 ×ˢ B j.2
  let Wt := orderedWeight a.h
  let read (j : Bool × Bool) := seedFlightRead F χ (T.K i) E j.2 j.1 β
  have hClosed (j : Bool) : IsClosed (B j) := isClosed_tsupport _
  have hm (j : Bool × Bool) : Measurable ((Q j).indicator (read j)) := by
    have hc := seedFlightRead_continuousOn_dates F W hδ hD i r site dates paired predicted
      hβ hx hbase j.2 j.1
    convert hc.measurable_piecewise (continuousOn_const (c := (0 : ℝ)))
      ((hClosed j.1).prod (hClosed j.2)).measurableSet using 1
    funext q
    by_cases h : q ∈ Q j <;> simp [Set.indicator, Set.piecewise, h, Q, B, read]
  have hW : Measurable Wt :=
    (((a.valid.1 0).continuous.measurable.comp measurable_fst).mul
      ((a.valid.1 0).continuous.measurable.comp measurable_snd)).piecewise
        (measurableSet_lt measurable_snd measurable_fst) measurable_const
  have hDisj := (grazingWindow_data T i r site).2.2.1
  have hside (t : ℝ) (j k : Bool) (hj : t ∈ B j) (hk : t ∈ B k) : j = k := by
    cases j <;> cases k
    · rfl
    · exact (Set.disjoint_left.mp hDisj hj hk).elim
    · exact (Set.disjoint_left.mp hDisj hk hj).elim
    · rfl
  have heq (q : DatePair) :
      Wt q * (∑ j : Bool × Bool, ((Q j).indicator (read j)) q) =
        Wt q • seedFlightSkew F i r site β q := by
    by_cases h : Wt q = 0
    · simp only [h, zero_mul, zero_smul]
    let sides := grazing_powered_dates_of_weight i r site h
    let j : Bool × Bool := (sides.2.1.choose, sides.2.2.choose)
    have hj : q ∈ Q j := ⟨sides.2.1.choose_spec, sides.2.2.choose_spec⟩
    rw [Finset.sum_eq_single j]
    · rw [indicator_of_mem hj]
      simp only [seedFlightSkew, dite_eq_left (show orderedWeight (T.arms i r).h q ≠ 0 from h),
        smul_eq_mul]
      rfl
    · intro k _ hk
      apply indicator_of_notMem
      intro hq
      exact hk (Prod.ext (hside _ _ _ hq.1 hj.1) (hside _ _ _ hq.2 hj.2))
    · simp
  have hSum := Finset.measurable_sum (Finset.univ : Finset (Bool × Bool)) fun j _ => hm j
  convert hW.mul hSum using 1
  exact funext fun q => (heq q).symm

/-- The original pulse mass transfers dominated candidate jets of the
seed flight to the Hessian of its weighted phase integral. -/
theorem seedFlightPhase_hessian_of_bounds (F : EinsteinFlow c) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E)
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {B₀ B₁ M : ℝ} (hB₀ : 0 ≤ B₀) (hB₁ : 0 ≤ B₁) (hM : 0 ≤ M)
    (meas : ∀ z ∈ O, Measurable (fun q =>
      orderedWeight (T.arms i r).h q • seedFlightSkew F i r site z q))
    (smooth : ∀ q, ContDiffOn ℝ 2 (fun z => seedFlightSkew F i r site z q) O)
    (bounds : ∀ q z, z ∈ O → orderedWeight (T.arms i r).h q ≠ 0 →
      let f := fun β => seedFlightSkew F i r site β q
      ‖f z‖ ≤ B₀ ∧ ‖fderiv ℝ f z‖ ≤ B₁ ∧ ‖fderiv ℝ (fderiv ℝ f) z‖ ≤ M * (T.K i)^2) :
    let φ := seedFlightPhase F i r site
    DifferentiableAt ℝ φ β ∧ DifferentiableAt ℝ (fderiv ℝ φ) β ∧
      ‖fderiv ℝ φ β‖ ≤ 4 * B₁ ∧ ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ 4 * M * (T.K i)^2 := by
  let a := T.arms i r
  let Wt := orderedWeight a.h
  let B := pulseMajorant a.h
  let f (q : DatePair) (z : Param) := seedFlightSkew F i r site z q
  let f₀ (z : Param) (q : DatePair) := Wt q • f q z
  let f₁ (z : Param) (q : DatePair) := Wt q • fderiv ℝ (f q) z
  let f₂ (z : Param) (q : DatePair) := Wt q • fderiv ℝ (fderiv ℝ (f q)) z
  let E : Fin 3 → ℝ := ![B₀, B₁, M * (T.K i)^2]
  have hM₂ : 0 ≤ M * (T.K i)^2 := mul_nonneg hM (sq_nonneg _)
  have jets (q : DatePair) (z : Param) (hz : z ∈ O) :
      HasFDerivAt (fun v => f₀ v q) (f₁ z q) z ∧
      HasFDerivAt (fun v => f₁ v q) (f₂ z q) z := by
    have h := ((smooth q).differentiableOn (by decide) z hz).differentiableAt (hO.mem_nhds hz)
    have h' := (((smooth q).fderiv_of_isOpen (m := 1) hO (by decide)).differentiableOn
      one_ne_zero z hz).differentiableAt (hO.mem_nhds hz)
    refine ⟨h.hasFDerivAt.const_smul (Wt q), ?_⟩
    change HasFDerivAt (Wt q • fderiv ℝ (f q)) (Wt q • fderiv ℝ (fderiv ℝ (f q)) z) z
    exact h'.hasFDerivAt.const_smul (Wt q)
  have meas₁ (z : Param) (hz : z ∈ O) : Measurable (f₁ z) := by
    have hm := measurable_candidate_fderiv hO hz meas (fun q => (jets q z hz).1.differentiableAt)
    convert hm using 1
    exact funext fun q => (jets q z hz).1.fderiv.symm
  have meas₂ (z : Param) (hz : z ∈ O) : Measurable (f₂ z) := by
    have hm := measurable_candidate_fderiv hO hz meas₁ (fun q => (jets q z hz).2.differentiableAt)
    convert hm using 1
    exact funext fun q => (jets q z hz).2.fderiv.symm
  have scaled {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      (q : DatePair) {g : G} {m : ℝ} (hm : 0 ≤ m) (hg : Wt q ≠ 0 → ‖g‖ ≤ m) :
      ‖Wt q • g‖ ≤ m * B q := by
    by_cases h : Wt q = 0
    · rw [h, zero_smul, norm_zero]
      exact mul_nonneg hm (by dsimp [B, pulseMajorant]; positivity)
    · rw [norm_smul, mul_comm m]
      exact mul_le_mul (norm_orderedWeight_le a.h q) (hg h) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have major (q : DatePair) (z : Param) (hz : z ∈ O) :
      ‖f₀ z q‖ ≤ E 0 * B q ∧ ‖f₁ z q‖ ≤ E 1 * B q ∧ ‖f₂ z q‖ ≤ E 2 * B q :=
    ⟨scaled q hB₀ (fun h => (bounds q z hz h).1),
      scaled q hB₁ (fun h => (bounds q z hz h).2.1),
      scaled (G := PhaseHessian) q hM₂ (fun h => (bounds q z hz h).2.2)⟩
  obtain ⟨hInt, hMass⟩ := grazing_pulse_mass i r site
  have hB : Integrable B volume := hInt.norm.mul_prod hInt.norm
  obtain ⟨hφ, hφ'⟩ := twice_under_integral hO hβ f₀ f₁ f₂ (fun j q => E j * B q)
    (fun j => hB.const_mul (E j))
    (fun z hz => ⟨(meas z hz).aestronglyMeasurable, (meas₁ z hz).aestronglyMeasurable,
      (meas₂ z hz).aestronglyMeasurable⟩) major jets
  change DifferentiableAt ℝ (fun z => ∫ q, f₀ z q) β ∧
    DifferentiableAt ℝ (fderiv ℝ (fun z => ∫ q, f₀ z q)) β ∧ _
  have hMass₂ : (∫ q, B q) ≤ 4 := by
    rw [show (fun q => B q) = fun q : DatePair => ‖a.h q.1‖ * ‖a.h q.2‖ from rfl,
      Measure.volume_eq_prod, integral_prod_mul (fun t => ‖a.h t‖) (fun t => ‖a.h t‖)]
    nlinarith [mul_self_le_mul_self (integral_nonneg (fun t => norm_nonneg (a.h t))) hMass]
  have integralPrice {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]
      {v : DatePair → G} {m : ℝ} (hm : 0 ≤ m) (h : ∀ q, ‖v q‖ ≤ m * B q) :
      ‖∫ q, v q‖ ≤ 4 * m := by
    calc
      _ ≤ ∫ q, ‖v q‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ q, m * B q := integral_mono_of_nonneg (Eventually.of_forall fun q => norm_nonneg _)
        (hB.const_mul _) (Eventually.of_forall h)
      _ ≤ _ := by rw [integral_const_mul, mul_comm 4]; exact mul_le_mul_of_nonneg_left hMass₂ hm
  refine ⟨hφ.differentiableAt, hφ'.differentiableAt, ?_, ?_⟩
  · change ‖fderiv ℝ (fun z => ∫ q, f₀ z q) β‖ ≤ _
    rw [hφ.fderiv]
    exact integralPrice hB₁ (fun q => (major q β hβ).2.1)
  · change ‖fderiv ℝ (fderiv ℝ (fun z => ∫ q, f₀ z q)) β‖ ≤ _
    rw [hφ'.fderiv]
    exact (integralPrice hM₂ (fun q => (major q β hβ).2.2)).trans_eq (by ring)

/-- Both signed restarts control the off-box physical amplitude of the
seed readout. The zero-order majorant uses the original bank norms. -/
theorem seedFlightRead_norm_bound (F : EinsteinFlow c) {d A δ D Z : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    {O : Set Param} {β : Param} (hβ : β ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    {earlier later : Bool} {q : DatePair}
    (he : q.2 ∈ bumpDates u (date earlier)) (hl : q.1 ∈ bumpDates u (date later))
    (hs : |q.2| < D) (ht : |q.1| < D)
    (heZ : normAmp ((T.arms i r).axis q.2) ≤ Z)
    (hlZ : normAmp ((T.arms i r).axis q.1) ≤ Z) :
    ‖seedFlightRead F χ (T.K i) E earlier later β q‖ ≤ A * Z^2 := by
  let z := energyData c (seedLabel c χ β)
  let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
  let dt := q.1 - q.2
  let g := energyFlight F z q.2 q.1 (energyData c zₛ)
  obtain ⟨hz, hent, hslab⟩ := hx β hβ
  have hInit := W.interval hδ hz hent
  have hS := W.at_date hδ hz hent hD hslab hs.le
  have hT := W.at_date hδ hz hent hD hslab ht.le
  have hdt : |dt| ≤ |q.1| + |q.2| := abs_sub _ _
  have hback : F.flow (F.flow z q.1) (-dt) =ᵐ[volume] F.flow z q.2 := by
    have hi := F.solves_autonomy hInit.solved hT.solved (a := q.1) (b := -dt)
      (by linarith [abs_nonneg q.1]) hT.solved.1.symm
      (by rw [show q.1 + -dt = q.2 by dsimp [dt]; ring]; linarith [abs_nonneg q.2])
      (by rw [abs_neg]; linarith [abs_nonneg q.1])
    rw [show q.1 + -dt = q.2 by dsimp [dt]; ring] at hi
    exact hi.symm
  have hc := hS.core hT W.bound (t := dt) (by linarith [abs_nonneg q.1])
    (by linarith [abs_nonneg q.1]) hback
  have hv := (rayDerivative_label c zₛ).core
  have hg : AmpCore c g := hc.maps _ hv
  have hₛ : toAmp c (energyData c zₛ) =ᵐ[volume] (T.arms i r).axis q.2 :=
    (grazing_endpoint_label i r site earlier he).2
  have hₜ : amplitude c.hbar zₜ = (T.arms i r).axis q.1 :=
    (grazing_endpoint_label i r site later hl).1
  have hZ : 0 ≤ Z := (Real.sqrt_nonneg _).trans hlZ
  have hA := zero_le_one.trans W.bound
  change ‖endpointRead c zₜ (coordinates 0 g)‖ ≤ _
  rw [endpointRead_apply zₜ (hg.1 0), Real.norm_eq_abs]
  calc
    _ ≤ normAmp (amplitude c.hbar zₜ) * normAmp (toAmp c g) :=
      (Complex.abs_im_le_norm _).trans (pair_bound (amplitude_valid c.quantum _) hg.2)
    _ ≤ Z * (A * Z) := mul_le_mul (hₜ ▸ hlZ)
      ((hc.bound _ hv).trans (mul_le_mul_of_nonneg_left ((normCongr hₛ).le.trans heZ) hA))
      (Real.sqrt_nonneg _) hZ
    _ = _ := by ring

/-- The original signed chart and bank bounds supply the two ambient
derivatives of the actual seed-flight extension. Registration of the
literal singleton is only needed separately for equality on the box. -/
theorem seedFlightPhase_hessian_of_chart (F : EinsteinFlow c)
    {d A δ D J A₁ B V E₀ E₁ R Z : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (hJ : P.time ≤ J) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hV : 0 ≤ V)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁) (hR : 0 ≤ R)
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
    (hpos : ∀ β ∈ O, 0 < β.1)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    (flight : ∀ p ∈ O, ∀ i ∈ Icc 0 P.time, ∀ j ∈ Icc 0 P.time, ∀ w, SmoothEnergy w →
      let z := energyData c (seedLabel c χ p)
      SmoothEnergy (energyFlight F z i j w) ∧
      normAmp (energyFlight F z i j w) ≤ A * normAmp w ∧
      xNorm 1 (energyFlight F z i j w) ≤ A₁ * xNorm 1 w)
    (rates : ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      let z := fun β => energyData c (seedLabel c χ β)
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
    let f := seedFlightPhase F i r site
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ f β‖ ≤ 4 * (c.hbar⁻¹ * (B * A * E₀ * (A * E₀)) * T.K i * J) ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ 4 * M * (T.K i)^2 := by
  dsimp only
  let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
  let M₀ := A * Z^2
  let M₁ := c.hbar⁻¹ * (B * A * E₀ * (A * E₀)) * T.K i * J
  let M₂ := c.hbar⁻¹ * ((2 * B * A * E₀) * (A * E₀) * R +
      ((B * A * E₀) * (C * E₁) + (B * C * E₁) * (A * E₀))) * J
  let z (β : Param) := energyData c (seedLabel c χ β)
  have hA := zero_le_one.trans W.bound
  have hK := (grazingCarrier_positive site).le
  have hℏ := inv_nonneg.mpr c.quantum.le
  have hJ₀ := P.future.1.le.trans hJ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hM₂ : 0 ≤ M₂ := by dsimp [M₂]; positivity
  have hsmooth (q : DatePair) :
      ContDiffOn ℝ 2 (fun β => seedFlightSkew F i r site β q) O :=
    (seedFlightSkew_smooth_on F W hδ hD₀ hD i r site hdates hO hpos hx cx q).of_le (by simp)
  apply seedFlightPhase_hessian_of_bounds F i r site hO hβ
    (B₀ := M₀) (B₁ := M₁) (M := M₂) (by dsimp [M₀]; positivity) (by dsimp [M₁]; positivity) hM₂
    (fun p hp => seedFlight_weighted_value_measurable F W hδ hD i r site hdates paired predicted
      hp hx (fun m => (cx m).continuousOn)) hsmooth
  intro q p hp hpow
  let sides := grazing_powered_dates_of_weight i r site hpow
  let earlier := sides.2.2.choose
  let later := sides.2.1.choose
  have horder := sides.1
  have he : q.2 ∈ bumpDates u (date earlier) := sides.2.2.choose_spec
  have hl : q.1 ∈ bumpDates u (date later) := sides.2.1.choose_spec
  let zₛ := grazingSynthesisLabel (E earlier) (T.K i) ((E earlier).coefficients q.2)
  let zₜ := grazingSynthesisLabel (E later) (T.K i) ((E later).coefficients q.1)
  let skew (β : Param) := seedFlightSkew F i r site β q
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
  have hread : EqOn skew (fun β =>
      endpointRead c zₜ (coordinates 0 (energyFlight F (z β) q.2 q.1 (energyData c zₛ)))) O := by
    intro β _
    simp only [skew, seedFlightSkew, dite_eq_left hpow, seedFlightRead, zₛ, zₜ, z]
    rfl
  have cs := hsmooth q
  have hvalue := seedFlightRead_norm_bound F W hδ hD i r site hp hx he hl hs ht heM.2.2 hlM.2.2
  refine ⟨?_, ?_, ?_⟩
  · simpa only [skew, seedFlightSkew, dite_eq_left hpow] using hvalue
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

/-- An ambient smooth phase extension only needs to agree with the
literal phase pair on the reached set to give the original chord bounds. -/
theorem grazing_chord_secants_of_extension (r : Record) {l : Fin 3}
    (hl : 0 < l.val) {F : Param → ℝ × ℝ}
    (agrees : EqOn F (phasePair S T r (leftArm l) (rightArm l)) (domain T l r))
    {m V M : ℝ}
    (hm : 0 < m) (hM : 0 ≤ M) (hK : 0 < T.K (leftArm l)) (hC : 0 < C)
    (lower :
     ∀ v : Param, m * T.K (leftArm l) * ‖v‖ ≤
       ‖fderiv ℝ F (T.predict (leftArm l) r).val v‖)
    (upper :
     ‖fderiv ℝ F (T.predict (leftArm l) r).val‖ ≤ V * T.K (leftArm l))
    (smooth :
     ∀ β ∈ domain T l r, DifferentiableAt ℝ F β)
    (smoothD :
     ∀ β ∈ domain T l r, DifferentiableAt ℝ (fderiv ℝ F) β)
    (second :
     ∀ β ∈ domain T l r, ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M * T.K (leftArm l)^2)
    (hRadius : M / C ≤ m/2) (hArc : 2 * (V + m/2) / C ≤ Real.pi)
    {β γ : Param} (hβ : β ∈ domain T l r) (hγ : γ ∈ domain T l r) :
    let G := chordPair S T r (leftArm l) (rightArm l)
    (m / Real.pi * T.K (leftArm l)) * ‖β-γ‖ ≤ ‖G β - G γ‖ ∧
    ‖G β - G γ‖ ≤ 2 * (V + m/2) * T.K (leftArm l) * ‖β-γ‖ := by
  let K := T.K (leftArm l)
  let u := (T.predict (leftArm l) r).val
  let U := domain T l r
  have hu : u ∈ U := ⟨(T.predict (leftArm l) r).property, Or.inr (by
    change ‖u-u‖ ≤ 1/(C*K)
    rw [sub_self, norm_zero]
    positivity)⟩
  have radius {v : Param} (hv : v ∈ U) : ‖v-u‖ ≤ 1/(C*K) :=
    hv.2.resolve_left (Nat.ne_of_gt hl)
  have hconv := domain_convex T l r
  have hClose (v : Param) (hv : v ∈ U) : ‖fderiv ℝ F v - fderiv ℝ F u‖ ≤ m*K/2 := by
    calc
      _ ≤ (M*K^2) * ‖v-u‖ :=
        hconv.norm_image_sub_le_of_norm_fderiv_le smoothD second hu hv
      _ ≤ (M*K^2) * (1/(C*K)) := mul_le_mul_of_nonneg_left (radius hv) (by positivity)
      _ = (M/C)*K := by field_simp [hC.ne', show K ≠ 0 from hK.ne']
      _ ≤ (m/2)*K := mul_le_mul_of_nonneg_right hRadius hK.le
      _ = m*K/2 := by ring
  have hUpper (v : Param) : ‖fderiv ℝ F u v‖ ≤ V*K * ‖v‖ :=
    ((fderiv ℝ F u).le_opNorm v).trans (mul_le_mul_of_nonneg_right upper (norm_nonneg _))
  have h := phase_secants_of_derivative hconv (fderiv ℝ F u) lower hUpper smooth hClose hβ hγ
  have hd : ‖β-γ‖ ≤ 2 * (1/(C*K)) := by
    have hd := norm_triangle β u γ
    rw [norm_sub_rev u γ] at hd
    linarith [radius hβ, radius hγ]
  have hV : 0 ≤ V*K := (norm_nonneg _).trans upper
  have hShort : ‖F β - F γ‖ ≤ Real.pi := by
    calc
      _ ≤ (V*K + m*K/2) * ‖β-γ‖ := h.2
      _ ≤ (V*K + m*K/2) * (2 * (1/(C*K))) :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      _ = 2 * (V+m/2) / C := by field_simp [hC.ne', show K ≠ 0 from hK.ne']
      _ ≤ _ := hArc
  have hβeq := agrees hβ
  have hγeq := agrees hγ
  rw [hβeq, hγeq] at h hShort
  have hD := grazing_divisors (T := T) hl r
  let Ψ := phasePair S T r (leftArm l) (rightArm l)
  have hc := chordPair_secants (S := S) r (leftArm l) (rightArm l) β γ
    (by rw [hD.1]; exact zero_lt_one) (by rw [hD.2]; exact zero_lt_one) (by
      intro i hi
      rw [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · have h : ‖(Ψ β - Ψ γ).1‖ ≤ Real.pi := (le_max_left _ _).trans hShort
        simpa only [Ψ, phasePair, hD.1, div_one, Prod.fst_sub] using h
      · have h : ‖(Ψ β - Ψ γ).2‖ ≤ Real.pi := (le_max_right _ _).trans hShort
        simpa only [Ψ, phasePair, hD.2, div_one, Prod.snd_sub] using h)
  constructor
  · convert (mul_le_mul_of_nonneg_left h.1 (by positivity : 0 ≤ 2 / Real.pi)).trans hc.1 using 1; ring
  · exact hc.2.trans (by linarith only [mul_le_mul_of_nonneg_left h.2 (by norm_num : (0:ℝ) ≤ 2)])

/-- Combine the two row extensions using the canonical carrier comparison.
Each row supplies a neighborhood of the same reached candidate. -/
theorem row_extension_pair_bounds (r : Record) {l : Fin 3} (hl : 0 < l.val)
    (hC : 0 < C) (hK : 0 ≤ T.K (leftArm l)) (ψ : Fin 6 → Param → ℝ)
    {V M : ℝ} (hV : 0 ≤ V) (hM : 0 ≤ M) {β : Param}
    (rows : ∀ i ∈ ({leftArm l, rightArm l} : Finset (Fin 6)),
      ∃ O : Set Param, IsOpen O ∧ β ∈ O ∧
        ∀ z ∈ O, DifferentiableAt ℝ (ψ i) z ∧ DifferentiableAt ℝ (fderiv ℝ (ψ i)) z ∧
          ‖fderiv ℝ (ψ i) z‖ ≤ V * T.K i ∧
          ‖fderiv ℝ (fderiv ℝ (ψ i)) z‖ ≤ 4 * M * (T.K i)^2) :
    let φ := fun z => (ψ (leftArm l) z, ψ (rightArm l) z)
    DifferentiableAt ℝ φ β ∧ DifferentiableAt ℝ (fderiv ℝ φ) β ∧
      ‖fderiv ℝ φ β‖ ≤ V * max 1 (C^2) * T.K (leftArm l) ∧
      ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ 4 * M * max 1 (C^4) * (T.K (leftArm l))^2 := by
  let a := leftArm l
  let b := rightArm l
  let φ := fun z => (ψ a z, ψ b z)
  obtain ⟨O₀, hO₀, hβ₀, h₀⟩ := rows a (by simp [a])
  obtain ⟨O₁, hO₁, hβ₁, h₁⟩ := rows b (by simp [b])
  have hφ : DifferentiableAt ℝ φ β := (h₀ β hβ₀).1.prodMk (h₁ β hβ₁).1
  let E : PhaseDiff × PhaseDiff →L[ℝ] (Param →L[ℝ] Param) :=
    (ContinuousLinearMap.prodₗᵢ ℝ).toLinearIsometry.toContinuousLinearMap
  have hE (s t : PhaseDiff) : E (s,t) = s.prod t := rfl
  have hFirst : (fun z => E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z)) =ᶠ[𝓝 β] fderiv ℝ φ := by
    filter_upwards [hO₀.mem_nhds hβ₀, hO₁.mem_nhds hβ₁] with z hz₀ hz₁
    change E (fderiv ℝ (ψ a) z, fderiv ℝ (ψ b) z) = fderiv ℝ φ z
    rw [show φ = fun z => (ψ a z, ψ b z) from rfl, hE,
      (h₀ z hz₀).1.fderiv_prodMk (h₁ z hz₁).1]
  let D₀ := fderiv ℝ (fderiv ℝ (ψ a)) β
  let D₁ := fderiv ℝ (fderiv ℝ (ψ b)) β
  have hD : HasFDerivAt (fderiv ℝ φ) (E.comp (D₀.prod D₁)) β :=
    (E.hasFDerivAt.comp β (((h₀ β hβ₀).2.1.hasFDerivAt).prodMk
      ((h₁ β hβ₁).2.1.hasFDerivAt))).congr_of_eventuallyEq hFirst.symm
  have hK₁ : 0 ≤ T.K b := by
    have hsep : 2 * T.K a < T.K b := T.separated a b (by change 2*l.val < 2*l.val+1; omega)
    linarith
  have hRatio := grazing_pair_carrier_le (T := T) r hl hC
  have hRight : (T.K b)^2 ≤ C^4 * (T.K a)^2 := by
    calc
      _ ≤ (C^2 * T.K a)^2 := by simpa only [pow_two] using mul_self_le_mul_self hK₁ hRatio
      _ = _ := by ring
  refine ⟨hφ, hD.differentiableAt, ?_, ?_⟩
  · change ‖fderiv ℝ (fun z => (ψ a z, ψ b z)) β‖ ≤ _
    rw [(h₀ β hβ₀).1.fderiv_prodMk (h₁ β hβ₁).1, ContinuousLinearMap.opNorm_prod]
    apply max_le
    · exact (h₀ β hβ₀).2.2.1.trans (by
        calc
          _ ≤ V * max 1 (C^2) * T.K a := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (le_max_left 1 (C^2)) hV) hK)
    · exact (h₁ β hβ₁).2.2.1.trans ((mul_le_mul_of_nonneg_left hRatio hV).trans (by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (le_max_right 1 (C^2)) hV) hK))
  · change ‖fderiv ℝ (fderiv ℝ φ) β‖ ≤ _
    rw [hD.fderiv]
    apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    intro v
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply, hE,
      ContinuousLinearMap.opNorm_prod, Prod.norm_def]
    apply max_le
    · apply (D₀.le_opNorm v).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (h₀ β hβ₀).2.2.2.trans
      nlinarith [mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_left 1 (C^4)))]
    · apply (D₁.le_opNorm v).trans
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      apply (h₁ β hβ₁).2.2.2.trans
      nlinarith [mul_le_mul_of_nonneg_left hRight hM,
        mul_nonneg (mul_nonneg hM (sq_nonneg (T.K a))) (sub_nonneg.mpr (le_max_right 1 (C^4)))]

/-- Agreement on the reached set determines the ambient derivative of two
differentiable phase pairs at the unchanged prediction, including a prediction
on the boundary of the prior. -/
theorem extension_fderiv_at_prediction (r : Record) {l : Fin 3} (hC : 0 < C)
    (hK : 0 < T.K (leftArm l)) {F : Param → ℝ × ℝ}
    (agrees : EqOn F (phasePair S T r (leftArm l) (rightArm l)) (domain T l r))
    (hF : DifferentiableAt ℝ F (T.predict (leftArm l) r).val)
    (hΨ : DifferentiableAt ℝ (phasePair S T r (leftArm l) (rightArm l))
      (T.predict (leftArm l) r).val) :
    fderiv ℝ F (T.predict (leftArm l) r).val =
      fderiv ℝ (phasePair S T r (leftArm l) (rightArm l)) (T.predict (leftArm l) r).val := by
  let u := (T.predict (leftArm l) r).val
  let ρ := 1 / (C * T.K (leftArm l))
  have hρ : 0 < ρ := by positivity
  have hu : u ∈ P.box := (T.predict (leftArm l) r).property
  have hu' : u ∈ domain T l r := ⟨hu, Or.inr (by change ‖u-u‖ ≤ ρ; simpa using hρ.le)⟩
  have hBall : Metric.ball u ρ ∈ 𝓝[P.box] u :=
    mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds _ hρ)
  have hNear : F =ᶠ[𝓝[P.box] u] phasePair S T r (leftArm l) (rightArm l) := by
    filter_upwards [self_mem_nhdsWithin, hBall] with z hz hz'
    exact agrees ⟨hz, Or.inr (le_of_lt (by simpa only [Metric.mem_ball, dist_eq_norm] using hz'))⟩
  have hUnique : UniqueDiffWithinAt ℝ P.box u := by
    apply uniqueDiffOn_convex (s := P.box) (convex_closedBall P.center P.radius) _ u hu
    exact ⟨P.center, Metric.ball_subset_interior_closedBall (Metric.mem_ball_self P.positive.1)⟩
  exact hUnique.eq hF.hasFDerivAt.hasFDerivWithinAt
    (hΨ.hasFDerivAt.hasFDerivWithinAt.congr_of_eventuallyEq hNear (agrees hu'))

/-- The installed calibration transfers its qualitative center rank to
any differentiable extension agreeing on the reached set. -/
theorem calibrated_extension_center_rank {ε : ℝ} (cal : Calibrated S T ε)
    (r : Record) (hr : r ∈ T.records) {l : Fin 3} (hl : 0 < l.val)
    (hC : 0 < C) (hK : 0 < T.K (leftArm l)) {F : Param → ℝ × ℝ}
    (agrees : EqOn F (phasePair S T r (leftArm l) (rightArm l)) (domain T l r))
    (hF : DifferentiableAt ℝ F (T.predict (leftArm l) r).val) :
    (fderiv ℝ F (T.predict (leftArm l) r).val).ker = ⊥ := by
  let u := T.predict (leftArm l) r
  have hu : ‖u.val - (T.predict (leftArm l) r).val‖ ≤ 1 / (C * T.K (leftArm l)) := by
    rw [sub_self, norm_zero]
    positivity
  have hΨ := calibrated_phase_differentiable cal l hr (β := u.val) ⟨u.property, Or.inr hu⟩
  rw [extension_fderiv_at_prediction r hC hK agrees hF hΨ]
  have hD := grazing_divisors (T := T) hl r
  have heq : phasePair S T r (leftArm l) (rightArm l) = fun β =>
      (Canonical.Stations.phase S P (T.arms (leftArm l) r) β,
        Canonical.Stations.phase S P (T.arms (rightArm l) r) β) := by
    funext β
    simp only [phasePair, hD.1, hD.2, div_one]
  rw [heq]
  obtain ⟨_, _, _, _, hfit⟩ := cal
  exact (((hfit r hr).2 l).2.1 u (Or.inr hu)).2

/-- The two bounded row extensions yield the original reached chord secants.
The remaining quantitative comparison is the lower bound at the prediction,
with the corresponding radius and semicircle inequalities. -/
theorem grazing_chord_secants_of_row_extensions (r : Record) {l : Fin 3} (hl : 0 < l.val)
    (hC : 0 < C) (hK : 0 < T.K (leftArm l)) (ψ : Fin 6 → Param → ℝ)
    {m V M : ℝ} (hm : 0 < m) (hV : 0 ≤ V) (hM : 0 ≤ M)
    (agrees : ∀ i ∈ ({leftArm l, rightArm l} : Finset (Fin 6)),
      EqOn (ψ i) (Canonical.Stations.phase S P (T.arms i r)) (domain T l r))
    (rows : ∀ β ∈ domain T l r, ∀ i ∈ ({leftArm l, rightArm l} : Finset (Fin 6)),
      ∃ O : Set Param, IsOpen O ∧ β ∈ O ∧
        ∀ z ∈ O, DifferentiableAt ℝ (ψ i) z ∧ DifferentiableAt ℝ (fderiv ℝ (ψ i)) z ∧
          ‖fderiv ℝ (ψ i) z‖ ≤ V * T.K i ∧
          ‖fderiv ℝ (fderiv ℝ (ψ i)) z‖ ≤ 4 * M * (T.K i)^2)
    (lower : ∀ v : Param, m * T.K (leftArm l) * ‖v‖ ≤
      ‖fderiv ℝ (fun z => (ψ (leftArm l) z, ψ (rightArm l) z))
        (T.predict (leftArm l) r).val v‖)
    (hRadius : (4 * M * max 1 (C^4)) / C ≤ m/2)
    (hArc : 2 * (V * max 1 (C^2) + m/2) / C ≤ Real.pi)
    {β γ : Param} (hβ : β ∈ domain T l r) (hγ : γ ∈ domain T l r) :
    let G := chordPair S T r (leftArm l) (rightArm l)
    (m / Real.pi * T.K (leftArm l)) * ‖β-γ‖ ≤ ‖G β - G γ‖ ∧
      ‖G β - G γ‖ ≤ 2 * (V * max 1 (C^2) + m/2) * T.K (leftArm l) * ‖β-γ‖ := by
  let a := leftArm l
  let b := rightArm l
  let φ := fun z => (ψ a z, ψ b z)
  have hPair (z : Param) (hz : z ∈ domain T l r) :=
    row_extension_pair_bounds r hl hC hK.le ψ hV hM (rows z hz)
  have hD := grazing_divisors (T := T) hl r
  have he : EqOn φ (phasePair S T r a b) (domain T l r) := by
    intro z hz
    simp only [φ, phasePair, a, b, hD.1, hD.2, div_one]
    exact Prod.ext (agrees a (by simp [a]) hz) (agrees b (by simp [b]) hz)
  let u := T.predict a r
  have hu : u.val ∈ domain T l r := ⟨u.property, Or.inr (by
    change ‖u.val-u.val‖ ≤ 1/(C*T.K a)
    rw [sub_self, norm_zero]
    positivity)⟩
  exact grazing_chord_secants_of_extension r hl he hm (by positivity) hK hC lower
    (hPair _ hu).2.2.1 (fun z hz => (hPair z hz).1) (fun z hz => (hPair z hz).2.1)
    (fun z hz => (hPair z hz).2.2.2) hRadius hArc hβ hγ

end QG.Scalar.Laboratory.PilotGrazingSecantExtension
