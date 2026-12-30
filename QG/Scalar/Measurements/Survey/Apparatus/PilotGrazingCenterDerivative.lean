import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingSecantExtension

/-! Chronological reduction of the original grazing center derivative. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ContDiff Interval InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingCenterDerivative

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow Canonical.Stations
  Canonical.StationSources QG.Scalar.Fields QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet QG.Scalar.Geometry.DifferenceProof
  PilotGrazingFlightInsertions PilotGrazingPhaseHessian PilotGrazingAmbient
  PilotGrazingDatePairs PilotGrazingSecantExtension PilotChordInverse NativePilotAdmission
open ScalarModel.Stations (Record)
open private installed_grazing_pair pulseMajorant norm_orderedWeight_le
  from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingSynthesisLabel from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private candidateLine_hasDerivAt from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingDatePairs
open private gradientRate_coordinates from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
  {T : PilotPlan w P N L C} {S : History → Tangent}

/-- The past primitive of the original real command word. -/
def wordPrimitive (h : ℝ → ℝ) (q : ℝ) : ℝ := ∫ s in Iio q, h s

/-- The exact change of order for the signed two-date insertion.
The complementary tail is minus the primitive for a zero-mass word. -/
theorem ordered_integral_eq_neg_primitive_sq {h g : ℝ → ℝ}
    (hh : Integrable h volume) (hg : Integrable g volume) (hzero : ∫ s, h s = 0) :
    Integrable (fun p : DatePair => orderedWeight h p * (∫ q in p.2..p.1, g q)) volume ∧
    (∫ p : DatePair, orderedWeight h p * (∫ q in p.2..p.1, g q)) =
      -(∫ q, (wordPrimitive h q)^2 * g q) := by
  let I : Set (DatePair × ℝ) := {p | p.1.2 < p.2 ∧ p.2 ≤ p.1.1}
  let f (p : DatePair × ℝ) := h p.1.1 * h p.1.2 * g p.2
  have hI : MeasurableSet I :=
    (measurableSet_lt measurable_fst.snd measurable_snd).inter
      (measurableSet_le measurable_snd measurable_fst.fst)
  have hf : Integrable (I.indicator f) ((volume : Measure DatePair).prod volume) := by
    rw [Measure.volume_eq_prod (α := ℝ) (β := ℝ)]
    exact ((hh.mul_prod hh).mul_prod hg).indicator hI
  have hFirst : (fun p : DatePair => orderedWeight h p * (∫ q in p.2..p.1, g q)) =
      (fun p => ∫ q : ℝ, I.indicator f (p,q)) := by
    funext p
    by_cases hp : p.2 < p.1
    · rw [orderedWeight, ite_eq_left hp, intervalIntegral.integral_of_le hp.le]
      have he : (fun q => I.indicator f (p,q)) =
          (Ioc p.2 p.1).indicator (fun q => (h p.1 * h p.2) * g q) := by
        funext q
        rfl
      rw [he, integral_indicator measurableSet_Ioc, integral_const_mul]
    · rw [orderedWeight, ite_eq_right hp, zero_mul]
      have he : (fun q => I.indicator f (p,q)) = 0 := by
        funext q
        apply indicator_of_notMem
        exact fun hq => hp (hq.1.trans_le hq.2)
      rw [he]
      simp
  refine ⟨by rw [hFirst]; exact hf.integral_prod_left, ?_⟩
  calc
    _ = ∫ p : DatePair, ∫ q : ℝ, I.indicator f (p,q) := by rw [hFirst]
    _ = ∫ q : ℝ, ∫ p : DatePair, I.indicator f (p,q) := integral_integral_swap hf
    _ = _ := by
      rw [← integral_neg]
      apply integral_congr_ae
      filter_upwards with q
      have he : (fun p => I.indicator f (p,q)) =
          (Ici q ×ˢ Iio q).indicator (fun p : DatePair => h p.1 * h p.2 * g q) := by
        funext p
        have hm : (p,q) ∈ I ↔ p ∈ Ici q ×ˢ Iio q := and_comm
        by_cases hp : p ∈ Ici q ×ˢ Iio q
        · rw [indicator_of_mem (hm.mpr hp), indicator_of_mem hp]
        · rw [indicator_of_notMem (hm.not.mpr hp), indicator_of_notMem hp]
      have hTail : (∫ t in Ici q, h t) = -wordPrimitive h q := by
        have hsum := integral_add_compl (s := Iio q) measurableSet_Iio hh
        rw [compl_Iio, hzero] at hsum
        dsimp only [wordPrimitive]
        linarith
      rw [he, integral_indicator (measurableSet_Ici.prod measurableSet_Iio), integral_mul_const,
        Measure.volume_eq_prod (α := ℝ) (β := ℝ), setIntegral_prod_mul, hTail]
      simp only [wordPrimitive]
      ring

private theorem grazing_bump_integrable (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) : Integrable u volume := by
  obtain ⟨_, hu, _, _, _⟩ := installed_grazing_pair i r site
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [site] at hWindow
  rcases hWindow with ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩
  exact (hu 0).continuous.integrable_of_hasCompactSupport
    ((isCompact_closedBall 0 (C / N)).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans Metric.ball_subset_closedBall))

/-- Both translates of the actual grazing bump have unit mass.
The signed word has zero mass and its primitive has absolute value at most one. -/
theorem grazing_word_primitive (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) :
    (∫ t, (T.arms i r).h t) = 0 ∧ ∀ q, |wordPrimitive (T.arms i r).h q| ≤ 1 := by
  obtain ⟨_, _, hpos, hunit, heq⟩ := installed_grazing_pair i r site
  have hu := grazing_bump_integrable i r site
  have hInt (d : ℝ) : Integrable (fun t => u (t-d)) volume := hu.comp_sub_right d
  have hMass (d : ℝ) : (∫ t, u (t-d)) = 1 := (integral_sub_right_eq_self u d).trans hunit
  refine ⟨?_, fun q => ?_⟩
  · rw [heq]
    change (∫ t, (fun t => u (t-date false)) t - (fun t => u (t-date true)) t) = 0
    rw [integral_sub (hInt _) (hInt _), hMass, hMass, sub_self]
  · have hBounds (d : ℝ) : (∫ t in Iio q, u (t-d)) ∈ Icc (0:ℝ) 1 :=
      ⟨setIntegral_nonneg measurableSet_Iio (fun t _ => hpos _),
        (setIntegral_le_integral (s := Iio q) (hInt _) (Eventually.of_forall fun t => hpos _)).trans_eq
          (hMass _)⟩
    rw [wordPrimitive, heq]
    change |∫ t in Iio q, (fun t => u (t-date false)) t - (fun t => u (t-date true)) t| ≤ 1
    rw [integral_sub (hInt _).integrableOn (hInt _).integrableOn, abs_le]
    exact ⟨by linarith [(hBounds (date false)).1, (hBounds (date true)).2],
      by linarith [(hBounds (date false)).2, (hBounds (date true)).1]⟩

/-- A uniform error on the powered ordered pairs is paid by the squared
mass of the original signed pulse after the chronological reduction. -/
theorem ordered_integral_error {h g : ℝ → ℝ} {d : DatePair → ℝ} {ε : ℝ}
    (hh : Integrable h volume) (hg : Integrable g volume) (hzero : ∫ s, h s = 0)
    (hε : 0 ≤ ε) (hd : Integrable (fun p => orderedWeight h p * d p) volume)
    (bound : ∀ p, orderedWeight h p ≠ 0 → ‖d p - ∫ q in p.2..p.1, g q‖ ≤ ε) :
    ‖(∫ p, orderedWeight h p * d p) - (-(∫ q, (wordPrimitive h q)^2 * g q))‖ ≤
      ε * (∫ t, ‖h t‖)^2 := by
  obtain ⟨ha, he⟩ := ordered_integral_eq_neg_primitive_sq hh hg hzero
  rw [← he, ← integral_sub hd ha]
  let G (p : DatePair) := ε * (‖h p.1‖ * ‖h p.2‖)
  have hG : Integrable G volume := (hh.norm.mul_prod hh.norm).const_mul ε
  have hbound (p : DatePair) :
      ‖orderedWeight h p * d p - orderedWeight h p * (∫ q in p.2..p.1, g q)‖ ≤ G p := by
    by_cases hp : orderedWeight h p = 0
    · simp only [hp, zero_mul, sub_self, norm_zero]
      dsimp [G]
      positivity
    · rw [← mul_sub, norm_mul]
      exact mul_le_mul (norm_orderedWeight_le h p) (bound p hp) (norm_nonneg _)
        (mul_nonneg (norm_nonneg _) (norm_nonneg _)) |>.trans_eq (mul_comm _ _)
  calc
    _ ≤ ∫ p : DatePair, ‖orderedWeight h p * d p -
        orderedWeight h p * (∫ q in p.2..p.1, g q)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ p, G p := integral_mono_of_nonneg (Eventually.of_forall fun p => norm_nonneg _)
      hG (Eventually.of_forall hbound)
    _ = _ := by
      rw [show (fun p => G p) = fun p : DatePair => ε * (‖h p.1‖ * ‖h p.2‖) from rfl,
        integral_const_mul, Measure.volume_eq_prod (α := ℝ) (β := ℝ),
        integral_prod_mul (fun t => ‖h t‖) (fun t => ‖h t‖), pow_two]

/-- For the original ordered weight, evaluating the ambient derivative in a
fixed direction commutes with the date integral. -/
theorem ordered_phase_fderiv_apply {h : ℝ → ℝ} (hh : Integrable h volume)
    {Q : Param → DatePair → ℝ} {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {M₀ M₁ : ℝ} (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁) (a : Param)
    (meas : ∀ z ∈ O, Measurable (fun p => orderedWeight h p * Q z p))
    (diff : ∀ p z, z ∈ O → DifferentiableAt ℝ (fun x => Q x p) z)
    (bounds : ∀ p z, z ∈ O → orderedWeight h p ≠ 0 →
      ‖Q z p‖ ≤ M₀ ∧ ‖fderiv ℝ (fun x => Q x p) z‖ ≤ M₁) :
    let d (p : DatePair) := orderedWeight h p * (fderiv ℝ (fun x => Q x p) β a)
    Integrable d volume ∧
      fderiv ℝ (fun z => ∫ p, orderedWeight h p * Q z p) β a = ∫ p, d p := by
  let Wt := orderedWeight h
  let B := pulseMajorant h
  let F (z : Param) (p : DatePair) := Wt p * Q z p
  let D (z : Param) (p : DatePair) := Wt p • fderiv ℝ (fun x => Q x p) z
  have hj (p : DatePair) (z : Param) (hz : z ∈ O) :
      HasFDerivAt (fun z => F z p) (D z p) z :=
    (diff p z hz).hasFDerivAt.const_smul (Wt p)
  have hm (z : Param) (hz : z ∈ O) : Measurable (D z) := by
    have H := measurable_candidate_fderiv hO hz meas (fun p => (hj p z hz).differentiableAt)
    convert H using 1
    exact funext fun p => (hj p z hz).fderiv.symm
  have hB : Integrable B volume := hh.norm.mul_prod hh.norm
  have hscaled {G : Type} [SeminormedAddCommGroup G] [NormedSpace ℝ G]
      {m : ℝ} (hm : 0 ≤ m) (p : DatePair) {v : G} (hv : Wt p ≠ 0 → ‖v‖ ≤ m) :
      ‖Wt p • v‖ ≤ m * B p := by
    by_cases hp : Wt p = 0
    · rw [hp, zero_smul, norm_zero]
      exact mul_nonneg hm (by dsimp [B, pulseMajorant]; positivity)
    · rw [norm_smul, mul_comm m]
      exact mul_le_mul (norm_orderedWeight_le h p) (hv hp) (norm_nonneg _) (by
        dsimp [B, pulseMajorant]
        positivity)
  have h₀ (p : DatePair) (z : Param) (hz : z ∈ O) : ‖F z p‖ ≤ M₀ * B p :=
    hscaled hM₀ p (fun hp => (bounds p z hz hp).1)
  have h₁ (p : DatePair) (z : Param) (hz : z ∈ O) : ‖D z p‖ ≤ M₁ * B p :=
    hscaled hM₁ p (fun hp => (bounds p z hz hp).2)
  have hD : Integrable (D β) volume := (hB.const_mul _).mono' (hm β hβ).aestronglyMeasurable
    (Eventually.of_forall fun p => h₁ p β hβ)
  have hF : Integrable (F β) volume := (hB.const_mul _).mono' (meas β hβ).aestronglyMeasurable
    (Eventually.of_forall fun p => h₀ p β hβ)
  have hNear : ∀ᶠ z in 𝓝 β, z ∈ O := hO.mem_nhds hβ
  have h := hasFDerivAt_integral_of_dominated_of_fderiv_le (hO.mem_nhds hβ)
    (hNear.mono fun z hz => (meas z hz).aestronglyMeasurable)
    hF (hm β hβ).aestronglyMeasurable
    (Eventually.of_forall h₁) (hB.const_mul M₁) (Eventually.of_forall hj)
  exact ⟨(ContinuousLinearMap.apply ℝ ℝ a).integrable_comp hD,
    by rw [h.fderiv, ContinuousLinearMap.integral_apply hD]; rfl⟩

/-- The energy pairing in the tested insertion uses half of the physical
skew against the differentiated Hamiltonian velocity, with its exact sign. -/
def testedRate (F : EinsteinFlow c) (Y a v w : Amp) : ℝ :=
  -(c.hbar⁻¹ * (pairAmp (gradientRate F Y a v) w).re)

theorem testedRate_eq_half_symplectic (F : EinsteinFlow c) (Y a v w : Amp) :
    testedRate F Y a v w =
      (1 / 2 : ℝ) * (2 * (pairAmp (toAmp c w)
        (toAmp c (vectorField (gradientRate F Y a v)))).im) := by
  rw [toAmp_pair_vectorField_im]
  unfold testedRate
  ring

/-- The derivative at the original frozen prediction is the actual
earlier-bank forward and later-bank backward tested insertion. -/
theorem seedFlightSkew_center_fderiv (F : EinsteinFlow c) {d A δ D : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Ioo (-D) D)
    {O : Set Param} (hO : IsOpen O) (hpos : ∀ β ∈ O, 0 < β.1)
    (hβ : (T.predict i r).val ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    {a : Param} (Y : SolvedDirection F (fun β => energyData c (seedLabel c χ β)) O D a)
    {q : DatePair} (hpow : orderedWeight (T.arms i r).h q ≠ 0) :
    let β := (T.predict i r).val
    let z := energyData c (seedLabel c χ β)
    let sides := grazing_powered_dates_of_weight i r site hpow
    let zₛ := grazingSynthesisLabel (E sides.2.2.choose) (T.K i)
      ((E sides.2.2.choose).coefficients q.2)
    let zₜ := grazingSynthesisLabel (E sides.2.1.choose) (T.K i)
      ((E sides.2.1.choose).coefficients q.1)
    fderiv ℝ (fun β => seedFlightSkew F i r site β q) β a =
      ∫ t in q.2..q.1, testedRate F (F.flow z t) (Y.value (β,t))
        (energyFlight F z q.2 t (energyData c zₛ))
        (energyFlight F z q.1 t (energyData c zₜ)) := by
  intro β z sides zₛ zₜ
  have hd := seedFlightSkew_smooth_on F W hδ hD₀ hD i r site dates hO hpos hx cx q
  have hDiff := (hd.differentiableOn (by simp) β hβ).differentiableAt (hO.mem_nhds hβ)
  have hread : EqOn (fun β => seedFlightSkew F i r site β q) (fun β =>
      endpointRead c zₜ (coordinates 0 (energyFlight F (energyData c (seedLabel c χ β))
        q.2 q.1 (energyData c zₛ)))) O := by
    intro β _
    simp only [seedFlightSkew, dite_eq_left hpow]
    rfl
  have hfirst := registered_first_tested F W hδ hD
    (abs_lt.mpr (dates _ sides.2.2.choose_spec)) (abs_lt.mpr (dates _ sides.2.1.choose_spec))
    hO hβ a zₜ hx (CarrierLabels.smoothLabels c zₛ) cx
    (Yₐ := fun t => Y.value (β,t))
    (fun t ht => ⟨Y.smooth _ ⟨hβ, ht⟩, Y.derivative β hβ t ht⟩)
    (fun m => (Y.joint m).continuousOn.comp (f := fun t => (β,t))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ ht => ⟨hβ,ht⟩)) hread
  exact (hDiff.hasFDerivAt.comp_hasDerivAt_of_eq 0 (candidateLine_hasDerivAt β a) (by simp)).unique
    hfirst

private theorem gradientRate_sub_ae (F : EinsteinFlow c) {Y a v w : Amp}
    (hY : inBall F.gradient.radius Y) (hv : X 2 v) (hw : X 2 w) :
    gradientRate F Y a (v-w) =ᵐ[volume] gradientRate F Y a v - gradientRate F Y a w := by
  have hX (w : Amp) : X 2 (gradientRate F Y a w) := F.gradient.jet_X _ _
  apply SmallBranch.ae_eq_of_coordinates_eq (hX _) (x_sub (hX _) (hX _))
  rw [coordinates_sub (hX _) (hX _), gradientRate_coordinates F hY,
    gradientRate_coordinates F hY, gradientRate_coordinates F hY, coordinates_sub hv hw, map_sub]

/-- Replacing each tested bank by one common signed orbit incurs the
two bilinear errors in the same order-zero energy norm. -/
theorem testedRate_diagonal_error (F : EinsteinFlow c) {Y a v w z : Amp} {B : ℝ}
    (hY : inBall F.gradient.radius Y)
    (hv : SmoothEnergy v) (hw : SmoothEnergy w) (hz : SmoothEnergy z)
    (price : ∀ f, SmoothEnergy f → normAmp (gradientRate F Y a f) ≤ B * normAmp f) :
    ‖testedRate F Y a v w - testedRate F Y a z z‖ ≤
      c.hbar⁻¹ * B * (normAmp (v-z) * normAmp w + normAmp z * normAmp (w-z)) := by
  let G (f : Amp) := gradientRate F Y a f
  have hG (f : Amp) : Amplitude (G f) :=
    (amplitude_norm_of_order (lower_X (by decide : 0 ≤ 2) (F.gradient.jet_X Y ![a,f])).1).1
  have hAv := (amplitude_norm_of_order (hv 0)).1
  have hAw := (amplitude_norm_of_order (hw 0)).1
  have hAz := (amplitude_norm_of_order (hz 0)).1
  have hwz := amplitude_sub hAw hAz
  have hpair : (pairAmp (G v) w).re - (pairAmp (G z) z).re =
      (pairAmp (G (v-z)) w).re + (pairAmp (G z) (w-z)).re := by
    rw [realFrame_pair_congr (gradientRate_sub_ae F hY (hv 2) (hz 2)) EventuallyEq.rfl,
      pair_sub_left (hG v) (hG z) hAw, pair_re_swap (G z) (w-z),
      pair_sub_left hAw hAz (hG z)]
    simp only [Complex.sub_re, pair_re_swap w (G z), pair_re_swap z (G z)]
    ring
  have hℏ := inv_nonneg.mpr c.quantum.le
  have hA (f g : Amp) (hf : Amplitude f) (hg : Amplitude g) :
      |(pairAmp f g).re| ≤ normAmp f * normAmp g :=
    (Complex.abs_re_le_norm _).trans (pair_bound hf hg)
  change ‖-(c.hbar⁻¹ * (pairAmp (G v) w).re) - -(c.hbar⁻¹ * (pairAmp (G z) z).re)‖ ≤ _
  rw [show -(c.hbar⁻¹ * (pairAmp (G v) w).re) - -(c.hbar⁻¹ * (pairAmp (G z) z).re) =
    -(c.hbar⁻¹ * ((pairAmp (G v) w).re - (pairAmp (G z) z).re)) by ring,
    Real.norm_eq_abs, abs_neg, abs_mul, abs_of_nonneg hℏ, hpair]
  calc
    _ ≤ c.hbar⁻¹ * (|(pairAmp (G (v-z)) w).re| + |(pairAmp (G z) (w-z)).re|) :=
      mul_le_mul_of_nonneg_left (abs_add_le _ _) hℏ
    _ ≤ c.hbar⁻¹ * (((B * normAmp (v-z)) * normAmp w) +
        ((B * normAmp z) * normAmp (w-z))) := by
      apply mul_le_mul_of_nonneg_left _ hℏ
      exact add_le_add
        ((hA _ _ (hG _) hAw).trans (mul_le_mul_of_nonneg_right
          (price _ (fun m => x_sub (hv m) (hz m))) (Real.sqrt_nonneg _)))
        ((hA _ _ (hG _) hwz).trans (mul_le_mul_of_nonneg_right
          (price _ hz) (Real.sqrt_nonneg _)))
    _ = _ := by ring

/-- Signed propagation transports the installed band's endpoint error
against the same orbit started at time zero. -/
theorem energyFlight_error_from_endpoint (F : EinsteinFlow c) {d A δ D s q : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 ≤ D) (hD : 4 * D < F.time / δ)
    {z v w : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ u, |u| ≤ D → xNorm 6 (F.flow z u) ≤ δ)
    (hs : |s| ≤ D) (hq : |q| ≤ D) (hv : SmoothEnergy v) (hw : SmoothEnergy w) :
    normAmp (energyFlight F z s q v - energyFlight F z 0 q w) ≤
      A * normAmp (v - energyFlight F z 0 s w) := by
  let u := energyFlight F z 0 s w
  have h₀ : |(0:ℝ)| ≤ D := by simpa only [abs_zero] using hD₀
  have hu : SmoothEnergy u := W.kernel_smooth hδ hz hb hD hg h₀ hs hw
  have ht : |q-s| < F.time / δ := by linarith [abs_sub q s]
  have hS := W.at_date hδ hz hb hD hg hs
  have he := W.triangle hδ hz hb hD hg h₀ hs hq hw
  have hl := hS.linear (t := q-s) ht hu hv (-1)
  have heq : energyFlight F z s q (v-u) =ᵐ[volume]
      energyFlight F z s q v - energyFlight F z 0 q w := by
    have hl' : energyFlight F z s q (v-u) =ᵐ[volume]
        energyFlight F z s q v - energyFlight F z s q u := by
      simpa only [energyFlight, neg_smul, one_smul, neg_add_eq_sub] using hl
    exact hl'.trans (EventuallyEq.rfl.sub he.symm)
  rw [← normCongr heq]
  exact hS.bound _ (fun m => x_sub (hv m) (hu m)) _ ht.le

/-- The original tested integrand is continuous in the intermediate date
with the base candidate and both endpoint labels fixed. -/
theorem registered_testedRate_continuousOn (F : EinsteinFlow c) {d A δ D s t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hs : |s| ≤ D) (ht : |t| ≤ D)
    {Z : Param → Amp} {O : Set Param} {β : Param} (hβ : β ∈ O)
    (hx : F.KernelDomain Z O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun q : Param × ℝ => coordinates m (F.flow (Z q.1) q.2))
      (O ×ˢ Ioo (-D) D))
    {a : Param} (Y : SolvedDirection F Z O D a) {v w : Amp}
    (hv : SmoothEnergy v) (hw : SmoothEnergy w) :
    ContinuousOn (fun q => testedRate F (F.flow (Z β) q) (Y.value (β,q))
      (energyFlight F (Z β) s q v) (energyFlight F (Z β) t q w)) (Ioo (-D) D) := by
  obtain ⟨hZ, hb, hslab⟩ := hx β hβ
  let J := Ioo (-D) D
  have hy (q : ℝ) (hq : q ∈ J) : inBall F.gradient.radius (F.flow (Z β) q) := by
    have hqD := abs_lt.mpr hq
    have hTime : |q| ≤ F.time / δ := by linarith [abs_nonneg q]
    have h := ((W.interval hδ hZ hb).solved.2 q (abs_le.mp hTime)).1
    exact ⟨h.1, h.2.trans_le F.subset⟩
  have base := (cx 2).continuousOn.comp (f := fun q => (β,q))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hβ,hq⟩)
  have tangent := (Y.joint 2).continuousOn.comp (f := fun q => (β,q))
    (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hβ,hq⟩)
  have cv (m : ℕ) (s : ℝ) (hs : |s| ≤ D) (u : Amp) (hu : SmoothEnergy u) :
      ContinuousOn (coordinates m ∘ fun q => energyFlight F (Z β) s q u) J := by
    intro q hq
    have H := W.kernel_target_derivative hδ hZ hb hD hslab hs (abs_lt.mpr hq).le hu m
    exact H.continuousAt.continuousWithinAt
  exact (tested_first_integrand_contDiffOn F hy
      (fun q hq => W.kernel_smooth hδ hZ hb hD hslab ht (abs_lt.mpr hq).le hw 0)
      (contDiffOn_zero.mpr base) (contDiffOn_zero.mpr tangent)
      (contDiffOn_zero.mpr (cv 2 s hs v hv)) (contDiffOn_zero.mpr (cv 0 t ht w hw))).continuousOn

/-- On the signed chart, the tested integral differs from its diagonal
orbit by the propagated order-zero residuals of the actual two endpoints. -/
theorem registered_tested_integral_error (F : EinsteinFlow c) {d A δ D s t B ε M U : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (hs : |s| < D) (ht : |t| < D) (hst : s ≤ t)
    (hB : 0 ≤ B) (hε : 0 ≤ ε)
    {Z : Param → Amp} {O : Set Param} {β : Param} (hβ : β ∈ O)
    (hx : F.KernelDomain Z O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun q : Param × ℝ => coordinates m (F.flow (Z q.1) q.2))
      (O ×ˢ Ioo (-D) D))
    {a : Param} (Y : SolvedDirection F Z O D a) {v w f : Amp}
    (hv : SmoothEnergy v) (hw : SmoothEnergy w) (hf : SmoothEnergy f)
    (hM : normAmp w ≤ M) (hU : normAmp f ≤ U)
    (he₀ : normAmp (v - energyFlight F (Z β) 0 s f) ≤ ε)
    (he₁ : normAmp (w - energyFlight F (Z β) 0 t f) ≤ ε)
    (price : ∀ q ∈ Icc s t, ∀ f, SmoothEnergy f →
      normAmp (gradientRate F (F.flow (Z β) q) (Y.value (β,q)) f) ≤ B * normAmp f) :
    let z := Z β
    let diag (q : ℝ) := energyFlight F z 0 q f
    ‖(∫ q in s..t, testedRate F (F.flow z q) (Y.value (β,q))
        (energyFlight F z s q v) (energyFlight F z t q w)) -
      (∫ q in s..t, testedRate F (F.flow z q) (Y.value (β,q)) (diag q) (diag q))‖ ≤
      (c.hbar⁻¹ * B * ((A * ε) * (A * M) + (A * U) * (A * ε))) * (t-s) := by
  intro z diag
  let f₀ (q : ℝ) := testedRate F (F.flow z q) (Y.value (β,q))
      (energyFlight F z s q v) (energyFlight F z t q w)
  let f₁ (q : ℝ) := testedRate F (F.flow z q) (Y.value (β,q)) (diag q) (diag q)
  have hs₀ : |(0:ℝ)| ≤ D := by simpa only [abs_zero] using hD₀.le
  have hseg : uIcc s t ⊆ Ioo (-D) D := ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht)
  have hi₀ : IntervalIntegrable f₀ volume s t := ContinuousOn.intervalIntegrable
    ((registered_testedRate_continuousOn F W hδ hD hs.le ht.le hβ hx cx Y hv hw).mono hseg)
  have hi₁ : IntervalIntegrable f₁ volume s t := ContinuousOn.intervalIntegrable
    ((registered_testedRate_continuousOn F W hδ hD hs₀ hs₀ hβ hx cx Y hf hf).mono hseg)
  change ‖(∫ q in s..t, f₀ q) - ∫ q in s..t, f₁ q‖ ≤ _
  rw [← intervalIntegral.integral_sub hi₀ hi₁, ← abs_of_nonneg (sub_nonneg.mpr hst)]
  apply intervalIntegral.norm_integral_le_of_norm_le_const
  intro q hq
  have hqd := (abs_lt.mpr (hseg (uIoc_subset_uIcc hq))).le
  rw [uIoc_of_le hst] at hq
  have hqJ := Ioc_subset_Icc_self hq
  obtain ⟨hz, hb, hg⟩ := hx β hβ
  have hqt : |q| ≤ F.time / δ := by linarith [abs_nonneg q]
  have hy := ((W.interval hδ hz hb).solved.2 q (abs_le.mp hqt)).1
  have hA := zero_le_one.trans W.bound
  have hfk (r : ℝ) (hr : |r| ≤ D) (g : Amp) (hg' : SmoothEnergy g) :=
    W.kernel_smooth hδ hz hb hD hg hr hqd hg'
  have hn (r : ℝ) (hr : |r| ≤ D) (g : Amp) (hg' : SmoothEnergy g) :=
    (W.at_date hδ hz hb hD hg hr).bound g hg' (q-r) (by
      linarith [abs_sub q r, abs_nonneg q])
  have hE (r : ℝ) (hr : |r| ≤ D) (g : Amp) (hg' : SmoothEnergy g)
      (he : normAmp (g - energyFlight F z 0 r f) ≤ ε) :
      normAmp (energyFlight F z r q g - diag q) ≤ A * ε :=
    (energyFlight_error_from_endpoint F W hδ hD₀.le hD hz hb hg hr hqd hg' hf).trans
      (mul_le_mul_of_nonneg_left he hA)
  apply (testedRate_diagonal_error F ⟨hy.1, hy.2.trans_le F.subset⟩
    (hfk s hs.le v hv) (hfk t ht.le w hw) (hfk 0 hs₀ f hf) (price q hqJ)).trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (inv_nonneg.mpr c.quantum.le) hB)
  apply add_le_add
  · exact mul_le_mul (hE s hs.le v hv he₀)
      ((hn t ht.le w hw).trans (mul_le_mul_of_nonneg_left hM hA))
      (Real.sqrt_nonneg _) (mul_nonneg hA hε)
  · exact mul_le_mul ((hn 0 hs₀ f hf).trans (mul_le_mul_of_nonneg_left hU hA))
      (hE t ht.le w hw he₁) (Real.sqrt_nonneg _) (mul_nonneg hA ((Real.sqrt_nonneg _).trans hU))

/-- At the actual prediction the original grazing row reduces to a single
chronological integral with the squared primitive. The two tested bank
residuals are paid by the same signed order-zero energy transport. -/
theorem seedFlightPhase_center_chronological (F : EinsteinFlow c)
    {d A δ D B ε M U M₀ M₁ s₀ t₀ : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    (hB : 0 ≤ B) (hε : 0 ≤ ε) (hM : 0 ≤ M) (hU : 0 ≤ U) (hM₀ : 0 ≤ M₀) (hM₁ : 0 ≤ M₁)
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    (dates : ∀ side, bumpDates u (date side) ⊆ Icc s₀ t₀)
    (slab : Icc s₀ t₀ ⊆ Icc 0 P.time ∩ Ioo (-D) D)
    (paired : pairedFlight S T i r)
    (predicted : ∀ f, Amplitude f → ContinuousOn
      (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct f)) (Icc 0 P.time))
    {O : Set Param} (hO : IsOpen O) (hpos : ∀ β ∈ O, 0 < β.1)
    (hβ : (T.predict i r).val ∈ O)
    (hx : F.KernelDomain (fun β => energyData c (seedLabel c χ β)) O δ D)
    (cx : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (seedLabel c χ q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (bounds : ∀ q z, z ∈ O → orderedWeight (T.arms i r).h q ≠ 0 →
      let Q := fun β => seedFlightSkew F i r site β q
      ‖Q z‖ ≤ M₀ ∧ ‖fderiv ℝ Q z‖ ≤ M₁)
    {a : Param} (Y : SolvedDirection F (fun β => energyData c (seedLabel c χ β)) O D a)
    {f : Amp} (hf : SmoothEnergy f) (hUf : normAmp f ≤ U)
    (banks : ∀ side t, t ∈ bumpDates u (date side) →
      let v := energyData c (grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t))
      let z := energyData c (seedLabel c χ (T.predict i r).val)
      normAmp v ≤ M ∧ normAmp (v - energyFlight F z 0 t f) ≤ ε)
    (price : ∀ q ∈ Icc s₀ t₀, ∀ v, SmoothEnergy v →
      let β := (T.predict i r).val
      let z := energyData c (seedLabel c χ β)
      normAmp (gradientRate F (F.flow z q) (Y.value (β,q)) v) ≤ B * normAmp v) :
    let β := (T.predict i r).val
    let z := energyData c (seedLabel c χ β)
    let Z (q : ℝ) := energyFlight F z 0 q f
    let Ω (q : ℝ) := 2 * (pairAmp (toAmp c (Z q))
      (toAmp c (vectorField (gradientRate F (F.flow z q) (Y.value (β,q)) (Z q))))).im
    let h := (T.arms i r).h
    ‖fderiv ℝ (seedFlightPhase F i r site) β a -
        (-(1/2 : ℝ) * ∫ q in Icc s₀ t₀, (wordPrimitive h q)^2 * Ω q)‖ ≤
      4 * (c.hbar⁻¹ * B * ((A * ε) * (A * M) + (A * U) * (A * ε))) * P.time := by
  intro β z Z Ω h
  let Q (β : Param) (q : DatePair) := seedFlightSkew F i r site β q
  let dQ (q : DatePair) := fderiv ℝ (fun b => Q b q) β a
  let R (q : ℝ) := testedRate F (F.flow z q) (Y.value (β,q)) (Z q) (Z q)
  let g := (Icc s₀ t₀).indicator R
  let η := c.hbar⁻¹ * B * ((A * ε) * (A * M) + (A * U) * (A * ε))
  have hA := zero_le_one.trans W.bound
  have hℏ : 0 ≤ c.hbar⁻¹ := inv_nonneg.mpr c.quantum.le
  have hη : 0 ≤ η := by dsimp [η]; positivity
  have hd (side : Bool) : bumpDates u (date side) ⊆ Ioo (-D) D :=
    fun t ht => (slab (dates side ht)).2
  obtain ⟨hh, hMass⟩ := grazing_pulse_mass i r site
  have hzero := (grazing_word_primitive i r site).1
  have hm (β : Param) (hβ : β ∈ O) : Measurable (fun q => orderedWeight h q * Q β q) :=
    seedFlight_weighted_value_measurable F W hδ hD i r site hd paired predicted hβ hx
      (fun m => (cx m).continuousOn)
  have hdiff (q : DatePair) (β : Param) (hβ : β ∈ O) :
      DifferentiableAt ℝ (fun b => Q b q) β :=
    ((seedFlightSkew_smooth_on F W hδ hD₀ hD i r site hd hO hpos hx cx q).differentiableOn
      (by simp) β hβ).differentiableAt (hO.mem_nhds hβ)
  obtain ⟨hInt, hDiff⟩ := ordered_phase_fderiv_apply hh hO hβ hM₀ hM₁ a hm hdiff bounds
  have hr : ContinuousOn R (Icc s₀ t₀) := by
    have h₀ : |(0:ℝ)| ≤ D := by simpa only [abs_zero] using hD₀.le
    exact (registered_testedRate_continuousOn F W hδ hD h₀ h₀ hβ hx cx Y hf hf).mono
      (fun _ hq => (slab hq).2)
  have hg : Integrable g volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (hr.integrableOn_compact isCompact_Icc)
  have hErr (q : DatePair) (hq : orderedWeight h q ≠ 0) :
      ‖dQ q - ∫ t in q.2..q.1, g t‖ ≤ η * P.time := by
    let sides := grazing_powered_dates_of_weight i r site hq
    have he := sides.2.2.choose_spec
    have hl := sides.2.1.choose_spec
    have hqS := dates sides.2.2.choose he
    have hqT := dates sides.2.1.choose hl
    have hsub : Icc q.2 q.1 ⊆ Icc s₀ t₀ := Icc_subset_Icc hqS.1 hqT.2
    have hS := abs_lt.mpr (slab hqS).2
    have hT := abs_lt.mpr (slab hqT).2
    have hLength : q.1 - q.2 ≤ P.time := by linarith [(slab hqS).1.1, (slab hqT).1.2]
    have heM := banks _ _ he
    have hlM := banks _ _ hl
    have hEq : (∫ t in q.2..q.1, g t) = ∫ t in q.2..q.1, R t := by
      apply intervalIntegral.integral_congr
      intro t ht
      rw [uIcc_of_le sides.1.le] at ht
      exact indicator_of_mem (hsub ht) _
    rw [hEq]
    change ‖fderiv ℝ (fun b => seedFlightSkew F i r site b q) β a - _‖ ≤ _
    rw [seedFlightSkew_center_fderiv F W hδ hD₀ hD i r site hd hO hpos hβ hx cx Y hq]
    exact (registered_tested_integral_error F W hδ hD₀ hD hS hT sides.1.le hB hε hβ hx cx Y
      (CarrierLabels.smoothLabels _ _) (CarrierLabels.smoothLabels _ _) hf hlM.1 hUf
      heM.2 hlM.2 (fun q hq => price q (hsub hq))).trans
      (mul_le_mul_of_nonneg_left hLength hη)
  have hReduced := ordered_integral_error hh hg hzero (mul_nonneg hη P.future.1.le) hInt hErr
  have hChron : (∫ q, (wordPrimitive h q)^2 * g q) =
      (1/2 : ℝ) * ∫ q in Icc s₀ t₀, (wordPrimitive h q)^2 * Ω q := by
    rw [← integral_const_mul]
    have he : (fun q => (wordPrimitive h q)^2 * g q) =
        (Icc s₀ t₀).indicator (fun q => (1/2 : ℝ) * ((wordPrimitive h q)^2 * Ω q)) := by
      funext q
      by_cases hq : q ∈ Icc s₀ t₀
      · rw [show g q = R q from indicator_of_mem hq _, indicator_of_mem hq,
          show R q = (1/2 : ℝ) * Ω q from testedRate_eq_half_symplectic F _ _ _ _]
        ring
      · rw [show g q = 0 from indicator_of_notMem hq _, indicator_of_notMem hq, mul_zero]
    rw [he, integral_indicator measurableSet_Icc]
  change ‖fderiv ℝ (fun z => ∫ p, orderedWeight h p * Q z p) β a - _‖ ≤ _
  rw [hDiff]
  rw [hChron, ← neg_mul] at hReduced
  have hMass₂ : (∫ t, ‖h t‖)^2 ≤ 4 := by
    nlinarith [mul_self_le_mul_self (integral_nonneg (fun t => norm_nonneg (h t))) hMass]
  exact hReduced.trans ((mul_le_mul_of_nonneg_left hMass₂ (mul_nonneg hη P.future.1.le)).trans_eq
    (by change (η * P.time) * 4 = 4 * η * P.time; ring))

end QG.Scalar.Laboratory.PilotGrazingCenterDerivative
