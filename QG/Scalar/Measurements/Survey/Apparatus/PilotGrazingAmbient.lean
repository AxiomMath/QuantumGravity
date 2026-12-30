import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingPhaseHessian
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Geometry.Flow.JointFlowRegularity

/-! The ambient seed and the fixed-label read on the registered two-date flight. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical Topology ContDiff ComplexConjugate Interval InnerProductSpace

namespace QG.Scalar.Laboratory.PilotGrazingAmbient

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow
  Canonical.Stations Canonical.StationSources QG.Scalar.Fields QG.Scalar.Geometry
  QG.Scalar.Geometry.Dirichlet PilotGrazingFlightInsertions PilotGrazingPhaseHessian
open ScalarModel.Stations (Record)
open NativePilotAdmission
open private grazingSynthesisLabel grazingSynthesis_amplitude grazingSynthesis_energy
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointFourier
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private gradientRate_coordinates smooth_velocity from QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
open private coordinates_pair from QG.Scalar.Fields.Probes.Moments.ResponseClassical

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option synthInstance.maxSize 2048

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}

private def radialSquared (χ : Test) : Test :=
  SchwartzMap.smulLeftCLM ℝ (fun y : Space3 => ‖y‖ ^ 2) χ

/-- The exact scalar seed extends to ambient parameters with the original
profile. The two Schwartz profiles are independent of the candidate. -/
def seedLabel (c : Constants) (χ : Test) (β : Param) : Label :=
  let a := Real.sqrt (β.1 / (Real.pi * c.G))
  a • momentumPulse χ + (-β.2 * a) • momentumPulse (radialSquared χ)

theorem seedLabel_spec (c : Constants) (χ : Test) (β : Param) :
    Seed c χ β (seedLabel c χ β) := by
  refine ⟨by simp [seedLabel, momentumPulse], by simp [seedLabel, momentumPulse], ?_⟩
  intro y
  have hy : radialSquared χ y = ‖y‖ ^ 2 * χ y := by
    unfold radialSquared
    rw [SchwartzMap.smulLeftCLM_apply (by fun_prop)]
    rfl
  simp only [seedLabel, momentumPulse, Prod.smul_mk, Prod.mk_add_mk, add_apply,
    smul_apply, smul_eq_mul, hy]
  ring

/-- The seed equation specifies the entire label. -/
theorem eq_seedLabel {β : Param} {z : Label} (h : Seed c χ β z) : z = seedLabel c χ β := by
  have h' := seedLabel_spec c χ β
  apply Prod.ext
  · exact h.1.trans h'.1.symm
  · apply Prod.ext
    · exact h.2.1.trans h'.2.1.symm
    · ext y
      exact (h.2.2 y).trans (h'.2.2 y).symm

theorem prior_seed_on_box :
    EqOn P.z (seedLabel c χ) P.box := fun β hβ => eq_seedLabel (P.seed β hβ)

/-- An open seed registration gives the actual prior coordinates
to all orders throughout its positive first-parameter portion. -/
theorem prior_seed_smooth_on (O : Set Param)
    (hseed : ∀ β ∈ O, Seed c χ β (P.z β)) (hpos : ∀ β ∈ O, 0 < β.1) :
    TangentBuffer.SmoothFamily (fun β => energyData c (P.z β)) O := by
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
  refine ⟨fun β _ => CarrierLabels.smoothLabels c (P.z β), fun m => ?_⟩
  apply ((ha.smul contDiffOn_const).add
    ((contDiffOn_snd.neg.mul ha).smul contDiffOn_const) :
    ContDiffOn ℝ ∞ (fun β => a β • coordinates m u₀ + (-β.2 * a β) • coordinates m u₁) O).congr
  intro β hβ
  have hb : energyData c (P.z β) = a β • u₀ + (-β.2 * a β) • u₁ := by
    rw [eq_seedLabel (hseed β hβ)]
    funext k
    simp only [seedLabel, energyData, toEnergy, weightedAmp, amplitude_add_label, amplitude_smul_label,
      Pi.add_apply, Pi.smul_apply, smul_add, a, z₀, z₁, u₀, u₁]
    exact congrArg₂ (· + ·) (smul_comm _ _ _) (smul_comm _ _ _)
  rw [Function.comp_apply, hb, coordinates_add (x_smul _ (hu₀ m)) (x_smul _ (hu₁ m)),
    coordinates_smul _ (hu₀ m), coordinates_smul _ (hu₁ m)]
  rfl

private theorem toAmp_pair_swap_weight (c : Constants) (a g : Amp) :
    pairAmp a (toAmp c g) = pairAmp (toAmp c a) g := by
  unfold pairAmp
  apply integral_congr_ae
  filter_upwards with k
  apply Finset.sum_congr rfl
  intro i _
  simp only [toAmp, weightedAmp, Pi.smul_apply, Complex.real_smul, map_mul, Complex.conj_ofReal]
  ring

/-- The physical skew functional of a fixed later label. -/
def endpointRead (c : Constants) (z : Label) : Phase →L[ℝ] ℝ :=
  (-1 / 2 : ℝ) • ellPhase c z

theorem endpointRead_apply (z : Label) {g : Amp} (hg : X 0 g) :
    endpointRead c z (coordinates 0 g) = (pairAmp (amplitude c.hbar z) (toAmp c g)).im := by
  rw [endpointRead, smul_apply, smul_eq_mul, ellPhase_coordinates _ _ hg, ell,
    toAmp_pair_swap_weight, ← pair_conj (toAmp c g) (amplitude c.hbar z), Complex.conj_im]
  ring

/-- The fixed later label reads the physical skew through one continuous
linear functional of the order-zero energy coordinates. -/
theorem literal_skew_readout (F : EinsteinFlow c) (S : History → Tangent)
    {w : Field x} {L : ℝ} (a : Arm w L) (β : Param) (p : DatePair)
    {zₛ zₜ : Label} {A A' D D' : ℝ}
    (earlier : toAmp c (energyData c zₛ) =ᵐ[volume] a.axis p.2)
    (later : amplitude c.hbar zₜ =ᵐ[volume] a.axis p.1)
    (initial : F.TangentInterval A (energyData c (P.z β)) D)
    (restart : F.TangentInterval A' (F.flow (energyData c (P.z β)) p.2) D')
    (hst : |p.2| + |p.1 - p.2| ≤ D) (hts : |p.1 - p.2| ≤ D') (h₂s : 2 * |p.2| ≤ D')
    (matched : ∀ q ∈ ({p.2, p.1} : Set ℝ), ∀ v, AmpCore c v →
      (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume] toAmp c
        (F.tangent (energyData c (P.z β)) v q)) :
    returnedSkew S P a β p = endpointRead c zₜ
      (coordinates 0 (energyFlight F (energyData c (P.z β)) p.2 p.1 (energyData c zₛ))) := by
  let v := energyData c zₛ
  let g := energyFlight F (energyData c (P.z β)) p.2 p.1 v
  have hv := (rayDerivative_label c zₛ).core
  let R := S [(P.z β, p.1)]
  let Q := S [(P.z β, p.2)]
  have hI := boundedReal_congr Q.continuous.2 hv.2 (a.valid.2.2 p.2) earlier
  have hU := boundedReal_congr R.continuous.1
    (Q.continuous.2.choose_spec _ hv.2).1 (Q.continuous.2.choose_spec _ (a.valid.2.2 p.2)).1 hI
  have hF := relativeFlight_eq_energyFlight F S initial restart hst hts h₂s hv matched
  rw [returnedSkew_eq_relative_flight, realFrame_pair_congr later.symm (hU.symm.trans hF)]
  have hg : X 0 g := (restart.equation _ hv.1 _ hts).1 0
  exact (endpointRead_apply _ hg).symm

/-- At a powered date the original bank supplies a fixed label for both its
physical amplitude and its smooth energy representative. -/
theorem grazing_endpoint_label {w : Field x} {L C : ℝ} {N : ℕ} {T : PilotPlan w P N L C}
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E) (side : Bool)
    {t : ℝ} (ht : t ∈ bumpDates u (date side)) :
    let z := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
    amplitude c.hbar z = (T.arms i r).axis t ∧
      toAmp c (energyData c z) =ᵐ[volume] (T.arms i r).axis t := by
  have hWindow := (grazingWindow_data T i r site).1 side
  have hLiteral := (hWindow.2.2.2.2.2.1 t ht).2.2.1
  rw [hLiteral, grazingSynthesis_amplitude]
  exact ⟨rfl, energy_toAmp_ae _ _⟩

/-- The two carrier moments are on the very label used in the literal
readout, for either powered side of the original window. -/
theorem grazing_endpoint_label_moments
    {w : Field x} {L C : ℝ} {N : ℕ} {T : PilotPlan w P N L C}
    (hL : 0 < L) (i : Fin 6) (r : Record)
    {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}
    (site : T.sites i r = .grazing y p u date E) (side : Bool)
    {t M R V : ℝ} (ht : t ∈ bumpDates u (date side))
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (high : GrazingTensorHigh (E side) (T.K i) M)
    (infrared : GrazingTensorInfrared (E side) (T.K i) R)
    (coeff : ‖grazingQuadratureVector ((E side).coefficients t)‖ ≤ V) :
    let z := grazingSynthesisLabel (E side) (T.K i) ((E side).coefficients t)
    let J := 2 * ‖(Real.sqrt 2 : ℂ)⁻¹‖ * Real.sqrt c.hbar
    SmoothEnergy (energyData c z) ∧
      normAmp (energyData c z) ≤ J * (M + 1) * V * Real.sqrt (T.K i) ∧
      xNorm 1 (energyData c z) ≤ J * (M^2 + M) * V * (T.K i * Real.sqrt (T.K i)) := by
  dsimp only
  have h := grazing_powered_endpoint_energy hL i r site side ht hM hR high infrared coeff
  dsimp only at h
  rw [grazingSynthesis_energy] at h
  exact ⟨h.1.1, h.2.2⟩

/-- The actual linearization of a regular singleton supplies the matching
at all powered dates for every candidate of an ambient neighborhood. -/
theorem ambient_singleton_matches (F : EinsteinFlow c) :
    ∃ d > 0, ∃ τ > 0, ∀ (S : History → Tangent) (O : Set Param),
      e.flow = F.flow → e.small ≤ d → e.time ≤ τ → Canonical.Linearizes e S →
      (∀ β ∈ O, Canonical.Regular e [(P.z β, P.time)]) →
      ∀ β ∈ O, ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
        (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume]
          toAmp c (F.tangent (energyData c (P.z β)) v q) := by
  obtain ⟨d, hd, _, τ, hτ, _, A, hA, h⟩ := matchedEinstein_singleton_direct F
  refine ⟨d, hd, τ, hτ, ?_⟩
  intro S O hF hsmall htime hS hreg β hβ q hq v hv
  obtain ⟨R, hR, _⟩ := h e hF hsmall htime S hS (hreg β hβ)
  exact (hR q (by rwa [uIcc_of_le P.future.1.le])).2.2 v hv

/-- On a registered ambient chart, the literal grazing skew at each powered
pair is smooth in the candidate. The lab commands and dates are fixed. -/
theorem grazing_skew_smooth_on (F : EinsteinFlow c) (S : History → Tangent)
    {w : Field x} {L C : ℝ} {N : ℕ} {T : PilotPlan w P N L C}
    (i : Fin 6) (r : Record) {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
    {E : Bool → BumpFrame w} (site : T.sites i r = .grazing y p u date E)
    {d A δ D : ℝ} (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d)
    (hD₀ : 0 < D) (hD : 4 * D < F.time / δ)
    {O : Set Param} (hO : IsOpen O) (hseed : ∀ β ∈ O, Seed c χ β (P.z β))
    (hpos : ∀ β ∈ O, 0 < β.1)
    (hsize : F.KernelDomain (fun β => energyData c (P.z β)) O δ D)
    (hbase : ∀ m, ContDiffOn ℝ 1
      (fun q : Param × ℝ => coordinates m (F.flow (energyData c (P.z q.1)) q.2))
      (O ×ˢ Ioo (-D) D))
    (matched : ∀ β ∈ O, ∀ q ∈ Icc 0 P.time, ∀ v, AmpCore c v →
      (S [(P.z β, q)]).direct (toAmp c v) =ᵐ[volume] toAmp c
        (F.tangent (energyData c (P.z β)) v q))
    {times : DatePair} (hs : times.2 ∈ Ioo (-D) D) (ht : times.1 ∈ Ioo (-D) D)
    (hpow : orderedWeight (T.arms i r).h times ≠ 0) :
    ContDiffOn ℝ ∞ (fun β => returnedSkew S P (T.arms i r) β times) O := by
  obtain ⟨horder, ⟨sideT, hpoweredT⟩, ⟨sideS, hpoweredS⟩⟩ :=
    grazing_powered_dates_of_weight i r site hpow
  let zₛ := grazingSynthesisLabel (E sideS) (T.K i) ((E sideS).coefficients times.2)
  let zₜ := grazingSynthesisLabel (E sideT) (T.K i) ((E sideT).coefficients times.1)
  let z (β : Param) := energyData c (P.z β)
  let g (β : Param) := energyFlight F (z β) times.2 times.1 (energyData c zₛ)
  have hlS := (grazing_endpoint_label i r site sideS hpoweredS).2
  have hlT := (grazing_endpoint_label i r site sideT hpoweredT).1
  have hdates := (pilotGrazing_poweredDates site).2
  have hs' : |times.2| < D := abs_lt.mpr hs
  have ht' : |times.1| < D := abs_lt.mpr ht
  have hdist := abs_sub times.1 times.2
  have hfun : ContDiffOn ℝ ∞ (fun β => coordinates 0 (g β)) O := by
    have hk := W.kernel_smooth_family_on hδ hD₀ hD hO hsize
      (prior_seed_smooth_on O hseed hpos) (v := fun _ => energyData c zₛ)
      ⟨fun _ _ => CarrierLabels.smoothLabels _ _, fun _ => contDiffOn_const⟩ hbase 0
    exact hk.comp (f := fun β => (β, times.2, times.1))
      (contDiffOn_id.prodMk contDiffOn_const) (fun β hβ => ⟨hβ, hs, ht⟩)
  apply ((endpointRead c zₜ).contDiff.comp_contDiffOn hfun).congr
  intro β hβ
  obtain ⟨hSmooth, hEntrance, hSlab⟩ := hsize β hβ
  exact literal_skew_readout F S (T.arms i r) β times hlS (Eventually.of_forall (congrFun hlT))
    (W.interval hδ hSmooth hEntrance) (W.at_date hδ hSmooth hEntrance hD hSlab hs'.le)
    (by linarith) (by linarith) (by linarith) (fun q hq v hv => by
      simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl
      · exact matched β hβ _ (Ioo_subset_Icc_self (hdates _ hpoweredS)) v hv
      · exact matched β hβ _ (Ioo_subset_Icc_self (hdates _ hpoweredT)) v hv)

/-- The exact candidate-direction derivative after reading the original
relative flight with the fixed later label. The eventual equality is
the ambient matching supplied by `literal_skew_readout`. -/
theorem literal_skew_first_insertion (F : EinsteinFlow c) {d A δ D ρ s t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hρ : 0 < ρ) (hs : |s| < D) (ht : |t| < D)
    {z : ℝ → Amp} {v : Amp} {a : ℝ → Amp} (test : Label) {skew : ℝ → ℝ}
    (hx : F.KernelDomain z (Ioo (-ρ) ρ) δ D) (hv : SmoothEnergy v)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D))
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (a q) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.flow (z h) q)) (coordinates m (a q)) 0)
    (readout : skew =ᶠ[𝓝 0] fun h =>
      endpointRead c test (coordinates 0 (energyFlight F (z h) s t v))) :
    let vₛ (q : ℝ) := energyFlight F (z 0) s q v
    let Iₐ (q : ℝ) := vectorField (gradientRate F (F.flow (z 0) q) (a q) (vₛ q))
    HasDerivAt skew (endpointRead c test
      (∫ q in s..t, coordinates 0 (energyFlight F (z 0) q t (Iₐ q)))) 0 := by
  let vₛ (q : ℝ) := energyFlight F (z 0) s q v
  let Iₐ (q : ℝ) := vectorField (gradientRate F (F.flow (z 0) q) (a q) (vₛ q))
  have hzero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hlim : D < F.time / δ := by linarith [abs_nonneg s]
  obtain ⟨hS, hb, hg⟩ := hx 0 hzero
  have hforcing (q : ℝ) (hq : q ∈ Ioo (-D) D) := by
    have hq' := abs_lt.mpr hq
    have hball : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (F.flow (z h) q) ∧
        SmoothEnergy (F.flow (z h) q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
      obtain ⟨hr, hy, _⟩ := (W.interval hδ (hx h hh).1 (hx h hh).2.1).solved.2 q
        (abs_le.mp (hq'.trans hlim).le)
      exact ⟨⟨hr.1, hr.2.trans_le F.subset⟩, hy⟩
    exact velocity_first_rate F hball (ha q hq).1
      (W.kernel_smooth hδ hS hb hD hg hs.le hq'.le hv) (ha q hq).2
  have h := W.kernel_base_derivative hδ hρ hD hs ht hx hv cx hforcing 0
  exact ((endpointRead c test).hasFDerivAt.comp_hasDerivAt 0 h).congr_of_eventuallyEq readout

/-- The first differentiated flight pairs the reduced gradient rate with
the actual backward propagation of the unchanged later test. -/
theorem tested_first_insertion (F : EinsteinFlow c) {d A δ D q t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    {z f : Amp} (hz : SmoothEnergy z) (hb : xNorm 6 z ≤ δ)
    (hg : ∀ u, |u| ≤ D → xNorm 6 (F.flow z u) ≤ δ)
    (hq : |q| ≤ D) (ht : |t| ≤ D) (test : Label) (hf : SmoothEnergy f) :
    endpointRead c test (coordinates 0 (energyFlight F z q t (vectorField f))) =
      -(c.hbar⁻¹ * (pairAmp f (energyFlight F z t q (energyData c test))).re) := by
  have hT := W.interval hδ hz hb
  have hQ := W.at_date hδ hz hb hD hg hq
  have hR := W.at_date hδ hz hb hD hg ht
  have hdist : |t - q| ≤ |t| + |q| := abs_sub _ _
  have h₁ : 2 * |t - q| ≤ F.time / δ := by linarith
  have h₂ : |t - q| ≤ F.time / δ := by linarith [abs_nonneg (t - q)]
  have hq' : |q| ≤ F.time / δ := by linarith [abs_nonneg q]
  have ht' : |t| ≤ F.time / δ := by linarith [abs_nonneg t]
  have he := F.solves_autonomy hT.solved hQ.solved hq' hQ.solved.1.symm
    (b := t - q) (by rwa [show q + (t - q) = t by ring]) h₂
  rw [show q + (t - q) = t by ring] at he
  have hv : AmpCore c (vectorField f) :=
    ⟨fun m => (vectorField_bound_of_spatial m (fun j => (spatialAxis_bound m j (hf (m + 1))).1)).1,
      amplitude_velocity c (hf 2)⟩
  have ha := (rayDerivative_label c test).core
  have h := einstein_pair_relocate F hQ hR h₁ h₂ he.symm ha hv
  have ha' := energy_toAmp_ae c test
  rw [realFrame_pair_congr ha' EventuallyEq.rfl, toAmp_pair_vectorField_im] at h
  have hX := (hQ.equation _ hv.1 _ h₂).1 0
  unfold energyFlight
  rw [endpointRead_apply _ hX]
  simpa only [neg_sub] using h

/-- Time continuity of the actual solved-family direction supplies
the vector-valued integral used in the fixed-label first insertion. -/
theorem first_insertion_intervalIntegrable (F : EinsteinFlow c) {d A δ D s t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hs : |s| < D) (ht : |t| < D) {z v : Amp} {a : ℝ → Amp}
    (hz : SmoothEnergy z) (hsize : xNorm 6 z ≤ δ) (hv : SmoothEnergy v)
    (hslab : ∀ q, |q| ≤ D → xNorm 6 (F.flow z q) ≤ δ)
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (a q))
    (ca : ∀ m, ContinuousOn (coordinates m ∘ a) (Ioo (-D) D)) :
    IntervalIntegrable (fun q => coordinates 0 (energyFlight F z q t
      (vectorField (gradientRate F (F.flow z q) (a q) (energyFlight F z s q v))))) volume s t := by
  let I := Ioo (-D) D
  let y (q : ℝ) := F.flow z q
  let u (q : ℝ) := energyFlight F z s q v
  let g (q : ℝ) := vectorField (gradientRate F (y q) (a q) (u q))
  have hlim : D < F.time / δ := by linarith [abs_nonneg s]
  have hsol := W.interval hδ hz hsize
  have htime (q : ℝ) (hq : q ∈ I) : q ∈ Icc (-(F.time / δ)) (F.time / δ) :=
    abs_le.mp ((abs_lt.mpr hq).trans hlim).le
  have hy (q : ℝ) (hq : q ∈ I) : inBall F.gradient.radius (y q) ∧ SmoothEnergy (y q) := by
    obtain ⟨hball, hS, _⟩ := hsol.solved.2 q (htime q hq)
    exact ⟨⟨hball.1, hball.2.trans_le F.subset⟩, hS⟩
  have hu (q : ℝ) (hq : q ∈ I) : SmoothEnergy (u q) :=
    W.kernel_smooth hδ hz hsize hD hslab hs.le (abs_lt.mpr hq).le hv
  have hg (q : ℝ) (hq : q ∈ I) : SmoothEnergy (g q) := by
    let d : Fin 2 → Amp := ![a q, u q]
    have hd (i : Fin 2) : SmoothEnergy (d i) := by
      fin_cases i
      · exact ha q hq
      · exact hu q hq
    exact smooth_velocity (F.gradient.jet_smoothEnergy (hy q hq).1 (hy q hq).2 hd)
  have cy (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ y) I :=
    contDiffOn_zero.mpr fun q hq =>
      (solves_coordinates_hasDerivAt hsol.solved m q (htime q hq)).continuousAt.continuousWithinAt
  have cu (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ u) I :=
    contDiffOn_zero.mpr fun q hq => by
      have h := W.kernel_target_derivative hδ hz hsize hD hslab hs.le (abs_lt.mpr hq).le hv m
      exact h.continuousAt.continuousWithinAt
  have cg (m : ℕ) : ContDiffOn ℝ 0 (coordinates m ∘ g) I :=
    velocity_rate_contDiffOn F hy ha hu cy (fun j => contDiffOn_zero.mpr (ca j)) cu m
  have hreg := EinsteinFlow.KernelRegular.moving (W.kernel_regular_zero hδ hD)
    (x := fun _ : ℝ => z) (v := g) (O := I) (s := id) (t := fun _ => t)
    isOpen_Ioo (fun _ _ => ⟨hz, hsize, hslab⟩) hg
    (fun m => (cy m).comp contDiffOn_snd fun _ hq => hq.2) cg
    contDiffOn_id contDiffOn_const (fun _ hq => hq) (fun _ _ => abs_lt.mp ht) 0
  exact ContinuousOn.intervalIntegrable
    (hreg.continuousOn.mono (ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht)))

/-- The physical tested integral is the derivative of the original skew
in the matched candidate direction, with its full backward-later test. -/
theorem literal_skew_first_tested (F : EinsteinFlow c) {d A δ D ρ s t : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hρ : 0 < ρ) (hs : |s| < D) (ht : |t| < D)
    {z : ℝ → Amp} {v : Amp} {a : ℝ → Amp} (test : Label) {skew : ℝ → ℝ}
    (hx : F.KernelDomain z (Ioo (-ρ) ρ) δ D) (hv : SmoothEnergy v)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D))
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (a q) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.flow (z h) q)) (coordinates m (a q)) 0)
    (readout : skew =ᶠ[𝓝 0] fun h =>
      endpointRead c test (coordinates 0 (energyFlight F (z h) s t v)))
    (hint : IntervalIntegrable (fun q => coordinates 0 (energyFlight F (z 0) q t
      (vectorField (gradientRate F (F.flow (z 0) q) (a q) (energyFlight F (z 0) s q v))))) volume s t) :
    HasDerivAt skew (∫ q in s..t, -(c.hbar⁻¹ * (pairAmp
      (gradientRate F (F.flow (z 0) q) (a q) (energyFlight F (z 0) s q v))
      (energyFlight F (z 0) t q (energyData c test))).re)) 0 := by
  have h := literal_skew_first_insertion F W hδ hD hρ hs ht test hx hv cx ha readout
  simp only at h
  rw [← (endpointRead c test).intervalIntegral_comp_comm hint] at h
  apply h.congr_deriv
  apply intervalIntegral.integral_congr
  intro q hq
  have hqJ := ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht) hq
  have hqD := abs_lt.mpr hqJ
  obtain ⟨hS, hb, hg⟩ := hx 0 ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hq' : |q| ≤ F.time / δ := by linarith [abs_nonneg q]
  obtain ⟨hball, hqS, _⟩ := (W.interval hδ hS hb).solved.2 q (abs_le.mp hq')
  have hball' : inBall F.gradient.radius (F.flow (z 0) q) := ⟨hball.1, hball.2.trans_le F.subset⟩
  let a' : Fin 2 → Amp := ![a q, energyFlight F (z 0) s q v]
  have ha' (j : Fin 2) : SmoothEnergy (a' j) := by
    fin_cases j
    · exact (ha _ hqJ).1
    · exact W.kernel_smooth hδ hS hb hD hg hs.le hqD.le hv
  exact tested_first_insertion F W hδ hD hS hb hg hqD.le ht.le test
    (F.gradient.jet_smoothEnergy hball' hqS ha')

private theorem second_rate_coordinates (F : EinsteinFlow c) {y a b d v : Amp}
    (hy : inBall F.gradient.radius y) :
    let D := fderiv ℝ (fderiv ℝ (physicalRiesz ∘ F.gradient.load))
    coordinates 2 (gradientSecondRate F y a b d v) =
      fderiv ℝ D (coordinates 2 y) (coordinates 2 a) (coordinates 2 b) (coordinates 2 v) +
        D (coordinates 2 y) (coordinates 2 d) (coordinates 2 v) := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ (fderiv ℝ P)
  let u : Fin 3 → Amp := ![a,b,v]
  have hP : AnalyticAt ℝ P (coordinates 2 y) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem hy))
  have hp : ∀ᶠ p in 𝓝 (coordinates 2 y), AnalyticAt ℝ P p := hP.eventually_analyticAt
  have h₂ : (fun p => iteratedFDeriv ℝ 2 P p ![coordinates 2 b, coordinates 2 v])
      =ᶠ[𝓝 (coordinates 2 y)] (fun p => D p (coordinates 2 b) (coordinates 2 v)) := by
    filter_upwards [hp] with p hp
    have h := hp.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (1 : ℕ∞ω) < ∞)
    rw [h.iteratedFDeriv_succ_apply_left']
    simp only [iteratedFDeriv_one_apply]
    change (fderiv ℝ (fun p => fderiv ℝ P p (coordinates 2 v)) p) (coordinates 2 b) = _
    rw [fderiv_clm_apply hp.fderiv.differentiableAt (differentiableAt_const _)]
    simp [D]
  have hP₂ := hP.contDiffAt.differentiableAt_iteratedFDeriv (by decide : (2 : ℕ∞ω) < ∞)
  have htail : Fin.tail (coordinates 2 ∘ u) = ![coordinates 2 b, coordinates 2 v] := by
    funext j
    fin_cases j <;> rfl
  have h₂' : X 2 (gradientRate F y d v) := G.jet_X _ _
  change coordinates 2 (G.jet y u + gradientRate F y d v) = _
  rw [coordinates_add (G.jet_X _ _) h₂', gradientRate_coordinates F hy, G.coordinates_jet hy,
    hP₂.iteratedFDeriv_succ_apply_left', htail, h₂.fderiv_eq,
    fderiv_clm_apply (hP.fderiv.fderiv.differentiableAt.clm_apply (differentiableAt_const _))
      (differentiableAt_const _),
    fderiv_clm_apply hP.fderiv.fderiv.differentiableAt (differentiableAt_const _)]
  simp [P, G, u]

private theorem pair_real_derivative {v w : ℝ → Amp} {v' w' : Amp}
    (hX : ∀ᶠ h in 𝓝 (0 : ℝ), X 0 (v h) ∧ X 0 (w h)) (hv' : X 0 v') (hw' : X 0 w')
    (hv : HasDerivAt (coordinates 0 ∘ v) (coordinates 0 v') 0)
    (hw : HasDerivAt (coordinates 0 ∘ w) (coordinates 0 w') 0) :
    HasDerivAt (fun h => (pairAmp (v h) (w h)).re)
      ((pairAmp (v 0) w').re + (pairAmp v' (w 0)).re) 0 := by
  let : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure Space3)) := InnerProductSpace.rclikeToReal ℂ _
  have hd (i : Component) := HasDerivAt.inner ℝ
    ((ContinuousLinearMap.proj i : Phase →L[ℝ] _).hasFDerivAt.comp_hasDerivAt 0 hv)
    ((ContinuousLinearMap.proj i : Phase →L[ℝ] _).hasFDerivAt.comp_hasDerivAt 0 hw)
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => hd i)
  simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, real_inner_eq_re_inner ℂ, RCLike.re_to_complex,
    Finset.sum_add_distrib, ← Complex.re_sum] at h
  have h₀ := mem_of_mem_nhds hX
  rw [coordinates_pair h₀.1 hw', coordinates_pair hv' h₀.2] at h
  apply h.congr_of_eventuallyEq
  exact hX.mono fun t ht => congrArg Complex.re (coordinates_pair ht.1 ht.2).symm

/-- Differentiate the tested first insertion in the other candidate
direction. The three terms use the mixed generator rate and the first
forward and backward variations. All pairings are in order-zero energy. -/
theorem tested_mixed_integrand (F : EinsteinFlow c)
    {y a v w : ℝ → Amp} {b d v' w' : Amp}
    (hX : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (y h) ∧ X 0 (w h))
    (hw' : X 0 w')
    (dy : HasDerivAt (coordinates 2 ∘ y) (coordinates 2 b) 0)
    (da : HasDerivAt (coordinates 2 ∘ a) (coordinates 2 d) 0)
    (dv : HasDerivAt (coordinates 2 ∘ v) (coordinates 2 v') 0)
    (dw : HasDerivAt (coordinates 0 ∘ w) (coordinates 0 w') 0) :
    let g := gradientRate F (y 0) (a 0) (v 0)
    let g₁ := gradientSecondRate F (y 0) b (a 0) d (v 0)
    let g₂ := gradientRate F (y 0) (a 0) v'
    HasDerivAt (fun h => -(c.hbar⁻¹ * (pairAmp (gradientRate F (y h) (a h) (v h)) (w h)).re))
      (-(c.hbar⁻¹ * ((pairAmp g (w')).re + (pairAmp g₁ (w 0)).re + (pairAmp g₂ (w 0)).re))) 0 := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ (fderiv ℝ P)
  let G₁ (h : ℝ) := gradientRate F (y h) (a h) (v h)
  let g₁ := gradientSecondRate F (y 0) b (a 0) d (v 0)
  let g₂ := gradientRate F (y 0) (a 0) v'
  have h0 := mem_of_mem_nhds hX
  have hP : AnalyticAt ℝ P (coordinates 2 (y 0)) :=
    (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem h0.1))
  have hD : HasDerivAt (D ∘ coordinates 2 ∘ y)
      (fderiv ℝ D (coordinates 2 (y 0)) (coordinates 2 b)) 0 :=
    hP.fderiv.fderiv.differentiableAt.hasFDerivAt.comp_hasDerivAt 0 dy
  have hd := (hD.clm_apply da).clm_apply dv
  have hG₁ (h : ℝ) : X 2 (G₁ h) := G.jet_X _ _
  have hg₁ : X 2 g₁ := x_add (G.jet_X _ _) (G.jet_X _ _)
  have hg₂ : X 2 g₂ := G.jet_X _ _
  have hg : X 2 (g₁ + g₂) := x_add hg₁ hg₂
  have h₂ : HasDerivAt (coordinates 2 ∘ G₁) (coordinates 2 (g₁ + g₂)) 0 := by
    rw [coordinates_add hg₁ hg₂]
    change HasDerivAt _ (coordinates 2 (gradientSecondRate F _ _ _ _ _) +
      coordinates 2 (gradientRate F _ _ _)) 0
    rw [second_rate_coordinates F h0.1, gradientRate_coordinates F h0.1]
    apply (hd.congr_deriv (by simp only [Function.comp_apply, add_apply, D, P, G])).congr_of_eventuallyEq
    exact hX.mono fun h hh => gradientRate_coordinates F hh.1
  let L := scaleBase ∘L scaleBase
  have hLower {g : Amp} (hh : X 2 g) : coordinates 0 g = L (coordinates 2 g) := by
    rw [coordinates_lower (m := 0) (lower_X (by decide) hh).1,
      coordinates_lower (m := 1) hh]
    rfl
  have hd₀ : HasDerivAt (coordinates 0 ∘ G₁) (coordinates 0 (g₁ + g₂)) 0 :=
    ((L.hasFDerivAt.comp_hasDerivAt 0 h₂).congr_deriv (hLower hg).symm).congr_of_eventuallyEq
      (Eventually.of_forall fun h => hLower (hG₁ h))
  have hg₁' := (lower_X (by decide : 0 ≤ 2) hg₁).1
  have hg₂' := (lower_X (by decide : 0 ≤ 2) hg₂).1
  have hm := pair_real_derivative (hX.mono fun h hh => ⟨(lower_X (by decide) (hG₁ h)).1, hh.2⟩)
    (x_add hg₁' hg₂') hw' hd₀ dw
  have hl := (hm.const_mul c.hbar⁻¹).neg
  rw [pair_add_left (amplitude_norm_of_order hg₁').1 (amplitude_norm_of_order hg₂').1
    (amplitude_norm_of_order h0.2).1, Complex.add_re] at hl
  exact hl.congr_deriv (by ring)

/-- Attach a locally dominated mixed integrand to the first literal skew
derivative. The measure is the original Lebesgue measure between the
two ordered powered dates. -/
theorem literal_skew_mixed_of_tested {s t σ κ : ℝ} (hst : s ≤ t) (hσ : 0 < σ)
    {p : ℝ → ℝ} {f f' : ℝ → ℝ → ℝ}
    (first : p =ᶠ[𝓝 0] fun h => ∫ q in s..t, f h q)
    (meas : ∀ᶠ h in 𝓝 (0 : ℝ), AEStronglyMeasurable (f h) (volume.restrict (Ioc s t)))
    (h0 : Integrable (f 0) (volume.restrict (Ioc s t)))
    (meas' : AEStronglyMeasurable (f' 0) (volume.restrict (Ioc s t)))
    (bounds : ∀ q ∈ Ioc s t, ∀ h ∈ Ioo (-σ) σ, ‖f' h q‖ ≤ κ)
    (jets : ∀ q ∈ Ioc s t, ∀ h ∈ Ioo (-σ) σ, HasDerivAt (fun u => f u q) (f' h q) h) :
    HasDerivAt p (∫ q in s..t, f' 0 q) 0 ∧ ‖∫ q in s..t, f' 0 q‖ ≤ κ * (t - s) := by
  let μ := volume.restrict (Ioc s t)
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hbound : ∀ᵐ q ∂μ, ∀ h ∈ Ioo (-σ) σ, ‖f' h q‖ ≤ κ :=
    (ae_restrict_mem measurableSet_Ioc).mono bounds
  have hjet : ∀ᵐ q ∂μ, ∀ h ∈ Ioo (-σ) σ, HasDerivAt (fun u => f u q) (f' h q) h :=
    (ae_restrict_mem measurableSet_Ioc).mono jets
  obtain ⟨_, hd⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (neg_lt_zero.mpr hσ) hσ) meas h0 meas' hbound (integrable_const κ) hjet
  refine ⟨?_, ?_⟩
  · simp_rw [intervalIntegral.integral_of_le hst] at first ⊢
    exact hd.congr_of_eventuallyEq first
  · have hz := intervalIntegral.norm_integral_le_of_norm_le_const
      (f := f' 0) (a := s) (b := t) (C := κ) (by
        intro q hq
        rw [uIoc_of_le hst] at hq
        exact bounds _ hq _ ⟨neg_lt_zero.mpr hσ, hσ⟩)
    simpa only [abs_of_nonneg (sub_nonneg.mpr hst), mul_comm] using hz

/-- A direction of the actual signed kernel is one smooth energy
amplitude. An order-zero bound for the once-inserted velocity under the
remaining propagation bounds that direction over the entire flight. -/
theorem kernel_direction_energy_bound (F : EinsteinFlow c) {d A δ D ρ s t M : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hρ : 0 < ρ) (hs : |s| < D) (ht : |t| < D)
    {z : ℝ → Amp} {v : Amp} {a : ℝ → Amp}
    (hx : F.KernelDomain z (Ioo (-ρ) ρ) δ D) (hv : SmoothEnergy v)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D))
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (a q) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.flow (z h) q)) (coordinates m (a q)) 0)
    (hbound : ∀ q ∈ uIoc s t, normAmp (energyFlight F (z 0) q t
      (vectorField (gradientRate F (F.flow (z 0) q) (a q) (energyFlight F (z 0) s q v)))) ≤ M) :
    ∃ v' : Amp, SmoothEnergy v' ∧
      (∀ m, HasDerivAt (fun h => coordinates m (energyFlight F (z h) s t v)) (coordinates m v') 0) ∧
      normAmp v' ≤ Real.sqrt (Fintype.card Component) * (M * |t - s|) := by
  let vₛ (q : ℝ) := energyFlight F (z 0) s q v
  let Iₐ (q : ℝ) := vectorField (gradientRate F (F.flow (z 0) q) (a q) (vₛ q))
  let J (q : ℝ) := energyFlight F (z 0) q t (Iₐ q)
  have hzero : (0 : ℝ) ∈ Ioo (-ρ) ρ := ⟨neg_lt_zero.mpr hρ, hρ⟩
  have hlim : D < F.time / δ := by linarith [abs_nonneg s]
  obtain ⟨hS, hb, hg⟩ := hx 0 hzero
  have hforcing (q : ℝ) (hq : q ∈ Ioo (-D) D) := by
    have hq' := abs_lt.mpr hq
    have hball : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (F.flow (z h) q) ∧
        SmoothEnergy (F.flow (z h) q) := by
      filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
      obtain ⟨hr, hy, _⟩ := (W.interval hδ (hx h hh).1 (hx h hh).2.1).solved.2 q
        (abs_le.mp (hq'.trans hlim).le)
      exact ⟨⟨hr.1, hr.2.trans_le F.subset⟩, hy⟩
    exact velocity_first_rate F hball (ha q hq).1
      (W.kernel_smooth hδ hS hb hD hg hs.le hq'.le hv) (ha q hq).2
  have hderiv (m : ℕ) : HasDerivAt (fun h => coordinates m (energyFlight F (z h) s t v))
      (∫ q in s..t, coordinates m (J q)) 0 :=
    W.kernel_base_derivative hδ hρ hD hs ht hx hv cx hforcing m
  have hsv : ∀ᶠ h in 𝓝 (0 : ℝ), SmoothEnergy (energyFlight F (z h) s t v) := by
    filter_upwards [isOpen_Ioo.mem_nhds hzero] with h hh
    exact W.kernel_smooth hδ (hx h hh).1 (hx h hh).2.1 hD (hx h hh).2.2 hs.le ht.le hv
  obtain ⟨v', hv', he⟩ := smooth_derivative hsv hderiv
  refine ⟨v', hv', fun m => (hderiv m).congr_deriv (he m).symm, ?_⟩
  have hnorm : ‖coordinates 0 v'‖ ≤ M * |t - s| := by
    rw [he 0]
    apply intervalIntegral.norm_integral_le_of_norm_le_const
    intro q hq
    have hq' := ordConnected_Ioo.uIcc_subset (abs_lt.mp hs) (abs_lt.mp ht) (uIoc_subset_uIcc hq)
    have hJ := W.kernel_smooth hδ hS hb hD hg (abs_lt.mpr hq').le ht.le (hforcing q hq').1
    exact (coordinates_norm_le_xNorm (hJ 0)).trans (by
      rw [xNorm_zero_eq_normAmp]
      exact hbound q hq)
  rw [← xNorm_zero_eq_normAmp]
  exact (xNorm_le_coordinates (hv' 0)).trans
    (mul_le_mul_of_nonneg_left hnorm (Real.sqrt_nonneg _))

/-- Each term of the differentiated tested first integral uses only
order-zero energy norms. A forward or backward variation costs one
factor of the carrier in addition to its endpoint norm. -/
theorem tested_mixed_energy_bound {K G₀ G₁ G₂ W₀ W₁ : ℝ}
    (hK : 0 ≤ K) (hG₀ : 0 ≤ G₀) (hG₁ : 0 ≤ G₁) (hG₂ : 0 ≤ G₂)
    {g g₁ g₂ w w' : Amp} (hg : X 0 g) (hg₁ : X 0 g₁) (hg₂ : X 0 g₂)
    (hw : X 0 w) (hw' : X 0 w')
    (g₀ : normAmp g ≤ G₀ * Real.sqrt K) (g₁₀ : normAmp g₁ ≤ G₁ * Real.sqrt K)
    (g₂₀ : normAmp g₂ ≤ G₂ * (K * Real.sqrt K)) (w₀ : normAmp w ≤ W₀ * Real.sqrt K)
    (w₁ : normAmp w' ≤ W₁ * (K * Real.sqrt K)) :
    |-(c.hbar⁻¹ * ((pairAmp g w').re + (pairAmp g₁ w).re + (pairAmp g₂ w).re))| ≤
      c.hbar⁻¹ * (G₁ * W₀ * K + (G₀ * W₁ + G₂ * W₀) * K^2) := by
  have test {y z : Amp} (hy : X 0 y) (hz : X 0 z) :
      |(pairAmp y z).re| ≤ normAmp y * normAmp z :=
    (Complex.abs_re_le_norm _).trans (pair_bound (amplitude_norm_of_order hy).1
      (amplitude_norm_of_order hz).1)
  have hℏ := inv_nonneg.mpr c.quantum.le
  rw [abs_neg, abs_mul, abs_of_nonneg hℏ]
  apply mul_le_mul_of_nonneg_left _ hℏ
  calc
    _ ≤ |(pairAmp g w').re| + |(pairAmp g₁ w).re| + |(pairAmp g₂ w).re| :=
      (abs_add_le ..).trans (add_le_add_left (abs_add_le ..) _)
    _ ≤ normAmp g * normAmp w' + normAmp g₁ * normAmp w + normAmp g₂ * normAmp w :=
      add_le_add (add_le_add (test hg hw') (test hg₁ hw)) (test hg₂ hw)
    _ ≤ (G₀ * Real.sqrt K) * (W₁ * (K * Real.sqrt K)) +
        (G₁ * Real.sqrt K) * (W₀ * Real.sqrt K) +
        (G₂ * (K * Real.sqrt K)) * (W₀ * Real.sqrt K) := by
      gcongr <;> exact Real.sqrt_nonneg _
    _ = _ := by
      linear_combination (G₀ * W₁ * K + G₁ * W₀ + G₂ * W₀ * K) * Real.sq_sqrt hK

/-- Use one signed transport on each side of the differentiated velocity.
The order-one norm is taken on the unchanged input of the signed flight. -/
theorem kernel_direction_weighted_bound (F : EinsteinFlow c) {d A δ D ρ s t J A₁ V : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hρ : 0 < ρ) (hA₁ : 0 ≤ A₁) (hV : 0 ≤ V)
    {z : ℝ → Amp} {v : Amp} {a : ℝ → Amp} {dates : Set ℝ}
    (hdates : dates ⊆ Ioo (-D) D) (hs : s ∈ dates) (ht : t ∈ dates)
    (hcover : uIcc s t ⊆ dates) (hlen : |t - s| ≤ J)
    (hx : F.KernelDomain z (Ioo (-ρ) ρ) δ D) (hv : SmoothEnergy v)
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D))
    (ha : ∀ q ∈ Ioo (-D) D, SmoothEnergy (a q) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.flow (z h) q)) (coordinates m (a q)) 0)
    (flight : ∀ i ∈ dates, ∀ j ∈ dates, ∀ w, SmoothEnergy w →
      SmoothEnergy (energyFlight F (z 0) i j w) ∧
      normAmp (energyFlight F (z 0) i j w) ≤ A * normAmp w ∧
      xNorm 1 (energyFlight F (z 0) i j w) ≤ A₁ * xNorm 1 w)
    (rate : ∀ q ∈ dates, ∀ w, SmoothEnergy w →
      let g := vectorField (gradientRate F (F.flow (z 0) q) (a q) w)
      SmoothEnergy g ∧ normAmp g ≤ V * xNorm 1 w) :
    ∃ v' : Amp, SmoothEnergy v' ∧
      (∀ m, HasDerivAt (fun h => coordinates m (energyFlight F (z h) s t v)) (coordinates m v') 0) ∧
      normAmp v' ≤ (Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)) * xNorm 1 v := by
  have hA := zero_le_one.trans W.bound
  have hbound (q : ℝ) (hq : q ∈ uIoc s t) :=
    hcover (uIoc_subset_uIcc hq)
  obtain ⟨v', hv', hderiv, hn⟩ := kernel_direction_energy_bound F W hδ hD hρ
    (abs_lt.mpr (hdates hs)) (abs_lt.mpr (hdates ht)) hx hv cx ha
    (M := A * (V * (A₁ * xNorm 1 v))) (fun q hq => by
      let u := energyFlight F (z 0) s q v
      let g := vectorField (gradientRate F (F.flow (z 0) q) (a q) u)
      have hu := flight s hs q (hbound q hq) v hv
      have hg := rate q (hbound q hq) u hu.1
      exact (flight q (hbound q hq) t ht g hg.1).2.1.trans
        (mul_le_mul_of_nonneg_left (hg.2.trans (mul_le_mul_of_nonneg_left hu.2.2 hV)) hA))
  refine ⟨v', hv', hderiv, hn.trans ?_⟩
  calc
    _ ≤ Real.sqrt (Fintype.card Component) * (A * (V * (A₁ * xNorm 1 v)) * J) := by
      have hvn := xNorm_nonneg 1 v
      gcongr
    _ = _ := by ring

/-- The tested first derivative of the same two-date flight has an
order-`K` mixed-generator term and two order-`K^2` flight terms. The
later flight runs backwards with its own fixed endpoint and order-one moment. -/
theorem tested_mixed_flight_bound (F : EinsteinFlow c)
    {d A δ D ρ s q t J A₁ B V K E₀ E₁ L₀ L₁ : ℝ}
    (W : F.TangentWindow d A) (hδ : δ ∈ Ioc 0 d) (hD : 4 * D < F.time / δ)
    (hρ : 0 < ρ) (hA₁ : 0 ≤ A₁) (hB : 0 ≤ B) (hV : 0 ≤ V) (hK : 0 ≤ K)
    (hE₀ : 0 ≤ E₀) (hE₁ : 0 ≤ E₁)
    {z : ℝ → Amp} {early late : Amp} {a : ℝ → ℝ → Amp} {b dY : ℝ → Amp}
    {dates : Set ℝ} (hdates : dates ⊆ Ioo (-D) D)
    (hs : s ∈ dates) (hq : q ∈ dates) (ht : t ∈ dates)
    (hleft : uIcc s q ⊆ dates) (hright : uIcc t q ⊆ dates)
    (hlen₁ : |q - s| ≤ J) (hlen₂ : |q - t| ≤ J)
    (hx : F.KernelDomain z (Ioo (-ρ) ρ) δ D)
    (he : SmoothEnergy early) (hl : SmoothEnergy late)
    (he₀ : normAmp early ≤ E₀ * Real.sqrt K) (he₁ : xNorm 1 early ≤ E₁ * (K * Real.sqrt K))
    (hl₀ : normAmp late ≤ L₀ * Real.sqrt K) (hl₁ : xNorm 1 late ≤ L₁ * (K * Real.sqrt K))
    (cx : ∀ m, ContDiffOn ℝ 1 (fun p : ℝ × ℝ => coordinates m (F.flow (z p.1) p.2))
      (Ioo (-ρ) ρ ×ˢ Ioo (-D) D))
    (hb : ∀ u ∈ Ioo (-D) D, SmoothEnergy (b u) ∧ ∀ m,
      HasDerivAt (fun h => coordinates m (F.flow (z h) u)) (coordinates m (b u)) 0)
    (ha : HasDerivAt (fun h => coordinates 2 (a h q)) (coordinates 2 (dY q)) 0)
    (flight : ∀ i ∈ dates, ∀ j ∈ dates, ∀ w, SmoothEnergy w →
      SmoothEnergy (energyFlight F (z 0) i j w) ∧
      normAmp (energyFlight F (z 0) i j w) ≤ A * normAmp w ∧
      xNorm 1 (energyFlight F (z 0) i j w) ≤ A₁ * xNorm 1 w)
    (rates : ∀ u ∈ dates, ∀ w, SmoothEnergy w →
      let Y := F.flow (z 0) u
      let g := gradientRate F Y (a 0 u) w
      let g₂ := gradientSecondRate F Y (b u) (a 0 u) (dY u) w
      let vel := vectorField (gradientRate F Y (b u) w)
      SmoothEnergy g ∧ SmoothEnergy g₂ ∧ normAmp g ≤ B * normAmp w ∧
      normAmp g₂ ≤ 2 * B * normAmp w ∧ SmoothEnergy vel ∧ normAmp vel ≤ V * xNorm 1 w) :
    let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
    let f (h : ℝ) := -(c.hbar⁻¹ * (pairAmp
      (gradientRate F (F.flow (z h) q) (a h q) (energyFlight F (z h) s q early))
      (energyFlight F (z h) t q late)).re)
    ∃ f' : ℝ, HasDerivAt f f' 0 ∧
      ‖f'‖ ≤ c.hbar⁻¹ * ((2 * B * A * E₀) * (A * L₀) * K +
        ((B * A * E₀) * (C * L₁) + (B * C * E₁) * (A * L₀)) * K^2) := by
  let C := Real.sqrt (Fintype.card Component) * (A * V * A₁ * J)
  let Y (h : ℝ) := F.flow (z h) q
  let v (h : ℝ) := energyFlight F (z h) s q early
  let w (h : ℝ) := energyFlight F (z h) t q late
  have hA := zero_le_one.trans W.bound
  have hJ := (abs_nonneg (q - s)).trans hlen₁
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hvel (u : ℝ) (hu : u ∈ dates) (k : Amp) (hk : SmoothEnergy k) :=
    (rates u hu k hk).2.2.2.2
  obtain ⟨v', hv', hdv, hvn⟩ := kernel_direction_weighted_bound F W hδ hD hρ hA₁ hV
    hdates hs hq hleft hlen₁ hx he cx hb flight hvel
  obtain ⟨w', hw', hdw, hwn⟩ := kernel_direction_weighted_bound F W hδ hD hρ hA₁ hV
    hdates ht hq hright hlen₂ hx hl cx hb flight hvel
  have hX : ∀ᶠ h in 𝓝 (0 : ℝ), inBall F.gradient.radius (Y h) ∧ X 0 (w h) := by
    filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hρ) hρ] with h hh
    obtain ⟨hS, hB₀, hg⟩ := hx h hh
    have hq' := abs_lt.mpr (hdates hq)
    have ht' := abs_lt.mpr (hdates ht)
    have hqF : |q| ≤ F.time / δ := by linarith [abs_nonneg q]
    obtain ⟨hy, _, _⟩ := (W.interval hδ hS hB₀).solved.2 q (abs_le.mp hqF)
    exact ⟨⟨hy.1, hy.2.trans_le F.subset⟩, W.kernel_smooth hδ hS hB₀ hD hg ht'.le hq'.le hl 0⟩
  have hd := tested_mixed_integrand F (a := fun h => a h q) hX (hw' 0)
    ((hb q (hdates hq)).2 2) ha (hdv 2) (hdw 0)
  have hv₀ := flight s hs q hq early he
  have hw₀ := flight t ht q hq late hl
  have hg := rates q hq (v 0) hv₀.1
  have hg' := rates q hq v' hv'
  have hnv : normAmp (v 0) ≤ (A * E₀) * Real.sqrt K := by
    simpa only [mul_assoc] using hv₀.2.1.trans (mul_le_mul_of_nonneg_left he₀ hA)
  have hnw : normAmp (w 0) ≤ (A * L₀) * Real.sqrt K := by
    simpa only [mul_assoc] using hw₀.2.1.trans (mul_le_mul_of_nonneg_left hl₀ hA)
  have hnv' : normAmp v' ≤ (C * E₁) * (K * Real.sqrt K) := by
    simpa only [C, mul_assoc] using hvn.trans (mul_le_mul_of_nonneg_left he₁ hC)
  have hnw' : normAmp w' ≤ (C * L₁) * (K * Real.sqrt K) := by
    simpa only [C, mul_assoc] using hwn.trans (mul_le_mul_of_nonneg_left hl₁ hC)
  refine ⟨_, hd, ?_⟩
  rw [Real.norm_eq_abs]
  apply tested_mixed_energy_bound hK
    (G₀ := B * A * E₀) (G₁ := 2 * B * A * E₀) (G₂ := B * C * E₁)
    (W₀ := A * L₀) (W₁ := C * L₁)
    (by positivity) (by positivity) (by positivity)
    (hg.1 0) (hg.2.1 0) (hg'.1 0) (hw₀.1 0) (hw' 0) ?_ ?_ ?_ hnw hnw'
  · simpa only [mul_assoc] using hg.2.2.1.trans (mul_le_mul_of_nonneg_left hnv hB)
  · simpa only [mul_assoc] using hg.2.2.2.1.trans
      (mul_le_mul_of_nonneg_left hnv (show 0 ≤ 2 * B by positivity))
  · simpa only [mul_assoc] using hg'.2.2.1.trans (mul_le_mul_of_nonneg_left hnv' hB)

/-- The reduced first insertion is jointly smooth wherever the base
and the fixed-bank flights have joint coordinate regularity. -/
theorem tested_first_integrand_contDiffOn (F : EinsteinFlow c)
    {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q] {n : ℕ∞ω}
    {O : Set Q} {y a v w : Q → Amp}
    (hy : ∀ p ∈ O, inBall F.gradient.radius (y p)) (hw : ∀ p ∈ O, X 0 (w p))
    (cy : ContDiffOn ℝ n (coordinates 2 ∘ y) O) (ca : ContDiffOn ℝ n (coordinates 2 ∘ a) O)
    (cv : ContDiffOn ℝ n (coordinates 2 ∘ v) O) (cw : ContDiffOn ℝ n (coordinates 0 ∘ w) O) :
    ContDiffOn ℝ n
      (fun p => -(c.hbar⁻¹ * (pairAmp (gradientRate F (y p) (a p) (v p)) (w p)).re)) O := by
  let G := F.gradient
  let P := physicalRiesz ∘ G.load
  let D := fderiv ℝ (fderiv ℝ P)
  let g (p : Q) := gradientRate F (y p) (a p) (v p)
  have hd : ContDiffOn ℝ n (D ∘ coordinates 2 ∘ y) O := by
    intro p hp
    have h : AnalyticAt ℝ P (coordinates 2 (y p)) :=
      (physicalRiesz.analyticAt _).comp (G.analytic _ (G.coordinates_mem (hy p hp)))
    exact h.fderiv.fderiv.contDiffAt.comp_contDiffWithinAt p (cy p hp)
  have hg₂ (p : Q) : X 2 (g p) := G.jet_X _ _
  have cg₂ : ContDiffOn ℝ n (coordinates 2 ∘ g) O :=
    ((hd.clm_apply ca).clm_apply cv).congr fun p hp => gradientRate_coordinates F (hy p hp)
  have cg₀ : ContDiffOn ℝ n (coordinates 0 ∘ g) O := by
    apply ((scaleBase ∘L scaleBase).contDiff.comp_contDiffOn cg₂).congr
    intro p _
    rw [Function.comp_apply, coordinates_lower (m := 0) (lower_X (by decide) (hg₂ p)).1,
      coordinates_lower (m := 1) (hg₂ p)]
    rfl
  let : InnerProductSpace ℝ (Lp ℂ 2 (volume : Measure Space3)) := InnerProductSpace.rclikeToReal ℂ _
  have h (i : Component) := ContDiffOn.inner ℝ
    ((ContinuousLinearMap.proj i : Phase →L[ℝ] _).contDiff.comp_contDiffOn cg₀)
    ((ContinuousLinearMap.proj i : Phase →L[ℝ] _).contDiff.comp_contDiffOn cw)
  have hsum := ContDiffOn.sum (s := Finset.univ) (fun i _ => h i)
  apply (contDiffOn_const.mul hsum).neg.congr
  intro p hp
  simp only [Function.comp_apply, ContinuousLinearMap.proj_apply, real_inner_eq_re_inner ℂ,
    RCLike.re_to_complex, ← Complex.re_sum]
  rw [coordinates_pair (lower_X (by decide : 0 ≤ 2) (hg₂ p)).1 (hw p hp)]

/-- Joint C¹ of the literal scalar integrand implies the local
integrability and measurability needed to differentiate its tested integral. -/
theorem literal_skew_mixed_of_smooth_tested {s t σ κ : ℝ} (hst : s ≤ t) (hσ : 0 < σ)
    {J : Set ℝ} (hJ : IsOpen J) (hdates : Icc s t ⊆ J)
    {p : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (first : p =ᶠ[𝓝 0] fun h => ∫ q in s..t, f h q)
    (smooth : ContDiffOn ℝ 1 (fun u : ℝ × ℝ => f u.1 u.2) (Ioo (-σ) σ ×ˢ J))
    (bounds : ∀ q ∈ Ioc s t, ∀ h ∈ Ioo (-σ) σ,
      ∃ v, HasDerivAt (fun u => f u q) v h ∧ ‖v‖ ≤ κ) :
    let f' (h q : ℝ) := fderiv ℝ (fun u : ℝ × ℝ => f u.1 u.2) (h, q) (1, 0)
    HasDerivAt p (∫ q in s..t, f' 0 q) 0 ∧ ‖∫ q in s..t, f' 0 q‖ ≤ κ * (t - s) := by
  let I := Ioo (-σ) σ
  let f' (h q : ℝ) := fderiv ℝ (fun u : ℝ × ℝ => f u.1 u.2) (h, q) (1, 0)
  have hopen : IsOpen (I ×ˢ J) := isOpen_Ioo.prod hJ
  have hzero : (0 : ℝ) ∈ I := ⟨neg_lt_zero.mpr hσ, hσ⟩
  have hInt (h : ℝ) (hh : h ∈ I) : Integrable (f h) (volume.restrict (Ioc s t)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    apply ContinuousOn.intervalIntegrable_of_Icc hst
    exact smooth.continuousOn.comp (f := fun q : ℝ => (h, q))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hh, hdates hq⟩)
  have hInt' : Integrable (f' 0) (volume.restrict (Ioc s t)) := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp
    apply ContinuousOn.intervalIntegrable_of_Icc hst
    have hf := (smooth.fderiv_of_isOpen (m := 0) hopen (by simp)).continuousOn
    exact (hf.clm_apply continuousOn_const).comp (f := fun q : ℝ => (0, q))
      (continuous_const.prodMk continuous_id).continuousOn (fun _ hq => ⟨hzero, hdates hq⟩)
  have jet (q : ℝ) (hq : q ∈ Ioc s t) (h : ℝ) (hh : h ∈ I) :
      HasDerivAt (fun u => f u q) (f' h q) h := by
    have hu : (h, q) ∈ I ×ˢ J := ⟨hh, hdates (Ioc_subset_Icc_self hq)⟩
    have hd := (smooth.differentiableOn one_ne_zero (h, q) hu).differentiableAt (hopen.mem_nhds hu)
    exact hd.hasFDerivAt.comp_hasDerivAt h ((hasDerivAt_id' h).prodMk (hasDerivAt_const h q))
  have hnear : ∀ᶠ h in 𝓝 (0 : ℝ), h ∈ I := isOpen_Ioo.mem_nhds hzero
  exact literal_skew_mixed_of_tested hst hσ first
    (hnear.mono fun h hh => (hInt h hh).aestronglyMeasurable)
    (hInt 0 hzero) hInt'.aestronglyMeasurable (fun q hq h hh => by
      obtain ⟨v, hv, hn⟩ := bounds q hq h hh
      exact (hv.unique (jet q hq h hh)) ▸ hn) jet

/-- Unit candidate directions of the actual first derivative control
the ambient Hessian in the operator norm used by the ordered phase. -/
theorem ambient_hessian_bound_of_directions
    {O : Set Param} (hO : IsOpen O) {β : Param} (hβ : β ∈ O)
    {f : Param → ℝ} (smooth : ContDiffOn ℝ 2 f O) {κ : ℝ} (hκ : 0 ≤ κ)
    (bounds : ∀ a b : Param, ‖a‖ = 1 → ‖b‖ = 1 →
      ∃ r, HasDerivAt (fun h : ℝ => fderiv ℝ f (β + h • b) a) r 0 ∧ ‖r‖ ≤ κ) :
    DifferentiableAt ℝ f β ∧ DifferentiableAt ℝ (fderiv ℝ f) β ∧
      ‖fderiv ℝ (fderiv ℝ f) β‖ ≤ κ := by
  have hd := (smooth.differentiableOn (by decide) β hβ).differentiableAt (hO.mem_nhds hβ)
  have hd₂ := ((smooth.fderiv_of_isOpen (m := 1) hO (by decide)).differentiableOn one_ne_zero
    β hβ).differentiableAt (hO.mem_nhds hβ)
  refine ⟨hd, hd₂, ContinuousLinearMap.opNorm_le_of_unit_norm hκ fun b hb => ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm hκ
  intro a ha
  have hline : HasDerivAt (fun h : ℝ => β + h • b) b 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const b).const_add β
  have hr := (hd₂.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)).clm_apply
    (hasDerivAt_const (0 : ℝ) a)
  obtain ⟨r, h, hn⟩ := bounds a b ha hb
  have he := h.unique (by simpa only [Function.comp_apply, ContinuousLinearMap.map_zero, zero_add] using hr)
  simp only [add_zero] at he
  exact he ▸ hn

end QG.Scalar.Laboratory.PilotGrazingAmbient
