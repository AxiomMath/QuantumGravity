import QG.Scalar.Measurements.Survey.Apparatus.PilotWeakTangentDerivative
import QG.Scalar.Measurements.Survey.Apparatus.PilotCoefficientAnalysis
import QG.Scalar.Measurements.Survey.Apparatus.PilotPairedCoefficientExtension

/-! The tested Hamiltonian velocity of the literal paired endpoint frame. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ComplexConjugate

namespace QG.Scalar.Laboratory.NativePilotAdmission

open ScalarModel ScalarModel.Null Boson Canonical Canonical.Stations Canonical.StationSources
  QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet DifferenceProof
open ScalarModel.Stations (Record)
open private core_toAmp_smul from QG.Scalar.Geometry.Normalization.CoreExtension
open private amplitude_congr from QG.Scalar.Geometry.Flow.Composition

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ}

/-- The smooth energy representatives of the two fixed endpoint axes. -/
def grazingAxisEnergy (E : BumpFrame w) (K : ℝ) (j : Fin E.n) (momentum : Bool) : Amp :=
  if momentum then Real.sqrt (c.hbar * K) • energyData c (0, E.tensor j, 0)
  else Real.sqrt (c.hbar / K) • energyData c ((E.tensor j, 0), 0)

private theorem scaledLabelCore (a : ℝ) (z : Label) :
    AmpCore c (a • energyData c z) ∧
      toAmp c (a • energyData c z) =ᵐ[volume] a • amplitude c.hbar z := by
  have hz := (rayDerivative_label c z).core
  refine ⟨⟨fun m => x_smul a (hz.1 m), ?_⟩, ?_⟩
  · rw [core_toAmp_smul]
    exact amplitude_smul _ hz.2
  · filter_upwards [QG.Scalar.Fields.energy_toAmp_ae c z] with k hk
    simp only [core_toAmp_smul, Pi.smul_apply, Complex.coe_smul, hk]

private theorem grazingAxisCore (E : BumpFrame w) (K : ℝ) (j : Fin E.n) (momentum : Bool) :
    AmpCore c (grazingAxisEnergy E K j momentum) ∧
      toAmp c (grazingAxisEnergy E K j momentum) =ᵐ[volume]
        (if momentum then E.p K j else E.q K j) := by
  cases momentum
  · simpa only [grazingAxisEnergy, Bool.false_eq_true, ite_false, BumpFrame.q] using
      scaledLabelCore (c := c) (Real.sqrt (c.hbar / K)) ((E.tensor j, 0), 0)
  · simpa only [grazingAxisEnergy, ite_true, BumpFrame.p] using
      scaledLabelCore (c := c) (Real.sqrt (c.hbar * K)) (0, E.tensor j, 0)

/-- The negative Hamiltonian velocity acts on the fixed test, at the
reached point of the actual predicted Einstein history. -/
def grazingAxisRate (F : EinsteinFlow c) (z : Label) (E : BumpFrame w) (K t : ℝ)
    (j : Fin E.n) (momentum : Bool) : Amp :=
  -toAmp c (vectorField (F.gradient.linearization
    (F.flow (energyData c z) t) (grazingAxisEnergy E K j momentum)))

private theorem endpointAxisPair_jet (F : EinsteinFlow c) (z : Label) (E : BumpFrame w)
    (K : ℝ) {A T l r B : ℝ} (I : F.TangentInterval A (energyData c z) T)
    (hl : -T ≤ l) (hr : r ≤ T)
    (R : ℝ → Tangent) (hB : 1 ≤ B)
    (bounded : ∀ t ∈ Icc l r, ∀ a, Amplitude a → normAmp ((R t).direct a) ≤ B * normAmp a)
    (matched : ∀ t ∈ Icc l r, ∀ v, AmpCore c v → (R t).direct (toAmp c v) =ᵐ[volume]
      toAmp c (F.tangent (energyData c z) v t))
    (strong : ∀ a, Amplitude a → ContinuousOn (fun t => ampLp ((R t).direct a)) (Icc l r))
    {a : Amp} (ha : Amplitude a) (j : Fin E.n) (momentum : Bool) :
    let test := if momentum then E.p K j else E.q K j
    let g := fun t => (pairAmp test ((R t).direct a)).im
    ContDiffOn ℝ 1 g (Ioo l r) ∧
      ∀ t ∈ Ioo l r, Amplitude (grazingAxisRate F z E K t j momentum) ∧
        HasDerivAt g (pairAmp (grazingAxisRate F z E K t j momentum) ((R t).direct a)).im t := by
  let q := grazingAxisEnergy E K j momentum
  have hq := grazingAxisCore E K j momentum
  obtain ⟨hc, hd⟩ := matchedEinstein_test_derivative (q := q) I hl hr hq.1 R hB bounded matched strong ha
  have hEq (t : ℝ) :
      (pairAmp (toAmp c q) ((R t).direct a)).im =
        (pairAmp (if momentum then E.p K j else E.q K j) ((R t).direct a)).im := by
    rw [realFrame_pair_congr hq.2 EventuallyEq.rfl]
  refine ⟨hc.congr fun t _ => (hEq t).symm, fun t ht => ?_⟩
  let g := F.gradient.linearization (F.flow (energyData c z) t) q
  have hg : Amplitude (toAmp c (vectorField g)) :=
    amplitude_velocity c (F.gradient.linearization_X (F.flow (energyData c z) t) q)
  refine ⟨amplitude_neg hg, ?_⟩
  have he : (pairAmp (grazingAxisRate F z E K t j momentum) ((R t).direct a)).im =
      -(pairAmp (toAmp c (vectorField g)) ((R t).direct a)).im := by
    change (pairAmp (-toAmp c (vectorField g)) ((R t).direct a)).im = _
    rw [← neg_one_smul ℂ, pair_smul_left]
    simp
  rw [he]
  exact (hd t ht).congr_of_eventuallyEq (.of_forall fun s => (hEq s).symm)

variable {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test}
  {P : Prior e χ b H} {N : ℕ} {C : ℝ} {T : PilotPlan w P N L C}
  {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
  {E : Bool → BumpFrame w}

/-- On the two original powered supports, the physical coefficient jets
follow from bounded synthesis of the installed axes and the corresponding
Hamiltonian test velocities. The propagated input needs only its original
physical-amplitude bound. -/
theorem grazingCompressionJets_of_frameVelocity (F : EinsteinFlow c) (S : History → Tangent)
    (site : T.sites i r = .grazing y p u date E) (flight : pairedFlight S T i r)
    {Kt horizon lo hi B Bvalue Bvelocity : ℝ}
    (I : F.TangentInterval Kt (energyData c (P.z (T.predict i r).val)) horizon)
    (hlo : -horizon ≤ lo) (hhi : hi ≤ horizon)
    (window : ∀ side, bumpDates u (date side) ⊆ Ioo lo hi)
    (hB : 1 ≤ B) (hValue : 0 ≤ Bvalue) (hVelocity : 0 ≤ Bvelocity)
    (bounded : ∀ t ∈ Icc lo hi, ∀ a, Amplitude a →
      normAmp ((S [(P.z (T.predict i r).val, t)]).direct a) ≤ B * normAmp a)
    (matched : ∀ t ∈ Icc lo hi, ∀ v, AmpCore c v →
      (S [(P.z (T.predict i r).val, t)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z (T.predict i r).val)) v t))
    (strong : ∀ a, Amplitude a →
      ContinuousOn (fun t => ampLp ((S [(P.z (T.predict i r).val, t)]).direct a)) (Icc lo hi))
    (values : ∀ side v, normAmp (Canonical.PilotSettings.synthesis ((E side).q (T.K i))
        ((E side).p (T.K i)) v) ≤ Bvalue * ‖grazingQuadratureVector v‖)
    (velocities : ∀ side t, t ∈ bumpDates u (date side) → ∀ v,
      let G := grazingAxisRate F (P.z (T.predict i r).val) (E side) (T.K i) t
      normAmp (Canonical.PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖) :
    Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
      (2 * (Bvalue * B * C) * Real.sqrt C) (2 * (Bvelocity * B * C) * Real.sqrt C)) := by
  apply grazingCompressionJets_of_localPairedFlight S site flight
  intro a ha hNorm _
  let z := P.z (T.predict i r).val
  let R (t : ℝ) := S [(z, t)]
  let J := Ioo lo hi
  let U (side : Bool) := grazingTransportedCoefficients S T i r (E side) a
  let G (side : Bool) (t : ℝ) := grazingAxisRate F z (E side) (T.K i) t
  let U' (side : Bool) (t : ℝ) := Canonical.PilotSettings.coordinates
    (fun j => G side t j false) (fun j => G side t j true) ((R t).direct a)
  have hW := (T.limits.2.2 i r).2.2
  unfold Window at hW
  rw [site] at hW
  rcases hW with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hCarrier, _⟩
  have hK : 0 ≤ T.K i := hCarrier ▸ norm_nonneg _
  have hAxis (side : Bool) (j : Fin (E side).n) (slot : Bool) :=
    endpointAxisPair_jet F z (E side) (T.K i) I hlo hhi R hB bounded matched strong ha j slot
  have hC (side : Bool) : ContDiffOn ℝ 1 (U side) J := by
    apply contDiffOn_pi.mpr
    intro j
    apply contDiffOn_pi.mpr
    intro k
    cases k
    · simpa [U, grazingTransportedCoefficients, Canonical.PilotSettings.coordinates, R] using
        ((contDiffOn_const (c := (-2 : ℝ))).mul (hAxis side j true).1)
    · simpa [U, grazingTransportedCoefficients, Canonical.PilotSettings.coordinates, R] using
        ((contDiffOn_const (c := (2 : ℝ))).mul (hAxis side j false).1)
  have hDerivative (side : Bool) (t : ℝ) (ht : t ∈ J) :
      HasDerivAt (U side) (U' side t) t := by
    apply hasDerivAt_pi.mpr
    intro j
    apply hasDerivAt_pi.mpr
    intro k
    cases k
    · simpa [U, U', G, grazingTransportedCoefficients, Canonical.PilotSettings.coordinates, R] using
        (((hAxis side j true).2 t ht).2.const_mul (-2))
    · simpa [U, U', G, grazingTransportedCoefficients, Canonical.PilotSettings.coordinates, R] using
        (((hAxis side j false).2 t ht).2.const_mul 2)
  intro side t ht
  have htU := window side ht
  have htJ := Ioo_subset_Icc_self htU
  have hA := mapValid (R t).continuous.1 ha
  have hDirect := (bounded t htJ a ha).trans
    (mul_le_mul_of_nonneg_left hNorm (zero_le_one.trans hB))
  have hq (j : Fin (E side).n) : Amplitude ((E side).q (T.K i) j) := by
    have h := scaledLabelCore (c := c) (Real.sqrt (c.hbar / T.K i)) (((E side).tensor j, 0), 0)
    exact amplitude_congr h.2 h.1.2
  have hp (j : Fin (E side).n) : Amplitude ((E side).p (T.K i) j) := by
    have h := scaledLabelCore (c := c) (Real.sqrt (c.hbar * T.K i)) (0, (E side).tensor j, 0)
    exact amplitude_congr h.2 h.1.2
  refine ⟨(hC side t htU).contDiffAt (isOpen_Ioo.mem_nhds htU), ?_, ?_⟩
  · change ‖grazingQuadratureVector (U side t)‖ ≤ _
    calc
      _ ≤ Bvalue * normAmp ((R t).direct a) :=
        pilotCoordinates_norm_le_of_synthesis _ _ hq hp hValue (values side) hA
      _ ≤ Bvalue * (B * C) := mul_le_mul_of_nonneg_left hDirect hValue
      _ = _ := by ring
  · change ‖grazingQuadratureVector (deriv (U side) t)‖ ≤ _
    rw [(hDerivative side t htU).deriv]
    have hBV : 0 ≤ Bvelocity * T.K i := mul_nonneg hVelocity hK
    calc
      _ ≤ (Bvelocity * T.K i) * normAmp ((R t).direct a) :=
        pilotCoordinates_norm_le_of_synthesis _ _
          (fun j => ((hAxis side j false).2 t htU).1)
          (fun j => ((hAxis side j true).2 t htU).1)
          hBV (velocities side t ht) hA
      _ ≤ (Bvelocity * T.K i) * (B * C) := mul_le_mul_of_nonneg_left hDirect hBV
      _ = _ := by ring

/-- Qualify the singleton on the common Einstein caps, then obtain the
paired compression jets from just the two frame synthesis estimates. -/
theorem matchedEinstein_grazingFrameJets (F : EinsteinFlow c) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧ ∃ B ≥ 1,
      ∀ {x : Realized c} {w : Field x} {e : Canonical.Background x}
        {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {N : ℕ} {L C : ℝ}
        {T : PilotPlan w P N L C},
      e.flow = F.flow → e.small ≤ d → e.time ≤ τ →
      ∀ S : History → Tangent, Canonical.Linearizes e S →
      ∀ {i : Fin 6} {r : Record} {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ}
        {E : Bool → BumpFrame w},
      T.sites i r = .grazing y p u date E → pairedFlight S T i r →
      ∀ {endDate lo hi Bvalue Bvelocity : ℝ},
      Canonical.Regular e [(P.z (T.predict i r).val, endDate)] →
      0 ≤ endDate → 0 ≤ lo → hi ≤ endDate →
      (∀ side, bumpDates u (date side) ⊆ Ioo lo hi) →
      0 ≤ Bvalue → 0 ≤ Bvelocity →
      (∀ side v, normAmp (Canonical.PilotSettings.synthesis ((E side).q (T.K i))
        ((E side).p (T.K i)) v) ≤ Bvalue * ‖grazingQuadratureVector v‖) →
      (∀ side t, t ∈ bumpDates u (date side) → ∀ v,
        let G := grazingAxisRate F (P.z (T.predict i r).val) (E side) (T.K i) t
        normAmp (Canonical.PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
          (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖) →
      Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
        (2 * (Bvalue * B * C) * Real.sqrt C) (2 * (Bvelocity * B * C) * Real.sqrt C)) := by
  obtain ⟨d₁, hd₁, hd₁F, τ, hτ, hτF, B, hB, hMatch⟩ := matchedEinstein_singleton_direct F
  obtain ⟨d₂, hd₂, _, K, _, hInterval⟩ := F.tangent_intervals
  refine ⟨min d₁ d₂, lt_min hd₁ hd₂, (min_le_left _ _).trans hd₁F, τ, hτ, hτF, B, hB, ?_⟩
  intro x w e H b χ P N L C T hFlow hSmall hTime S hS i r y p u date E site flight
    endDate lo hi Bvalue Bvelocity hReg hEnd hLo hHi hWindow hValue hVelocity values velocities
  let z := P.z (T.predict i r).val
  let d : History := [(z, endDate)]
  have hd : 0 < d.length := by simp [d]
  have hRest : Canonical.restart e d 0 = energyData c z := by
    simp [d, Canonical.restart, Canonical.follow]
  have hDate : waitTime d 0 = endDate := by simp [d, waitTime]
  obtain ⟨hz, δ, hδ, hSize, hHorizon⟩ := QG.Scalar.Fields.regular_restart e hReg hd
  rw [hRest] at hz hSize
  rw [hDate, abs_of_nonneg hEnd] at hHorizon
  have hInt : F.TangentInterval K (energyData c z) (F.time / δ) :=
    hInterval ⟨hδ.1, hδ.2.trans (hSmall.trans (min_le_right _ _))⟩ hz hSize
  have hSubset : Icc lo hi ⊆ uIcc (0 : ℝ) endDate :=
    uIcc_of_le hEnd ▸ Icc_subset_Icc hLo hHi
  obtain ⟨R, hR, hc⟩ := hMatch e hFlow (hSmall.trans (min_le_left _ _)) hTime S hS hReg
  apply grazingCompressionJets_of_frameVelocity F S site flight hInt _
    (hHi.trans (hHorizon.trans (div_le_div_of_nonneg_right (hTime.trans hτF) hδ.1.le)))
    hWindow hB hValue hVelocity _ _ _ values velocities
  · exact (neg_nonpos.mpr (div_nonneg F.sizes.2.1.le hδ.1.le)).trans hLo
  · intro t ht a ha
    have he := (hR t (hSubset ht)).2.1 a ha
    exact (normCongr he).trans_le (((hR t (hSubset ht)).1.2 a ha).1)
  · exact fun t ht => (hR t (hSubset ht)).2.2
  · exact fun a ha => (hc a ha).mono hSubset

end QG.Scalar.Laboratory.NativePilotAdmission
