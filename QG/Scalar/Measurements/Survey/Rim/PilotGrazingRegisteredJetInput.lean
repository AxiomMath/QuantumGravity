import QG.Scalar.Measurements.Survey.Apparatus.PilotLiteralGrazingArm

/-! Use the bound of the chosen packet in the operator compression jets. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Boson Canonical.Stations Canonical.StationSources
open QG.Scalar.Geometry QG.Scalar.Geometry.DifferenceProof QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel.Stations (Record)
open private grazingWindow_data from QG.Scalar.Measurements.Survey.Apparatus.NativePilotGrazingForm
open private grazingCarrier_positive from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointJetBounds
open private endpointAxisPair_jet from QG.Scalar.Measurements.Survey.Apparatus.PilotPairedFrameJets
open private contDiffOne_extension_of_compact from QG.Scalar.Measurements.Survey.Apparatus.PilotPairedCoefficientExtension

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {L C : ℝ} {N : ℕ}
  {T : PilotPlan w P N L C} {i : Fin 6} {r : Record}
  {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w}

/-- With an explicit common input, its ordinary amplitude bound can
precede the occupation cap. This retains just the square root of the
cap in the operator-norm jet constants. -/
theorem grazingCompressionJets_of_boundedFrameInput (F : EinsteinFlow c) (S : History → Tangent)
    (site : T.sites i r = .grazing y p u date E) {f : Amp} (hf : Amplitude f) {U : ℝ}
    (hU : normAmp f ≤ U)
    (coeff : ∀ side t, t ∈ bumpDates u (date side) →
      (E side).coefficients t = grazingTransportedCoefficients S T i r (E side) f t)
    {Kt horizon lo hi B Bvalue Bvelocity : ℝ}
    (I : F.TangentInterval Kt (energyData c (P.z (T.predict i r).val)) horizon)
    (hlo : -horizon ≤ lo) (hhi : hi ≤ horizon)
    (window : ∀ side, bumpDates u (date side) ⊆ Ioo lo hi)
    (hB : 1 ≤ B) (hValue : 0 ≤ Bvalue) (hVelocity : 0 ≤ Bvelocity)
    (bounded : ∀ t ∈ Icc lo hi, ∀ a, Amplitude a →
      normAmp ((S [(P.z (T.predict i r).val,t)]).direct a) ≤ B * normAmp a)
    (matched : ∀ t ∈ Icc lo hi, ∀ v, AmpCore c v →
      (S [(P.z (T.predict i r).val,t)]).direct (toAmp c v) =ᵐ[volume]
        toAmp c (F.tangent (energyData c (P.z (T.predict i r).val)) v t))
    (strong : ∀ a, Amplitude a →
      ContinuousOn (fun t => ampLp ((S [(P.z (T.predict i r).val,t)]).direct a)) (Icc lo hi))
    (values : ∀ side v, normAmp (PilotSettings.synthesis ((E side).q (T.K i))
      ((E side).p (T.K i)) v) ≤ Bvalue * ‖grazingQuadratureVector v‖)
    (velocities : ∀ side t, t ∈ bumpDates u (date side) → ∀ v,
      let G := grazingAxisRate F (P.z (T.predict i r).val) (E side) (T.K i) t
      normAmp (PilotSettings.synthesis (fun j => G j false) (fun j => G j true) v) ≤
        (Bvelocity * T.K i) * ‖grazingQuadratureVector v‖) :
    Nonempty (GrazingCompressionJets (T.arms i r) u date E C (T.K i)
      (2 * (Bvalue * B * U) * Real.sqrt C) (2 * (Bvelocity * B * U) * Real.sqrt C)) := by
  let z := P.z (T.predict i r).val
  let R (t : ℝ) := S [(z,t)]
  let g (side : Bool) := grazingTransportedCoefficients S T i r (E side) f
  let G (side : Bool) (t : ℝ) := grazingAxisRate F z (E side) (T.K i) t
  have hG side t (ht : t ∈ bumpDates u (date side)) :=
    literalGrazing_transported_coefficients F S z E I hlo hhi hB hValue bounded matched strong values hf hU
      side t (window side ht)
  have hAxis (side : Bool) (j : Fin (E side).n) (slot : Bool) :=
    endpointAxisPair_jet F z (E side) (T.K i) I hlo hhi R hB bounded matched strong hf j slot
  have hDeriv side t (ht : t ∈ bumpDates u (date side)) :
      ‖grazingQuadratureVector (deriv (g side) t)‖ ≤ (Bvelocity * B * U) * T.K i := by
    have ht' := window side ht
    let g' := PilotSettings.coordinates (fun j => G side t j false) (fun j => G side t j true) ((R t).direct f)
    have hD : HasDerivAt (g side) g' t := by
      apply hasDerivAt_pi.mpr
      intro j
      apply hasDerivAt_pi.mpr
      intro k
      cases k
      · simpa [g,g',G,grazingTransportedCoefficients,PilotSettings.coordinates,R] using
          (((hAxis side j true).2 t ht').2.const_mul (-2))
      · simpa [g,g',G,grazingTransportedCoefficients,PilotSettings.coordinates,R] using
          (((hAxis side j false).2 t ht').2.const_mul 2)
    have hDirect : normAmp ((R t).direct f) ≤ B * U :=
      (bounded t (Ioo_subset_Icc_self ht') f hf).trans (mul_le_mul_of_nonneg_left hU (zero_le_one.trans hB))
    have hBV : 0 ≤ Bvelocity * T.K i := mul_nonneg hVelocity (grazingCarrier_positive site).le
    rw [hD.deriv]
    calc
      _ ≤ (Bvelocity * T.K i) * normAmp ((R t).direct f) :=
        pilotCoordinates_norm_le_of_synthesis _ _
          (fun j => ((hAxis side j false).2 t ht').1) (fun j => ((hAxis side j true).2 t ht').1)
          hBV (velocities side t ht) (mapValid (R t).continuous.1 hf)
      _ ≤ (Bvelocity * T.K i) * (B * U) := mul_le_mul_of_nonneg_left hDirect hBV
      _ = _ := by ring
  have hCompact (side : Bool) : IsCompact (bumpDates u (date side)) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((grazingWindow_data T i r site).1 side).2.1
  choose Q hQ using fun side => contDiffOne_extension_of_compact (hCompact side)
    (fun t ht => (hG side t ht).1)
  apply grazingCompressionJets_of_coefficients site Q (fun side => (hQ side).1)
  · exact fun side t ht => ((hQ side).2 t ht).eq_of_nhds.trans (coeff side t ht).symm
  · intro side t ht
    rw [((hQ side).2 t ht).eq_of_nhds]
    exact (hG side t ht).2
  · intro side t ht
    have hd := ((hG side t ht).1.differentiableAt (by simp)).hasDerivAt
    rw [(hd.congr_of_eventuallyEq ((hQ side).2 t ht)).deriv]
    exact hDeriv side t ht

end QG.Scalar.Measurements.Stations
