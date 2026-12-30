import QG.Scalar.Measurements.Stations.Optics.StationLaunchCompact
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalReturn
import QG.Scalar.Measurements.Stations.Optics.StationLaunchGraph
import QG.Scalar.Fields.Flight.Instruments.FlightLines

/-! Compact approximation of returned launch labels with zero spherical mean. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Stations QG.Canonical.BH.RegularFlow

set_option autoImplicit false

open QG.Scalar.Geometry (boundedReal_congr)
open QG.Scalar.Geometry.DifferenceProof (inversePairIm mapSub mapValid normCongr)
open private flight_axial_ae from QG.Scalar.Fields.Flight.Instruments.FlightAxialPair
open private rotate_amplitude rotate_pair from QG.Scalar.Measurements.NullFaces.Charts.FacePastOrthogonalFlow

set_option maxHeartbeats 1300000

theorem stationLaunchMean (T : Tangent)
    (hEquiv : ∀ (U : Space3 ≃ₗᵢ[ℝ] Space3) {f : Amp}, Amplitude f →
      T.inverse (QG.Scalar.Laboratory.facePastRotateAmp U f) =ᵐ[volume] QG.Scalar.Laboratory.facePastRotateAmp U (T.inverse f))
    {g : Amp} (hg : Amplitude g) (h : Fields.FlightZeroMean g) :
    Fields.FlightZeroMean (T.direct g) := by
  have hIm (a : Amp) (ha : Amplitude a)
      (hRot : ∀ (R : QG.Scalar.Binding.VacancyRotation) f, Amplitude f →
        pairAmp a (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp a f) :
      (pairAmp a (T.direct g)).im = 0 := by
    have hInv (R : QG.Scalar.Binding.VacancyRotation) :
        QG.Scalar.Laboratory.facePastRotateAmp R.val (T.inverse a) =ᵐ[volume] T.inverse a :=
      (hEquiv R.val ha).symm.trans
        (boundedReal_congr T.continuous.2 (rotate_amplitude R.val ha) ha (flight_axial_ae ha hRot R))
    have hRotInv (R : QG.Scalar.Binding.VacancyRotation) (f : Amp) (_ : Amplitude f) :
        pairAmp (T.inverse a) (QG.Scalar.Laboratory.facePastRotateAmp R.val f) = pairAmp (T.inverse a) f :=
      (realFrame_pair_congr (hInv R).symm EventuallyEq.rfl).trans (rotate_pair _ _ _)
    have hZero := h (T.inverse a) (mapValid T.continuous.2 ha) hRotInv
    rw [← inversePairIm T ha hg, hZero, Complex.zero_im]
  intro a ha hRot
  apply Complex.ext
  · have hI := hIm (Complex.I • a) (amplitude_smul _ ha)
      (fun R f hf => by simp only [pair_smul_left, hRot R f hf])
    simpa only [pair_smul_left, Complex.conj_I, neg_mul, Complex.neg_im, Complex.I_mul_im,
      neg_eq_zero, Complex.zero_re] using hI
  · simpa only [Complex.zero_im] using hIm a ha hRot


theorem stationLaunchLabels {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S)
    {χ : Test} {hχ : Completion χ} {b τ cap : ℝ} {p : Param}
    {B : SeedBox e hχ b τ p} (A : StationProbeBox B cap)
    (hτ : 0 < τ) (hs : cap ≤ min e.small (e.time/τ))
    {H : Harmonics} {C : ℝ} (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∀ {N : ℕ} {R : ℝ} {ι : Type} [Fintype ι] {f : P.box → ι → Bool → Amp},
    (∀ θ i s, Amplitude (f θ i s)) → StationVaryArray S P N R f →
    ∃ K : Set Amp, IsCompact (ampLp '' K) ∧ (∀ g ∈ K, Amplitude g) ∧
    ∀ L > (0:ℝ), ∃ ξ > (0:ℝ), ∀ θ : P.box, ∀ t ∈ Set.Icc 0 P.time, ∀ i s, ∀ g : Amp,
    StationLaunchGraph c ξ g (f θ i s) → Fields.FlightZeroMean g →
    let h := (S [(P.z θ.val,t)]).direct g
    Amplitude h ∧ Fields.FlightZeroMean h ∧ ∃ y ∈ K, normAmp (h-y) ≤ L⁻¹ := by
  intro P N R ι _ f hf hv
  obtain ⟨K, hCompact, hValid, hIdeal⟩ := stationLaunchCompact_ideal hF P hf hv
  obtain ⟨M, hM, hTransport⟩ := stationPrior_transport hF
  have hMpos := zero_lt_one.trans_le hM
  refine ⟨K, hCompact, hValid, ?_⟩
  intro L hL
  let ξ := L⁻¹/M
  have hξ : 0 < ξ := div_pos (inv_pos.mpr hL) hMpos
  have hBudget : M*ξ = L⁻¹ := mul_div_cancel₀ _ hMpos.ne'
  refine ⟨ξ, hξ, ?_⟩
  intro θ t ht i s g hg hMean h
  let T := S [(P.z θ.val,t)]
  have hDate : |t| ≤ τ := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans (half_le_self hτ.le)
  have hEquiv (U : Space3 ≃ₗᵢ[ℝ] Space3) {u : Amp} (hu : Amplitude u) :
      T.inverse (QG.Scalar.Laboratory.facePastRotateAmp U u) =ᵐ[volume]
        QG.Scalar.Laboratory.facePastRotateAmp U (T.inverse u) :=
    (A.rotations hS hτ hs θ.val θ.property θ.val θ.property t hDate U hu).2.1
  refine ⟨mapValid T.continuous.1 hg.1, stationLaunchMean T hEquiv hg.1 hMean,
    T.direct (f θ i s), hIdeal θ t ht i s, ?_⟩
  change normAmp (T.direct g - T.direct (f θ i s)) ≤ L⁻¹
  rw [← normCongr (mapSub T.continuous.1 hg.1 (hf θ i s))]
  have hDirect := ((hTransport θ).1 t ht).1.2 (g - f θ i s) (amplitude_sub hg.1 (hf θ i s))
  exact hDirect.1.trans ((mul_le_mul_of_nonneg_left hg.2.1 hMpos.le).trans_eq hBudget)

end QG.Scalar.Measurements.Stations
