import QG.Scalar.Fields.Flight.Instruments.FlightSeedImage
import QG.Scalar.Fields.Flight.Instruments.FlightSpherical
import QG.Scalar.Fields.Flight.Instruments.FlightAxialPair

/-! Uniform Weyl lines at the actual signed dates of a registered prior. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Witness Recognition QG.Scalar.Laboratory QG.Approximation
open QG.Scalar.Integration QG.Scalar.Dynamics.Einstein QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

/-- Vanishing of the complex pairing against every spherical centre. -/
def FlightZeroMean (f : Amp) : Prop :=
  ∀ a : Amp, Amplitude a → (∀ (R : QG.Scalar.Binding.VacancyRotation) g, Amplitude g →
    pairAmp a (facePastRotateAmp R.val g) = pairAmp a g) → pairAmp a f = 0

theorem flight_tensor_mean {f : Amp} (hf : ∀ᵐ k ∂volume, f k sc = 0) :
    FlightZeroMean f :=
  fun _ ha h => flight_axial_pair ha h hf

/-- Compact returned labels and the signed comparison on every
zero-mean Weyl line, on the same family of true marked dates. -/
def FlightLines {c : Constants} {x : Realized c} (w : Field x)
    (S : History → Tangent) {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
    {b τ : ℝ} {p : Param} (B : SeedBox e hχ b τ p) (K : Set Amp) : Prop :=
  let α := ↥(Metric.closedBall p B.r) × ↥(Icc (-τ) τ)
  let A := fun (i : α) => (S [(B.z i.1.val,i.2.val)]).inverse
  IsCompact (ampLp '' {a : Amp | ∃ i f, f ∈ K ∧ a = A i f}) ∧
  ∀ (t : ℝ) (V : Set x.H.E), IsCompact V → ∀ ε > (0:ℝ), ∀ᶠ l in atTop,
    ∀ i : α, ∀ f ∈ K, FlightZeroMean f → ∀ v ∈ V,
      let W := (faceFlight w (B.z i.1.val) l i.2.val).pull (unitaryOp (w.W (dilate l (t • f))))
      let R := unitaryOp (x.F.D (A i (t • f)))
      ‖W v - R v‖ ≤ ε ∧ ‖W.adjoint v - R.adjoint v‖ ≤ ε

private theorem line_intervals {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hValid : ∀ f ∈ K, Amplitude f) :
    ∃ J : ℕ → Set Amp, (∀ j, IsCompact (ampLp '' J j)) ∧
      (∀ j f, f ∈ J j → Amplitude f) ∧ ∀ t : ℝ, ∃ j, ∀ f ∈ K, t • f ∈ J j := by
  let J := fun j : ℕ => {g : Amp | ∃ f ∈ K, ∃ t ∈ Icc (-(j:ℝ)) (j:ℝ), g = t • f}
  refine ⟨J,?_,?_,?_⟩
  · intro j
    let F := fun p : ℝ × RealFrameAmbient => (p.1 : ℂ) • p.2
    have hc : Continuous F := (Complex.continuous_ofReal.comp continuous_fst).smul continuous_snd
    have he : ampLp '' J j = F '' ((Icc (-(j:ℝ)) (j:ℝ)) ×ˢ (ampLp '' K)) := by
      ext v
      constructor
      · rintro ⟨_,⟨f,hf,t,ht,rfl⟩,rfl⟩
        exact ⟨(t,ampLp f),⟨ht,mem_image_of_mem _ hf⟩,(ampLp_smul t (hValid f hf)).symm⟩
      · rintro ⟨⟨t,v⟩,⟨ht,⟨f,hf,rfl⟩⟩,rfl⟩
        exact ⟨t • f,⟨f,hf,t,ht,rfl⟩,ampLp_smul t (hValid f hf)⟩
    rw [he]
    exact (isCompact_Icc.prod hK).image hc
  · rintro _ _ ⟨f,hf,t,_,rfl⟩
    exact line_valid (hValid f hf) t
  · intro t
    obtain ⟨j,hj⟩ := exists_nat_gt |t|
    exact ⟨j,fun f hf => ⟨f,hf,t,abs_le.mp hj.le,rfl⟩⟩

/-- Both requirements of the bounded matrix comparison follow from
the registered physical data on arbitrary compact valid test sets. -/
theorem flight_registered_lines {c : Constants} {r₀ cap horizon : ℝ}
    (D : RegisteredSlab c r₀ cap horizon) {P : WeightedAxes} {m : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c)) (p : CutPlan F.finalLaws P m)
    (o : OperatingData completedHilbert)
    (orders : RegisteredCutOrders (D.final F p o))
    (low : NewtonLowSquare (D.factors F p o) completedSectors
      (Barriers.threshold c (D.e.bound * D.e.small)))
    (marks : ∀ U, Canonical.GoodFamily (D.background F p o) U →
      ExtractedMarks (D.field F p o) (D.background F p o) D.S
        (D.factors F p o) completedSectors U)
    {χ : Test} (hχ : Completion χ) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {b : ℝ} {u : Param}
      (B : SeedBox (D.background F p o) hχ b τ u) {δ : ℝ}, δ ≤ d → StationProbeBox B δ →
      ∀ K : Set Amp, IsCompact (ampLp '' K) → (∀ f ∈ K, Amplitude f) →
        FlightLines (D.field F p o) D.S B K := by
  obtain ⟨d,hd,hBox⟩ := flight_registered_spherical D F p o orders low marks hχ hτ
  refine ⟨d,hd,?_⟩
  intro b u B δ hδ A K hK hValid
  obtain ⟨J,hJ,hj,hCover⟩ := line_intervals hK hValid
  obtain ⟨a,ha,_,hRot,hFit⟩ := hBox B hδ A J hJ hj
  constructor
  · apply flight_seed_image (D.field F p o) D.S (L₀ := completedSectors) rfl B hK hValid
    intro ε hε
    obtain ⟨j,hj⟩ := hCover 1
    let v := completedSectors.vac
    obtain ⟨l,hl,h⟩ := ((eventually_gt_atTop (0:ℝ)).and
      (hFit j {v} isCompact_singleton ε hε)).exists
    refine ⟨l,hl,?_⟩
    intro i f hf
    have hmem := hj f hf
    rw [one_smul] at hmem
    exact ⟨-2*l*(pairAmp (a l i) f).im,(h i f hmem v (mem_singleton _)).1⟩
  · intro t V hV ε hε
    obtain ⟨j,hj⟩ := hCover t
    filter_upwards [hFit j V hV ε hε] with l h i f hf hm v hv
    have h0 : pairAmp (a l i) (t • f) = 0 := by
      rw [← Complex.coe_smul,pair_smul_right,hm _ (ha l i) (hRot l i),mul_zero]
    simpa only [h0,Complex.zero_im,mul_zero,cis,Complex.ofReal_zero,Complex.exp_zero,one_smul]
      using h i (t • f) (hj f hf) v hv

end QG.Scalar.Fields
