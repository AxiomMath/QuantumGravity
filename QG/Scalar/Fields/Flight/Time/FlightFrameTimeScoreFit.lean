import QG.Scalar.Fields.Flight.Time.FlightFrameTimeScore
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeFitRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeArrival

/-! Fit a signed carrier expansion to the paired time score. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology ContDiff Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Measurements.Stations Metric

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4100000

attribute [local instance] flightFrameTopology frameTangentTopology

local notation "Time" => Param × ℝ
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In}

local notation "Poly" => MvPolynomial Axis ℂ

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}

local notation "View" => Param × ℝ × Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ
open Records

theorem FlightFrameTimeScreen.score_fit_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x) (s x) (η x) (w x) (u x)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (η x) (w x) (u x)) →
      ∀ {Y : Time → ℝ → Space3 → Space3 → Slots},
      (∀ i, FlightFrameTimeFit D (fun t l y p => Y t l y p i)) →
      ∃ v : Ξ → ℝ → ℂ, FlightFrameTimeRate K q R T 1 v ∧
      ∃ C ≥ (0:ℝ), ∀ x, ∀ t ∈ Icc 0 T,
        let y := flightFrameTimeFocus Q (q x,t)
        let Z := flightFrameTimeScore F (energyData c (B.z (q x).1)) V (W (q x).1)
          T (l x) (k x) (w x) (u x) t y.1.2
        ‖Z (Y y.1 (l x) y.2.1 y.2.2) - v x t‖ ≤ C * ((l x)⁻¹)^m := by
  intro W K D
  obtain ⟨δ, hδ, score⟩ := h.score_band hτ A hT hM
  obtain ⟨_, _, _, _, _, optics⟩ := h.optics hτ A
  obtain ⟨_, _, _, _, _, _, ⟨_, _, margin⟩, _, ⟨_, L, hL, flow⟩, _⟩ := h
  refine ⟨δ, hδ, ?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk hArrival Y hY
  have hLabels : ∀ x, 0 < η x ∧ η x ≤ 1 ∧ AmpCore c (energyData c (w x)) ∧
      AmpCore c (energyData c (u x)) ∧ normAmp (toAmp c (energyData c (w x))) ≤ M ∧
      normAmp (toAmp c (energyData c (u x))) ≤ M ∧
      ∃ z : amplitudeSpace, ‖z‖ = 1 ∧
        ‖ampLp (amplitude c.hbar (w x)) - (W (q x).1 0 z).val‖ ≤ η x ∧
        ‖ampLp (amplitude c.hbar (u x)) - (W (q x).1 0 (Complex.I • z)).val‖ ≤ η x ∧
        ∀ l' : ℝ, 3*l'^2+10 ≤ (s x)^2 →
          ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l'^2 ≤ ‖k‖ := by
    intro x
    obtain ⟨_, hη, hη', ⟨hw, hwM, _⟩, ⟨hu, huM, _⟩, hz⟩ := hArrival x
    exact ⟨hη, hη', hw, hu, hwM, huM, hz⟩
  let J := flightFrameTimeFocus Q
  have hJ : ∀ v ∈ K ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J v ∧ (J v).1 ∈ D := by
    intro v hv
    have hDate := optics v ⟨hv.1, hv.2.1, hv.2.2.trans hT.2⟩
    exact ⟨hDate.1, hDate.2.2.2.1⟩
  have hP : ∀ x, ∀ t ∈ Icc 0 T, let y := J (q x,t)
      ‖y.2.1‖ ≤ 1 ∧ 3/4 ≤ ‖y.2.2‖ ∧ ‖y.2.2‖ ≤ 1 := by
    intro x t ht y
    have hView := hq x
    have hDir : ‖(q x).2.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp hView.2.2.1
    have hy := (margin (q x).1 hView.1 t ⟨ht.1, ht.2.trans hT.2⟩
      (q x).2.1 hView.2.1).2.1
    refine ⟨?_, hp x, hp' x⟩
    change ‖(Q ((q x).1,t,(q x).2.1)).2 • (q x).2.2.1‖ ≤ 1
    simpa only [norm_smul, Real.norm_eq_abs, hDir, mul_one] using hy
  let Z (x : Ξ) (t : ℝ) : Slots → ℂ :=
    flightFrameTimeScore F (energyData c (B.z (q x).1)) V (W (q x).1)
      T (l x) (k x) (w x) (u x) t (J (q x,t)).1.2
  have hadd (x : Ξ) (t : ℝ) (a d : Slots) : Z x t (a+d) = Z x t a + Z x t d := by
    simp only [Z, flightFrameTimeScore, map_add, Complex.add_re, Complex.ofReal_add]
    ring
  have hsmul (x : Ξ) (t r : ℝ) (a : Slots) : Z x t (r • a) = (r:ℂ) * Z x t a := by
    simp only [Z, flightFrameTimeScore, ContinuousLinearMap.map_smul_of_tower, Complex.real_smul,
      Complex.re_ofReal_mul, Complex.ofReal_mul]
    ring
  have hL₀ : 0 ≤ L := zero_le_one.trans hL
  have hBound (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) (a d : Slots) :
      ‖Z x t a - Z x t d‖ ≤ (2 * L * M) * ‖a-d‖ := by
    have hSub : Z x t (a-d) = Z x t a - Z x t d := by
      apply eq_sub_of_add_eq
      rw [← hadd, sub_add_cancel]
    rw [← hSub]
    let y := J (q x,t)
    have hDate : |y.1.2| ≤ τ / 2 := abs_le.mpr (hJ (q x,t) ⟨hq x, ht⟩).2.2
    have hFlow := (flow (q x).1 (hq x).1).2 y.1.2 hDate (hl x)
    let read (f : Label) : Readout :=
      flightFrameTimeTest F (energyData c (B.z (q x).1)) (energyData c f)
        (flightFrameTimeCut c (l x)) V (W (q x).1) y.1.2
    have hRead (f : Label) (hf : AmpCore c (energyData c f))
        (hfM : normAmp (toAmp c (energyData c f)) ≤ M) :
        |(read f (a-d)).re| ≤ L * M * ‖a-d‖ := by
      have hOp : ‖read f‖ ≤ L * M :=
        (hFlow.1 _ hf).trans (mul_le_mul_of_nonneg_left hfM hL₀)
      exact (Complex.abs_re_le_norm _).trans (((read f).le_opNorm (a-d)).trans
        (mul_le_mul_of_nonneg_right hOp (norm_nonneg _)))
    obtain ⟨_, _, hw, hu, hwM, huM, _⟩ := hLabels x
    let φ : ℂ := fourier (k x) (t : AddCircle T)
    have hφ : ‖φ‖ = 1 := Circle.norm_coe _
    change ‖φ * ((((read (w x) (a-d)).re : ℝ) : ℂ) +
      Complex.I * (((read (u x) (a-d)).re : ℝ) : ℂ))‖ ≤ _
    rw [norm_mul, hφ, one_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    calc
      _ ≤ L * M * ‖a-d‖ + L * M * ‖a-d‖ := add_le_add (hRead _ hw hwM) (hRead _ hu huM)
      _ = _ := by ring
  let reflect (v : View) : View := (v.1,v.2.1,v.2.2.1,-v.2.2.2)
  have hReflect (v : View) (hv : v ∈ K) : reflect v ∈ K := by
    refine ⟨hv.1, hv.2.1, hv.2.2.1, ?_, ?_⟩
    · exact mem_closedBall_zero_iff.mpr (by
        simpa only [reflect, norm_neg] using mem_closedBall_zero_iff.mp hv.2.2.2.1)
    · change (1:ℝ)/2 ≤ ‖-v.2.2.2‖
      rw [norm_neg]
      exact hv.2.2.2.2
  let flip (v : View × ℝ) : View × ℝ := (reflect v.1,v.2)
  have hFlip : ContDiff ℝ ∞ flip := by dsimp [flip, reflect]; fun_prop
  have hFlip₂ (v : View × ℝ) : flip (flip v) = v := by
    rcases v with ⟨⟨θ,r,d,p⟩,t⟩
    simp only [flip, reflect, neg_neg]
  have hCarrier (i : Component) (z : ℂ) (P : Poly) (sign : Bool) :
      FlightFrameTimeRate K q R T 1 (fun x t =>
        let y := J (q x,t)
        Z x t (Pi.single i (z • flightFrameTimeCarrier (l x) y.2.1
          (if sign then -y.2.2 else y.2.2) P))) := by
    cases sign
    · simpa only [Bool.false_eq_true, ite_false] using
        score q l s η R k w u hq hp hp' hl hR hScale hk hLabels i z P
    · have hNeg := score (reflect ∘ q) l s η R k w u (fun x => hReflect _ (hq x))
        (fun x => by simpa only [Function.comp_apply, reflect, norm_neg] using hp x)
        (fun x => by simpa only [Function.comp_apply, reflect, norm_neg] using hp' x)
        hl hR hScale hk hLabels i z P
      refine ⟨hNeg.1, ?_⟩
      -- Pull the test back through the same sign change as the carrier.
      intro f hf hfSupport
      obtain ⟨C, hC, hC'⟩ := hNeg.2 (f ∘ flip)
        (fun v hv => (hf (flip v) ⟨hReflect _ hv.1, hv.2⟩).comp v hFlip.contDiffAt)
        (fun v hv => hfSupport (reflect v) (hReflect _ hv))
      refine ⟨C, hC, fun x => ?_⟩
      simpa only [Function.comp_apply, show ∀ t, flip (reflect (q x),t) = (q x,t) from
        fun t => hFlip₂ (q x,t), flightFrameTimeFocus, reflect, J, Z, ite_true] using hC' x
  exact flight_frame_time_fit_rate hq hR hT.1 hl m hJ hP Z hadd hsmul
    (by positivity : 0 ≤ 2 * L * M) hBound hCarrier hY

theorem FlightFrameTimeScreen.score_fit (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) (j : ℕ) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    let D := closedBall center B.r ×ˢ Icc (-(τ/2)) (τ/2)
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, FlightFrameTimeArrival F (energyData c (B.z (q x).1)) τ (W (q x).1 0)
        j M (s x) (η x) (w x) (u x)) →
      ∀ {Y : Time → ℝ → Space3 → Space3 → Slots},
      (∀ i, FlightFrameTimeFit D (fun t l y p => Y t l y p i)) →
      ∃ v : Ξ → ℝ → ℂ, FlightFrameTimeRate K q R T 1 v ∧
      ∃ C ≥ (0:ℝ), ∀ x, ∀ t ∈ Icc 0 T,
        let y := flightFrameTimeFocus Q (q x,t)
        let Z := flightFrameTimeScore F (energyData c (B.z (q x).1)) V (W (q x).1)
          T (l x) (k x) (w x) (u x) t y.1.2
        ‖Z (Y y.1 (l x) y.2.1 y.2.2) - v x t‖ ≤ C * ((l x)⁻¹)^m := by
  intro W K D
  obtain ⟨δ,hδ,bound⟩ := h.score_fit_band hτ A hT hM j
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk
  exact bound q l s η R k w u hq hp hp' hl hR hScale (fun x => Or.inl (hk x))

end QG.Scalar.Fields
