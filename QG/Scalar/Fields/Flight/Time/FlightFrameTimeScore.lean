import QG.Scalar.Fields.Flight.Ward.FlightFrameWardEligible
import QG.Scalar.Fields.Flight.Time.FlightFrameTimePaired
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEchoAll

/-! The paired real readout has a first-order time-integral rate. -/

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
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "Mat" => Matrix Component Component ℂ
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Factor" => (FrameOp) × (FrameOp)

open scoped InnerProductSpace SchwartzMap
open Canonical.Null

set_option backward.isDefEq.respectTransparency false

local notation "Cut" => amplitudeSpace →L[ℝ] RealFrameAmbient

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param}
  {B : SeedBox e hχ b τ center} {ε cap : ℝ} {O : Set Param}
  {Q : Param × QuotientPoint → QuotientPoint} {V : In} {U : Out}

local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Width" => Matrix Axis Axis ℂ
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {F : EinsteinFlow c} {n m : ℕ} {I : Set (Time)}
  {p : Time → Function3} {g : Fin n → Param → ℝ → Factor}
  {G : Component → Component → Fin (n+1) → Time → Symbol}


local notation "View" => Param × ℝ × Space3 × Space3
local notation "Phase" => Space3 × Space3
local notation "Readout" => (Slots) →L[ℂ] ℂ
open Records

open private time_carrier_coeff from QG.Scalar.Fields.Flight.Time.FlightFrameTimeCarrier

def flightFrameTimeScore (F : EinsteinFlow c) (x : Amp) (V : In) (W : ℝ → FrameOp)
    (T l : ℝ) (k : ℤ) (w u : Label) (s t : ℝ) (v : Slots) : ℂ :=
  let Z := fun f => flightFrameTimeTest F x (energyData c f) (flightFrameTimeCut c l) V W t v
  (fourier k (s : AddCircle T) : ℂ) * (((Z w).re : ℂ) + Complex.I * ((Z u).re : ℂ))

theorem FlightFrameTimeScreen.score_band (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, FlightFrameWardEligible F V B Q W m (q x).1 δ T (k x) (s x) (η x) (w x) (u x)) →
      (∀ x, 0 < η x ∧ η x ≤ 1 ∧ AmpCore c (energyData c (w x)) ∧
        AmpCore c (energyData c (u x)) ∧ normAmp (toAmp c (energyData c (w x))) ≤ M ∧
        normAmp (toAmp c (energyData c (u x))) ≤ M ∧
        ∃ z : amplitudeSpace, ‖z‖ = 1 ∧
          ‖ampLp (amplitude c.hbar (w x)) - (W (q x).1 0 z).val‖ ≤ η x ∧
          ‖ampLp (amplitude c.hbar (u x)) - (W (q x).1 0 (Complex.I • z)).val‖ ≤ η x ∧
          ∀ l' : ℝ, 3*l'^2+10 ≤ (s x)^2 →
            ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l'^2 ≤ ‖k‖) →
      ∀ (a : Component) (z : ℂ) (P : Poly),
      FlightFrameTimeRate K q R T 1 (fun x t =>
        let y := flightFrameTimeFocus Q (q x,t)
        flightFrameTimeScore F (energyData c (B.z (q x).1)) V (W (q x).1)
          T (l x) (k x) (w x) (u x) t y.1.2
          (Pi.single a (z • flightFrameTimeCarrier (l x) y.2.1 y.2.2 P))) := by
  intro W K
  obtain ⟨δ,hδ,integral⟩ := h.integral_rate_band hτ A hT hM
  have hK : IsCompact K := (h.optics hτ A).1
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk hLabels a z P
  let y (x : Ξ) (t : ℝ) := flightFrameTimeFocus Q (q x,t)
  let v (x : Ξ) (t : ℝ) : Slots :=
    Pi.single a (flightFrameTimeCarrier (l x) (y x t).2.1 (q x).2.2.2 P)
  let read (f : Label) (x : Ξ) (t : ℝ) : ℂ :=
    flightFrameTimeTest F (energyData c (B.z (q x).1)) (energyData c f)
      (flightFrameTimeCut c (l x)) V (W (q x).1) (y x t).1.2 (v x t)
  let U (x : Ξ) (t : ℝ) := read (w x) x t
  let V₀ (x : Ξ) (t : ℝ) := read (u x) x t
  let φ (x : Ξ) (t : ℝ) : ℂ := fourier (k x) (t : AddCircle T)
  let Near (x : Ξ) : Prop := (s x)^2 ≤ 3*(l x)^2+10 ∧
    FlightFrameWardBand δ T (k x) (s x) (l x)
  have hφ (x : Ξ) : ContinuousOn (φ x) (Icc 0 T) :=
    ((map_continuous (fourier (k x))).comp (AddCircle.continuous_mk' T)).continuousOn
  have hφ₁ (x : Ξ) (t : ℝ) : ‖φ x t‖ = 1 := Circle.norm_coe _
  have hListen (f : Label) (x : Ξ) (j : ℤ) (t : ℝ) :
      flightFrameTimeListen F (energyData c (B.z (q x).1)) (energyData c f)
        V (flightFrameTimeUndo p (pilotGrazingCorrections g) (q x).1) Q (q x) T (l x) j t (v x t) =
        (fourier j (t : AddCircle T) : ℂ) * read f x t := by
    simp only [flightFrameTimeListen,smul_apply,smul_eq_mul,
      read,W,y,flightFrameTimeFocus]
  simp only [v,y] at hListen
  obtain ⟨B₀,hB₀,coeffBound⟩ := time_carrier_coeff P
  have hB₀' := zero_le_one.trans hB₀
  obtain ⟨_,_,atZero⟩ := integral P.totalDegree hB₀' (fun _ => 0)
    (fun _ _ => contDiffAt_const) (fun _ _ => by simp)
  have hReadCont (f : Ξ → Label) (hf : ∀ x, AmpCore c (energyData c (f x)))
      (hfM : ∀ x, normAmp (toAmp c (energyData c (f x))) ≤ M) (x : Ξ) :
      ContinuousOn (read (f x) x) (Icc 0 T) := by
    have hz₀ : (0:ℝ)^2 ≤ 3*(l x)^2+10 := by
      rw [zero_pow (by decide : (2:ℕ) ≠ 0)]
      positivity
    have hBase := (atZero (q x) (hq x) (l x) (hl x) 0 hz₀ 0
      (Or.inl (Or.inl le_rfl)) (hf x) (hfM x) P le_rfl coeffBound a).1
    simpa only [hListen,fourier_zero,one_mul] using hBase
  have hwCore (x : Ξ) : AmpCore c (energyData c (w x)) := (hLabels x).2.2.1
  have huCore (x : Ξ) : AmpCore c (energyData c (u x)) := (hLabels x).2.2.2.1
  have hwM (x : Ξ) : normAmp (toAmp c (energyData c (w x))) ≤ M := (hLabels x).2.2.2.2.1
  have huM (x : Ξ) : normAmp (toAmp c (energyData c (u x))) ≤ M := (hLabels x).2.2.2.2.2.1
  have hU (x : Ξ) : ContinuousOn (U x) (Icc 0 T) := hReadCont w hwCore hwM x
  have hV₀ (x : Ξ) : ContinuousOn (V₀ x) (Icc 0 T) := hReadCont u huCore huM x
  obtain ⟨D,hD,echo⟩ := h.echo_both hτ hM P
  have hPair (x : Ξ) (t : ℝ) (ht : t ∈ Icc 0 T) :
      ‖U x t - Complex.I * V₀ x t‖ ≤ (2*D)*((R x)⁻¹)^1 ∧
        (¬ Near x → ‖U x t + Complex.I * V₀ x t‖ ≤ (2*D)*((R x)⁻¹)^1) := by
    obtain ⟨hη,hη',hw,hu,hw',hu',v₀,hv₀,hNearW,hNearU,hShell⟩ := hLabels x
    have hEcho := echo (q x) (hq x) (hp x) (hp' x) (l x) (hl x)
      t ⟨ht.1,ht.2.trans hT.2⟩ a hv₀ hη hη' hw hu hw' hu' hNearW hNearU
    have hCost : D * (η x + ((l x)⁻¹)^m) ≤ (2*D)*((R x)⁻¹)^1 := calc
      _ ≤ D * (2*(R x)⁻¹) := mul_le_mul_of_nonneg_left (hScale x) hD
      _ = _ := by rw [pow_one]; ring
    have hMinus : ‖U x t - Complex.I * V₀ x t‖ ≤ D*(η x+((l x)⁻¹)^m) := by
      simpa only [U,V₀,read,v,W,y,flightFrameTimeFocus] using hEcho.1
    refine ⟨hMinus.trans hCost,fun hFar => ?_⟩
    have hPlus : ‖U x t + Complex.I * V₀ x t‖ ≤ D*(η x+((l x)⁻¹)^m) := by
      by_cases hs : (s x)^2 ≤ 3*(l x)^2+10
      · have hb : ¬FlightFrameWardBand δ T (k x) (s x) (l x) :=
          fun hBand => hFar ⟨hs,hBand⟩
        obtain ⟨high,low,z',hz',hw₀,hu₀,support⟩ :=
          (hk x).resolve_left (fun hLow => hb (Or.inl hLow))
        have hWide : 4*((s x)^2+10) < (l x)^2 :=
          lt_of_not_ge (fun hNarrow => hb (Or.inr ⟨high,hNarrow⟩))
        have hSupport : ∀ᵐ r ∂volume, frameRep z'.val r ≠ 0 → ‖r‖ ≤ (l x)^2/4 := by
          filter_upwards [support] with r hr hn
          linarith only [hr hn,hWide]
        have hLow := echo (q x) (hq x) (hp x) (hp' x) (l x) (hl x)
          t ⟨ht.1,ht.2.trans hT.2⟩ a hz' hη hη' hw hu hw' hu' hw₀ hu₀
        simpa only [U,V₀,read,v,W,y,flightFrameTimeFocus] using
          hLow.2 (Or.inr ⟨low,hSupport⟩)
      have hSupport := hShell (l x) (le_of_lt (lt_of_not_ge hs))
      simpa only [U,V₀,read,v,W,y,flightFrameTimeFocus] using hEcho.2 (Or.inl hSupport)
    exact hPlus.trans hCost
  have hD₂ : 0 ≤ 2*D := mul_nonneg zero_le_two hD
  have hDialed : FlightFrameTimeRate K q R T 1 (fun x t => φ x t * (U x t + Complex.I * V₀ x t)) := by
    refine FlightFrameTimeRate.of_split hK hq hT.1 hR Near
      (fun x => (hφ x).mul ((hU x).add (continuousOn_const.mul (hV₀ x)))) ?_ hD₂ ?_
    · intro f hf hs
      obtain ⟨C,hC,price⟩ := integral P.totalDegree hB₀' f hf hs
      refine ⟨4*C,mul_nonneg (by norm_num) hC,?_⟩
      intro x hx
      have hPrice (d : Label) (hd : AmpCore c (energyData c d))
          (hdM : normAmp (toAmp c (energyData c d)) ≤ M) :
          ‖∫ t in (0:ℝ)..T, f (q x,t) * (φ x t * read d x t)‖ ≤ C*((l x)⁻¹)^m := by
        have hBound := (price (q x) (hq x) (l x) (hl x) (s x) hx.1 (k x) hx.2
          hd hdM P le_rfl coeffBound a).2
        simpa only [hListen,φ] using hBound
      have hCont : ContinuousOn f (K ×ˢ Icc 0 T) :=
        fun r hr => (hf r hr).continuousAt.continuousWithinAt
      have hSlice : ContinuousOn (fun t => f (q x,t)) (Icc 0 T) :=
        hCont.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨hq x,ht⟩)
      have hIntU : IntervalIntegrable (fun t => f (q x,t) * (φ x t * U x t)) volume 0 T :=
        (hSlice.mul ((hφ x).mul (hU x))).intervalIntegrable_of_Icc hT.1.le
      have hIntV : IntervalIntegrable (fun t => f (q x,t) * (φ x t * V₀ x t)) volume 0 T :=
        (hSlice.mul ((hφ x).mul (hV₀ x))).intervalIntegrable_of_Icc hT.1.le
      have hSplit (t : ℝ) : f (q x,t) * (φ x t * (U x t + Complex.I * V₀ x t)) =
          f (q x,t) * (φ x t * U x t) + Complex.I * (f (q x,t) * (φ x t * V₀ x t)) := by
        ring
      simp_rw [hSplit]
      rw [intervalIntegral.integral_add hIntU (hIntV.const_mul _),intervalIntegral.integral_const_mul]
      have hPriceU := hPrice (w x) (hwCore x) (hwM x)
      have hPriceV := hPrice (u x) (huCore x) (huM x)
      calc
        _ ≤ C*((l x)⁻¹)^m + C*((l x)⁻¹)^m := by
          refine (norm_add_le _ _).trans (add_le_add hPriceU ?_)
          simpa only [norm_mul,Complex.norm_I,one_mul] using hPriceV
        _ = (2*C)*((l x)⁻¹)^m := by ring
        _ ≤ (2*C)*(2*(R x)⁻¹) :=
          mul_le_mul_of_nonneg_left
            ((le_add_of_nonneg_left (hLabels x).1.le).trans (hScale x))
            (mul_nonneg zero_le_two hC)
        _ = _ := by rw [pow_one]; ring
    · intro x hx t ht
      simpa only [norm_mul,hφ₁,one_mul] using (hPair x t ht).2 hx
  have hRate := FlightFrameTimeRate.paired hK hq hT.1 hR hU hV₀ hφ hφ₁ hDialed
    hD₂ (fun x t ht => (hPair x t ht).1) z
  simpa only [flightFrameTimeScore,Pi.single_smul',map_smul,smul_eq_mul,
    U,V₀,φ,read,v,y,flightFrameTimeFocus] using hRate

theorem FlightFrameTimeScreen.score (h : FlightFrameTimeScreen F V B Q m I p g G)
    (hτ : 0 < τ) (A : StationOpticalPair B (2*b) ε cap O Q)
    {T : ℝ} (hT : T ∈ Ioc 0 b) {M : ℝ} (hM : 0 ≤ M) :
    let W := flightFrameTimeUndo p (pilotGrazingCorrections g)
    let K := flightFrameTimeViews (closedBall center B.r) b
    ∃ δ > (0:ℝ), ∀ {Ξ : Type} (q : Ξ → View) (l s η R : Ξ → ℝ) (k : Ξ → ℤ)
      (w u : Ξ → Label),
      (∀ x, q x ∈ K) → (∀ x, 3/4 ≤ ‖(q x).2.2.2‖) → (∀ x, ‖(q x).2.2.2‖ ≤ 1) →
      (∀ x, 2 ≤ l x) → (∀ x, 1 ≤ R x) → (∀ x, η x + ((l x)⁻¹)^m ≤ 2 * (R x)⁻¹) →
      (∀ x, 0 ≤ k x ∨ |dialCenteredFreq T (k x)| < δ*(1+(s x)^2)) →
      (∀ x, 0 < η x ∧ η x ≤ 1 ∧ AmpCore c (energyData c (w x)) ∧
        AmpCore c (energyData c (u x)) ∧ normAmp (toAmp c (energyData c (w x))) ≤ M ∧
        normAmp (toAmp c (energyData c (u x))) ≤ M ∧
        ∃ z : amplitudeSpace, ‖z‖ = 1 ∧
          ‖ampLp (amplitude c.hbar (w x)) - (W (q x).1 0 z).val‖ ≤ η x ∧
          ‖ampLp (amplitude c.hbar (u x)) - (W (q x).1 0 (Complex.I • z)).val‖ ≤ η x ∧
          ∀ l' : ℝ, 3*l'^2+10 ≤ (s x)^2 →
            ∀ᵐ k ∂volume, frameRep z.val k ≠ 0 → 3*l'^2 ≤ ‖k‖) →
      ∀ (a : Component) (z : ℂ) (P : Poly),
      FlightFrameTimeRate K q R T 1 (fun x t =>
        let y := flightFrameTimeFocus Q (q x,t)
        flightFrameTimeScore F (energyData c (B.z (q x).1)) V (W (q x).1)
          T (l x) (k x) (w x) (u x) t y.1.2
          (Pi.single a (z • flightFrameTimeCarrier (l x) y.2.1 y.2.2 P))) := by
  intro W K
  obtain ⟨δ,hδ,score⟩ := h.score_band hτ A hT hM
  refine ⟨δ,hδ,?_⟩
  intro Ξ q l s η R k w u hq hp hp' hl hR hScale hk
  exact score q l s η R k w u hq hp hp' hl hR hScale (fun x => Or.inl (hk x))

end QG.Scalar.Fields
