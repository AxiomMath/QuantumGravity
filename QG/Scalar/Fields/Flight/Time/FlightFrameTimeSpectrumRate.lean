import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJointObserve
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBandRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBudgetRate

/-! Paired spectra give the physical time rate from the polynomial packet rates. -/

noncomputable section

open Set MeasureTheory
open scoped Topology ContDiff InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4500000

local notation "Slot" => Component ⊕ AuxiliarySlot

variable {c : Constants} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {y : E → Amp}

theorem flight_frame_time_spectrum_rate (B : StationaryEnergy c)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hy : ∀ t ∈ I, inBall B.radius (y t) ∧ SmoothEnergy (y t))
    (hc : ∀ m, ContDiffOn ℝ ∞ (coordinates m ∘ y) I) (i : Slot) (j : ℕ)
    {T : ℝ} (hT : 0 < T) :
    ∃ p₀ : ℕ, ∀ {p m : ℕ}, p₀ ≤ p → ∀ {ρ S D}, FlightFrameTimeBudget p j m ρ S D →
    ∀ {U Ξ : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
      {L : Set U} {r : Ξ → U} {s : Ξ → ℝ}, IsCompact L → (∀ x, r x ∈ L) →
    (∀ x, S ≤ s x) → ∀ {M : ℝ}, 0 ≤ M →
    ∀ (q : Ξ → ℝ → E) (v w : Ξ → ℝ → Amp) (z : Ξ → ℝ → Space3) (φ : Ξ → ℝ → ℂ),
    (∀ x, MapsTo (q x) (Icc 0 T) K) → (∀ x, ContinuousOn (q x) (Icc 0 T)) →
    (∀ x, ContinuousOn (z x) (Icc 0 T)) → (∀ x, ContinuousOn (φ x) (Icc 0 T)) →
    (∀ x t, ‖φ x t‖ = 1) →
    let data := fun u : Ξ → ℝ → Amp => ∀ x,
      ContinuousOn (coordinates 2 ∘ u x) (Icc 0 T) ∧
      ∀ t ∈ Icc 0 T, AmpCore c (u x t) ∧ xNorm 17 (u x t) ≤ M * (s x)^36 ∧
        normAmp (weightedAmp (toAmp c (u x t)) (fun k => (bracket k)⁻¹ ^ (j+2))) ≤
          M * (ρ (s x) + ((s x)⁻¹)^(2*(j+1)))
    data v → data w →
    ∀ a : Option Axis,
    let H := {ξ : Space3 // 2 ≤ flightFrameTimeWidth ξ}
    let l := fun u : Ξ × H => flightFrameTimeWidth u.2.val
    let R := fun u : Ξ × H => ((ρ (s u.1) + ((l u)⁻¹)^m) / 2)⁻¹
    let P := fun u : Ξ × H => ((l u)^2)⁻¹ • u.2.val
    let g := fun (f : Ξ → ℝ → Amp) x t b =>
      flightFrameTimeGradient B i (y (q x t)) b (coordinates 2 (f x t))
    (∀ (A : MvPolynomial Axis ℂ) (b : Axis),
      FlightFrameTimeRate L (fun u : Ξ × H => r u.1) R T 1 (fun u t =>
        let C := flightFrameTimePrimitiveOp b (l u) (flightFrameTimeCarrier (l u) (z u.1 t) (P u) A)
        ((((s u.1)^36:ℝ):ℂ)*(l u:ℂ))⁻¹ * φ u.1 t *
          (⟪C,g v u.1 t b⟫_ℂ + Complex.I * ⟪C,g w u.1 t b⟫_ℂ))) →
    FlightFrameTimeRate L r s T j (fun x t =>
      let f := fun u => (flightFrameTimeAxis a (flightFrameTimeValue B i (y (q x t)) u) (z x t) : ℂ)
      φ x t * (f (v x t) + Complex.I * f (w x t))) := by
  obtain ⟨p₀, C, hC, D₀, hD₀, observe⟩ :=
    flight_frame_time_joint_observe B hI hK hKI hy hc i (j+1) hT
  refine ⟨p₀, ?_⟩
  intro p m hp ρ S D budget U Ξ _ _ L r s hL hr hs M hM q v w z φ hq hqCont hz hφCont hφ
    data hv hw a H l R P g hTest
  have hsTwo (x : Ξ) : 2 ≤ s x := budget.1.trans (hs x)
  have hsPos (x : Ξ) : 0 < s x := zero_lt_two.trans_le (hsTwo x)
  have hρ (x : Ξ) : ρ (s x) ∈ Ioc (0:ℝ) 1 := (budget.2.2 (s x) (hs x)).1
  let X (x : Ξ) := M * (s x)^36
  let Y (x : Ξ) := M * (ρ (s x) + ((s x)⁻¹)^(2*(j+1)))
  have hX (x : Ξ) : 0 ≤ X x := by dsimp [X]; positivity
  have hY (x : Ξ) : 0 ≤ Y x :=
    mul_nonneg hM (add_nonneg (hρ x).1.le (pow_nonneg (inv_nonneg.mpr (hsPos x).le) _))
  choose d e hd he observePair using fun x =>
    observe (hX x) (hY x) (hq x) (hqCont x) (hv x) (hw x)
  have hObserve (x : Ξ) := observePair x a (z x) (hz x)
  let value (x : Ξ) (t : ℝ) : ℂ :=
    let f := fun u => (flightFrameTimeAxis a (flightFrameTimeValue B i (y (q x t)) u) (z x t) : ℂ)
    φ x t * (f (v x t) + Complex.I * f (w x t))
  let band (x : Ξ) (t : ℝ) (ξ : Space3) : ℂ :=
    φ x t * (flightFrameTimeObserve a (z x t) (d x t) ξ +
      Complex.I * flightFrameTimeObserve a (z x t) (e x t) ξ)
  have hValue (x : Ξ) : ContinuousOn (value x) (Icc 0 T) :=
    (hφCont x).mul (hObserve x).1
  have hBand (x : Ξ) (ξ : Space3) : ContinuousOn (fun t => band x t ξ) (Icc 0 T) :=
    (hφCont x).mul ((hObserve x).2.1 ξ)
  refine budget.rate hs value band ((radialAngularFactor / flightFrameTimeVolume : ℝ) : ℂ)
    hValue ?_ ?_
  · intro f hf _
    have hCont : ContinuousOn f (L ×ˢ Icc 0 T) :=
      fun u hu => (hf u hu).continuousAt.continuousWithinAt
    obtain ⟨A₀, hA₀⟩ := (hL.prod isCompact_Icc).exists_bound_of_continuousOn hCont
    let A := max A₀ 0
    have hA : 0 ≤ A := le_max_right _ _
    refine ⟨D₀ * A * M, by positivity, ?_⟩
    intro x J
    let test (t : ℝ) := f (r x,t) * φ x t
    have hTestCont : ContinuousOn test (Icc 0 T) :=
      (hCont.comp (continuousOn_const.prodMk continuousOn_id)
        (fun t ht => ⟨hr x, ht⟩)).mul (hφCont x)
    have hTestBound (t : ℝ) (ht : t ∈ Icc 0 T) : ‖test t‖ ≤ A := by
      dsimp only [test]
      rw [norm_mul, hφ, mul_one]
      exact (hA₀ (r x,t) ⟨hr x, ht⟩).trans (le_max_left _ _)
    obtain ⟨_, hRead, hGlobal, hLocal⟩ := (hObserve x).2.2 test hTestCont hA hTestBound
    refine ⟨?_, ?_, ?_⟩
    · simpa only [value, band, test, J, ← mul_assoc] using hRead
    · intro ξ
      simpa only [band, test, J, X, ← mul_assoc] using hGlobal ξ
    · intro ξ
      calc
        ‖J ξ‖ ≤ D₀ * A * Y x * (1+‖ξ‖)^p₀ := by
          simpa only [band, test, J, ← mul_assoc] using hLocal ξ
        _ ≤ D₀ * A * Y x * (1+‖ξ‖)^p :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg ξ)) hp)
            (mul_nonneg (mul_nonneg hD₀ hA) (hY x))
        _ = _ := by dsimp [Y]; ring
  · have hl (u : Ξ × H) : 2 ≤ l u := u.2.property
    have hlPos (u : Ξ × H) : 0 < l u := zero_lt_two.trans_le (hl u)
    have hR (u : Ξ × H) : 1 ≤ R u := by
      have hPow : ((l u)⁻¹)^m ≤ 1 :=
        pow_le_one₀ (inv_nonneg.mpr (hlPos u).le)
          ((inv_le_one₀ (hlPos u)).2 (one_le_two.trans (hl u)))
      change 1 ≤ ((ρ (s u.1) + ((l u)⁻¹)^m) / 2)⁻¹
      have hρPos := (hρ u.1).1
      have hρBound := (hρ u.1).2
      have hPowNonneg : 0 ≤ ((l u)⁻¹)^m := pow_nonneg (inv_nonneg.mpr (hlPos u).le) _
      exact (one_le_inv₀ (by linarith only [hρPos, hPowNonneg])).2
        (by linarith only [hρBound, hPow])
    have hScale (u : Ξ × H) : ((l u)⁻¹)^m ≤ 2 * (R u)⁻¹ := by
      change ((l u)⁻¹)^m ≤ 2 * (((ρ (s u.1) + ((l u)⁻¹)^m) / 2)⁻¹)⁻¹
      rw [inv_inv]
      linarith only [(hρ u.1).1]
    have hSize (u : Ξ × H) : 1 ≤ (s u.1)^36 := one_le_pow₀ (one_le_two.trans (hsTwo u.1))
    have hSpectrum (u₀ : Ξ → ℝ → Amp) (d₀ : Ξ → ℝ → Space3 → ℂ)
        (h : ∀ x, FlightFrameTimeSpectrum B i (y ∘ q x) (u₀ x) T (C * X x) (d₀ x))
        (u : Ξ × H) (t : ℝ) (ht : t ∈ Icc 0 T) :
        Measurable (d₀ u.1 t) ∧ (∀ b, derivWeight b (d₀ u.1 t) =ᵐ[volume] ⇑(g u₀ u.1 t b)) ∧
          Integrable (fun k => (1+‖k‖)^11 * ‖d₀ u.1 t k‖) ∧
          (∫ k, (1+‖k‖)^11 * ‖d₀ u.1 t k‖) ≤ (C*M) * (s u.1)^36 := by
      simpa only [g, Function.comp_apply, X, mul_assoc] using h u.1 t ht
    have hNormalized (u : Ξ × H) : ContinuousOn (fun t =>
        ((((s u.1)^36:ℝ):ℂ)*(l u:ℂ))⁻¹ * band u.1 t u.2.val) (Icc 0 T) :=
      continuousOn_const.mul (hBand u.1 u.2.val)
    have hHigh := flight_frame_time_band_rate hL (fun u : Ξ × H => hr u.1) hT hR
      a m (fun u => u.2.val) (fun u => z u.1) (fun u => φ u.1) (fun u t => hφ u.1 t)
      (fun u => (s u.1)^36) hSize (fun u => d u.1) (fun u => e u.1)
      (fun u => g v u.1) (fun u => g w u.1) (mul_nonneg hC hM)
      hl hScale (hSpectrum v d hd) (hSpectrum w e he)
      (by simpa only [band, mul_assoc] using hNormalized) hTest
    simpa only [band, mul_assoc] using hHigh

end QG.Scalar.Fields
