import QG.Scalar.Fields.Flight.Time.FlightFrameTimeRate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWords

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Measurements.Stations QG.Scalar.Geometry Set MeasureTheory
open scoped ContDiff Matrix Topology

set_option autoImplicit false

local notation "Phase" => Space3 × Space3
local notation "Poly" => MvPolynomial Axis ℂ
variable {E R Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup R] [NormedSpace ℝ R]
    {K : Set E} {q : Ξ → E} {l : Ξ → ℝ} {b : ℝ} {n : ℕ}

theorem FlightFrameTimeRate.bounded_mul {u : Ξ → ℝ → ℂ} (h : FlightFrameTimeRate K q l b n u)
    (hl : ∀ x, 1 ≤ l x) {a : Ξ → ℂ} {A : ℝ} (hA : 0 ≤ A) (ha : ∀ x, ‖a x‖ ≤ A) :
    FlightFrameTimeRate K q l b n (fun x s => a x * u x s) := by
  refine ⟨fun x => continuousOn_const.mul (h.1 x), ?_⟩
  intro f hf hSupport
  obtain ⟨C, hC, hBound⟩ := h.2 f hf hSupport
  refine ⟨A * C, mul_nonneg hA hC, fun x => ?_⟩
  have hMul (s : ℝ) : f (q x,s) * (a x * u x s) = a x * (f (q x,s) * u x s) :=
    mul_left_comm _ _ _
  simp_rw [hMul, intervalIntegral.integral_const_mul, norm_mul]
  rw [mul_assoc A C]
  have hScale : 0 ≤ C * ((l x)⁻¹)^n :=
    mul_nonneg hC (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans (hl x))) _)
  exact (mul_le_mul_of_nonneg_left (hBound x) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right (ha x) hScale)

theorem FlightFrameTimeRate.power {u : Ξ → ℝ → ℂ} (h : FlightFrameTimeRate K q l b n u)
    (hl : ∀ x, 1 ≤ l x) (i : ℕ) :
    FlightFrameTimeRate K q l b n (fun x s => (((l x)⁻¹:ℝ):ℂ)^i * u x s) := by
  refine h.bounded_mul hl zero_le_one fun x => ?_
  have hInv : 0 ≤ (l x)⁻¹ := inv_nonneg.mpr (zero_le_one.trans (hl x))
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hInv]
  exact pow_le_one₀ hInv (inv_le_one_of_one_le₀ (hl x))

theorem FlightFrameTimeRate.words (hq : ∀ x, q x ∈ K) (hb : 0 < b) (hl : ∀ x, 1 ≤ l x)
    {I : Set R} (hI : IsOpen I) {F : R → Space3 → Space3 → ℂ} {a : Space3 → ℂ}
    (hF : FlightFrameSeparable I F a)
    {J : E × ℝ → R × Phase} (hJ : ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ J t)
    (hJI : ∀ t ∈ K ×ˢ Icc 0 b, (J t).1 ∈ I)
    (Z : Ξ → ℝ → FourierLp →L[ℂ] ℂ)
    (h : ∀ P : Poly, FlightFrameTimeRate K q l b n (fun x s =>
      Z x s (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 P)))
    (k : ℕ) (P : Poly) :
    FlightFrameTimeRate K q l b n (fun x s =>
      let t := J (q x,s)
      Z x s (flightFrameTimeWords k (l x) t.2.1 t.2.2 P (flightFrameWindowAt (F t.1) t.2))) := by
  let jet (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) (t : R × Phase) :=
    pilotGrazingJet (flightFrameWindowAt (F t.1) t.2) (i+1) v
  have hOpen : IsOpen (I ×ˢ (univ : Set Phase)) := hI.prod isOpen_univ
  have hJet (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) :
      ∀ t ∈ K ×ˢ Icc 0 b, ContDiffAt ℝ ∞ (fun t => jet i v (J t)) t := by
    intro t ht
    have hJt : J t ∈ I ×ˢ (univ : Set Phase) := ⟨hJI t ht, mem_univ _⟩
    exact (((flight_frame_time_jet hI hF).2 (i+1) v (J t) hJt).contDiffAt
      (hOpen.mem_nhds hJt)).comp t (hJ t ht)
  let Q (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) :=
    pilotGrazingWord (Complex.I • (1 : Matrix Axis Axis ℂ))
      (pilotGrazingXWord v) (pilotGrazingPWord v) P
  let base (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) (x : Ξ) (s : ℝ) :=
    Z x s (flightFrameTimeCarrier (l x) (J (q x,s)).2.1 (J (q x,s)).2.2 (Q i v))
  have hTerm (i : ℕ) (v : Fin (i+1) → PilotGrazingCoordinate) :
      FlightFrameTimeRate K q l b n (fun x s =>
        (((l x)⁻¹:ℝ):ℂ)^i * (jet i v (J (q x,s)) * base i v x s)) :=
    ((h (Q i v)).mul hq (hJet i v)).power hl i
  simp only [flightFrameTimeWords, map_sum, map_smul, smul_eq_mul, mul_assoc]
  refine FlightFrameTimeRate.sum (Finset.range k) _ (fun i _ => ?_) hq hb
  exact FlightFrameTimeRate.sum Finset.univ _ (fun v _ => hTerm i v) hq hb

end QG.Scalar.Fields
