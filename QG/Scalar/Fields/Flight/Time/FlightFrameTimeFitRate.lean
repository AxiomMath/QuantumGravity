import QG.Scalar.Fields.Flight.Time.FlightFrameTimeModeRate

/-! Approximate a tested slot reading by a finite-mode reading with a time rate. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

local notation "Poly" => MvPolynomial Axis ℂ
local notation "Slots" => Component → FourierLp

variable {E F Ξ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Set E}
  {D : Set F} {q : Ξ → F} {R : Ξ → ℝ} {T : ℝ} {n : ℕ}

theorem flight_frame_time_fit_rate
    (hq : ∀ x, q x ∈ D) (hR : ∀ x, 1 ≤ R x) (hT : 0 < T)
    {l : Ξ → ℝ} (hl : ∀ x, 2 ≤ l x) (m : ℕ)
    {J : F × ℝ → E × Space3 × Space3}
    (hJ : ∀ t ∈ D ×ˢ Icc 0 T, ContDiffAt ℝ ∞ J t ∧ (J t).1 ∈ K)
    (hP : ∀ x, ∀ s ∈ Icc 0 T, let p := J (q x,s)
      ‖p.2.1‖ ≤ 1 ∧ 3/4 ≤ ‖p.2.2‖ ∧ ‖p.2.2‖ ≤ 1)
    (Z : Ξ → ℝ → Slots → ℂ)
    (hadd : ∀ x t u v, Z x t (u+v) = Z x t u + Z x t v)
    (hsmul : ∀ x t (r : ℝ) u, Z x t (r • u) = (r:ℂ) * Z x t u)
    {B : ℝ} (hB : 0 ≤ B) (hZ : ∀ x, ∀ s ∈ Icc 0 T, ∀ u v,
      ‖Z x s u - Z x s v‖ ≤ B * ‖u-v‖)
    (hc : ∀ (i : Component) (z : ℂ) (P : Poly) (s : Bool),
      FlightFrameTimeRate D q R T n (fun x t =>
        let p := J (q x,t)
        Z x t (Pi.single i (z • flightFrameTimeCarrier (l x) p.2.1
          (if s then -p.2.2 else p.2.2) P))))
    {Y : E → ℝ → Space3 → Space3 → Slots}
    (hY : ∀ i, FlightFrameTimeFit K (fun t l y p => Y t l y p i)) :
    ∃ u : Ξ → ℝ → ℂ, FlightFrameTimeRate D q R T n u ∧
    ∃ C ≥ (0:ℝ), ∀ x, ∀ t ∈ Icc 0 T, let p := J (q x,t)
      ‖Z x t (Y p.1 (l x) p.2.1 p.2.2) - u x t‖ ≤ C * ((l x)⁻¹)^m := by
  classical
  choose V hModes C hC hError using fun i => hY i m
  let W (x : Ξ) (t : ℝ) : Slots := fun i =>
    let p := J (q x,t)
    V i p.1 (l x) p.2.1 p.2.2
  let u (x : Ξ) (t : ℝ) := ∑ i, Z x t (Pi.single i (W x t i))
  have hRate (i : Component) :
      FlightFrameTimeRate D q R T n (fun x t => Z x t (Pi.single i (W x t i))) :=
    (hModes i).rate hq hR hT hl hJ (fun x t z => Z x t (Pi.single i z))
      (fun x t z w => by rw [Pi.single_add, hadd])
      (fun x t r z => by rw [Pi.single_smul', hsmul]) (hc i)
  let L (x : Ξ) (t : ℝ) : Slots →+ ℂ :=
    { toFun := Z x t
      map_zero' := by simpa only [zero_smul, Complex.ofReal_zero, zero_mul] using hsmul x t 0 0
      map_add' := hadd x t }
  have hReading (x : Ξ) (t : ℝ) : u x t = Z x t (W x t) := by
    change (∑ i, L x t (Pi.single i (W x t i))) = L x t (W x t)
    rw [← map_sum, Finset.univ_sum_single]
  let C₀ := ∑ i, C i
  have hC₀ : 0 ≤ C₀ := Finset.sum_nonneg (fun i _ => hC i)
  refine ⟨u, FlightFrameTimeRate.sum Finset.univ _ (fun i _ => hRate i) hq hT,
    B * C₀, mul_nonneg hB hC₀, ?_⟩
  intro x t ht p
  obtain ⟨hy, hp, hp'⟩ := hP x t ht
  have hWidth : 0 ≤ l x := (by norm_num : (0:ℝ) ≤ 2).trans (hl x)
  have hInv : 0 ≤ ((l x)⁻¹)^m := pow_nonneg (inv_nonneg.mpr hWidth) m
  have hSlotNorm : ‖Y p.1 (l x) p.2.1 p.2.2 - W x t‖ ≤ C₀ * ((l x)⁻¹)^m := by
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hC₀ hInv)).mpr fun i => ?_
    change ‖Y p.1 (l x) p.2.1 p.2.2 i - V i p.1 (l x) p.2.1 p.2.2‖ ≤ _
    exact (hError i p.1 (hJ (q x,t) ⟨hq x, ht⟩).2 (l x) (hl x) p.2.1 hy p.2.2 hp hp').trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hC j) (Finset.mem_univ i)) hInv)
  rw [hReading, mul_assoc]
  exact (hZ x t ht _ _).trans (mul_le_mul_of_nonneg_left hSlotNorm hB)

end QG.Scalar.Fields
