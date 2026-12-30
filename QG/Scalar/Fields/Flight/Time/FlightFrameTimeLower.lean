import QG.Scalar.Fields.Flight.Time.FlightFrameTimeWords
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeChannel

/-! The full lower series in the windowed generator, after removal
of the degree-one symbol on a single occupied component. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff SchwartzMap InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

local notation "Phase" => Space3 × Space3
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Poly" => MvPolynomial Axis ℂ
local notation "Z₀" => (Complex.I • (1 : Matrix Axis Axis ℂ))
local notation "Symbol" => Space3 → Space3 → ℂ
local notation "Slots" => Component → FourierLp
local notation "coeff " h:arg p:arg => AddMonoidAlgebra.coeff p h

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
    {F : E → Symbol} {b : Space3 → ℂ} {n : ℕ}
    {G : Component → Component → Fin (n+1) → E → Symbol}

def flightFrameTimeLower (k : ℕ) (l : ℝ) (y p : Space3) (P : Poly) (a : Component)
    (F : Symbol) (G : Component → Component → Fin (n+1) → Symbol) : Slots :=
  let z := flightFrameTimeCarrier l y p P
  let lower := fun i r => flightFrameWindowAt (G i a r) (y,p)
  Pi.single a (flightFrameTimeWords k l y p P (flightFrameWindowAt F (y,p))) +
    ((l⁻¹:ℝ):ℂ) • (fun i => ∑ r : Fin (n+1), ((l⁻¹:ℝ):ℂ)^(2*r.val) •
      (lower i r 0 • z + ((l⁻¹:ℝ):ℂ) • flightFrameTimeWords k l y p P (lower i r)))

theorem flight_frame_time_lower (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (hF : FlightFrameSeparable I F b) (hG : ∀ i j r, FlightFrameSeparable I (G i j r) 0)
    (P : Poly) (a : Component) (m : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ t ∈ K, ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
      let f := F t
      let g := fun i j r => G i j r t
      let z := Pi.single a (flightFrameTimeCarrier l y p P)
      let w := flightFrameTimeLower (m+1) l y p P a f g
      ‖flightFrameGeneratorOp l f g z -
        (((l:ℂ)^2 * f y p) • z + (l:ℂ) • w)‖ ≤ C * (l⁻¹)^m := by
  obtain ⟨A,hA,lead⟩ := hF.time_words hI hK hKI P (m+1)
  choose B hB low using fun i r => (hG i a r).time_words hI hK hKI P (m+1)
  let R := ∑ i, ∑ r, B i r
  have hR₀ i : 0 ≤ ∑ r, B i r := Finset.sum_nonneg fun r _ => hB i r
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ => hR₀ i
  let D := A + R
  have hD : 0 ≤ D := add_nonneg hA hR
  have hBD (i r) : B i r ≤ D :=
    (Finset.single_le_sum (f := B i) (fun u _ => hB i u) (Finset.mem_univ r)).trans
      ((Finset.single_le_sum (f := fun j => ∑ u, B j u) (fun j _ => hR₀ j)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left hA))
  refine ⟨((n:ℝ)+2)*D,by positivity,?_⟩
  intro l hl t ht y p hp hp' f g z w
  have hpow : 0 ≤ (l⁻¹)^(m+2) :=
    pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) _
  have hl₀ := lead hl t ht y p
  have he : flightFrameWindowAt (F t) (y,p) 0 = f y p := by
    have hw := flight_frame_window.2.2.2.2.2 p hp hp' 0 (by simp)
    rw [add_zero] at hw
    simp only [flightFrameWindowAt,Prod.fst_zero,Prod.snd_zero,add_zero,hw,one_mul]
    rfl
  dsimp only at hl₀
  rw [he] at hl₀
  let H := fun i r => flightFrameWindowAt (G i a r t) (y,p)
  exact flight_frame_time_channel hl hD (m := m) (F := f) (G := g) a
    (v := fun i r => H i r 0 • flightFrameTimeCarrier l y p P +
      ((l⁻¹:ℝ):ℂ) • flightFrameTimeWords (m+1) l y p P (H i r))
    (hl₀.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hR) hpow))
    (fun i r => (low i r hl t ht y p).trans
      (mul_le_mul_of_nonneg_right (hBD i r) hpow))

end QG.Scalar.Fields
