import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameSymbolSolve
import QG.Scalar.Fields.Flight.Corrections.FlightFramePull

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {d : ℝ}

variable {ι : Type*}

local notation "Ix" => Bool × ι
local notation "Path" => E × ℝ → Symbol

variable {p q : ι → E → Function3}

theorem flight_frame_tangent_forced [FiniteDimensional ℝ E]
    (hI : IsOpen I) (hp : ∀ i, FlightFrameCoefficient I (p i))
    (hq : ∀ i, FlightFrameCoefficient I (q i)) {R : (Ix) → Path}
    (hR : ∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d (R i) 0) :
    ∃ U : (Ix) → Path,
      (∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d (U i) 0) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i, U i (t,0) x k = 0 ∧
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => U i (t,r) x k)
          (flightFrameTangentSymbol p q t x (fun j => U j (t,s) x k) i + R i (t,s) x k) s := by
  classical
  choose V hV hVsol using fun i : ι => (hR (false, i)).solve hI (hp i)
  have hFst : ContDiffOn ℝ ∞ (Prod.fst : E × ℝ → E) (I ×ˢ (univ : Set ℝ)) :=
    contDiff_fst.contDiffOn
  have hMaps : MapsTo (Prod.fst : E × ℝ → E) (I ×ˢ (univ : Set ℝ)) I :=
    fun _ hz => hz.1
  have hZero : (0 : Space3 → ℂ) = fun _ => 0 := rfl
  let W (i : ι) (z : E × ℝ) (x k : Space3) : ℂ :=
    (q i z.1 x : ℂ) * V i z x k + R (true, i) z x k
  have hW (i : ι) : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d (W i) 0 := by
    have hQ : FlightFrameCoefficient (I ×ˢ (univ : Set ℝ)) (fun z => q i z.1) :=
      (hq i).pull hFst hMaps
    have hProduct : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d
        (fun z x k => (q i z.1 x : ℂ) * V i z x k) 0 := by
      rw [hZero]
      simpa only [zero_add, Pi.zero_apply, mul_zero] using
        (FlightFrameDegree.position (FlightFrameAtInfinity.vanishing hQ)).mul (hV i)
    rw [hZero]
    simpa only [W, Pi.zero_apply, add_zero] using hProduct.add (hR (true, i))
  choose Z hZ hZsol using fun i => (hW i).solve hI (hp i)
  let U : Ix → Path
    | (false, i) => V i
    | (true, i) => Z i
  refine ⟨U, ?_, ?_⟩
  · rintro ⟨b, i⟩
    cases b
    · exact hV i
    · exact hZ i
  · intro t ht x k hk
    rintro ⟨b, i⟩
    cases b
    · obtain ⟨hInit, hDeriv⟩ := hVsol i t ht x k hk
      refine ⟨hInit, fun s => ?_⟩
      simpa only [flightFrameTangentSymbol, U, Bool.false_eq_true, ite_false, add_zero] using hDeriv s
    · obtain ⟨hInit, hDeriv⟩ := hZsol i t ht x k hk
      refine ⟨hInit, fun s => ?_⟩
      simpa only [flightFrameTangentSymbol, U, W, ite_true, add_assoc] using hDeriv s

end QG.Scalar.Fields
