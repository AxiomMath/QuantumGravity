import QG.Scalar.Fields.Flight.Columns.FlightFrameDegree
import QG.Scalar.Fields.Flight.Columns.FlightFramePrimitive
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowMate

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

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

open scoped Topology

theorem FlightFrameDegree.mate (h : FlightFrameDegree I d F a) :
    FlightFrameDegree I d (fun t x k => conj (F t x (-k))) (fun k => conj (a (-k))) := by
  refine ⟨h.sep.mate, ?_, ?_⟩
  · intro t ht x r hr k hk
    dsimp only
    rw [← smul_neg, h.hom t ht x r hr (-k) (neg_ne_zero.mpr hk)]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]
  · intro r hr k hk
    dsimp only
    rw [← smul_neg, h.flat r hr (-k) (neg_ne_zero.mpr hk)]
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal]

theorem FlightFrameDegree.parameter (h : FlightFrameDegree I d F a)
    (hI : IsOpen I) (v : E) :
    FlightFrameDegree I d (fun t x k => fderiv ℝ (fun s => F s x k) t v) 0 := by
  refine ⟨h.sep.parameter hI v, ?_, ?_⟩
  · intro t ht x r hr k hk
    have he : (fun s => F s x (r • k)) =ᶠ[𝓝 t]
        (r ^ d : ℝ) • (fun s => F s x k) :=
      mem_of_superset (hI.mem_nhds ht) fun s hs => h.hom s hs x r hr k hk
    dsimp only
    rw [he.fderiv_eq, fderiv_const_smul_field]
    rfl
  · intro r hr k hk
    exact (smul_zero _).symm

theorem FlightFrameDegree.primitive {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {I : Set E} {H : E × ℝ → Symbol}
    (h : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d H 0) (hI : IsOpen I) :
    FlightFrameDegree (I ×ˢ (univ : Set ℝ)) d
      (fun t x k => ∫ s in (0:ℝ)..t.2, H (t.1,s) x k) 0 := by
  refine ⟨h.sep.primitive hI, ?_, ?_⟩
  · intro t ht x r hr k hk
    change (∫ s in (0 : ℝ)..t.2, H (t.1, s) x (r • k)) =
      (r ^ d : ℝ) • (∫ s in (0 : ℝ)..t.2, H (t.1, s) x k)
    calc
      _ = ∫ s in (0 : ℝ)..t.2, (r ^ d : ℝ) • H (t.1, s) x k :=
        intervalIntegral.integral_congr fun s _ => h.hom (t.1, s) ⟨ht.1, mem_univ s⟩ x r hr k hk
      _ = _ := intervalIntegral.integral_smul _ _
  · intro r hr k hk
    exact (smul_zero _).symm

end QG.Scalar.Fields
