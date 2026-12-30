import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionProduct
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionScale
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionSum
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionExpansion
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionFlip
import QG.Scalar.Fields.Flight.Corrections.FlightFrameShiftOrders

/-! Composition of the actual finite Hessian uses the principal
coefficient and flat value. The entire sequence of lower orders
is retained for each operator. -/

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

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology

def FlightFramePrincipal (I : Set E) (d : ℝ) (A : Operator)
    (F : E → Symbol) (a : Space3 → ℂ) : Prop :=
  ∃ U : Coefficients, FlightFrameExpansion I d A U a ∧
    ∀ t ∈ I, ∀ x k, k ≠ 0 → U 0 t x k = F t x k

namespace FlightFramePrincipal

theorem degree (h : FlightFramePrincipal I d A F a) : FlightFrameDegree I d F a := by
  obtain ⟨_,hU,hF⟩ := h
  exact hU.leading.congr (fun t ht x k hk => (hF t ht x k hk).symm) (fun _ _ => rfl)

theorem congr (h : FlightFramePrincipal I d A F a)
    (hA : ∀ t ∈ I, ∀ l, 2 ≤ l → B t l = A t l)
    (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → G t x k = F t x k)
    (ha : ∀ k, k ≠ 0 → b k = a k) : FlightFramePrincipal I d B G b := by
  obtain ⟨U,hU,h₀⟩ := h
  exact ⟨U,hU.congr hA (fun _ _ _ _ _ _ => rfl) ha,
    fun t ht x k hk => (h₀ t ht x k hk).trans (hF t ht x k hk).symm⟩

theorem zero (hI : IsOpen I) : FlightFramePrincipal I d 0 0 0 :=
  ⟨0,.zero hI,fun _ _ _ _ _ => rfl⟩

theorem one (hI : IsOpen I) : FlightFramePrincipal I 0
    (fun _ _ => (1:Op)) (fun _ _ _ => 1) 1 :=
  ⟨_,flight_frame_identity_expansion hI,fun _ _ _ _ _ => rfl⟩

theorem mul (h : FlightFramePrincipal I d A F a) (g : FlightFramePrincipal I e B G b)
    (hI : IsOpen I) : FlightFramePrincipal I (d+e)
      (fun t l => A t l * B t l) (fun t x k => F t x k * G t x k) (a*b) := by
  obtain ⟨_,hU,h₀⟩ := h
  obtain ⟨_,hV,g₀⟩ := g
  obtain ⟨H,hH,h₁⟩ := hU.compose hV hI
  refine ⟨H,hH,?_⟩
  intro t ht x k hk
  rw [h₁ t ht x k hk,h₀ t ht x k hk,g₀ t ht x k hk]

theorem add (h : FlightFramePrincipal I d A F a) (g : FlightFramePrincipal I d B G b)
    (hI : IsOpen I) : FlightFramePrincipal I d
      (fun t l => A t l + B t l) (fun t x k => F t x k + G t x k) (a+b) := by
  obtain ⟨_,hU,h₀⟩ := h
  obtain ⟨_,hV,g₀⟩ := g
  exact ⟨_,hU.add hV hI,fun t ht x k hk => congrArg₂ (· + ·) (h₀ t ht x k hk) (g₀ t ht x k hk)⟩

theorem scale (h : FlightFramePrincipal I d A F a) (hI : IsOpen I) (z : ℂ) :
    FlightFramePrincipal I d (fun t l => z • A t l)
      (fun t x k => z * F t x k) (fun k => z * a k) := by
  obtain ⟨_,hU,h₀⟩ := h
  exact ⟨_,hU.scale hI z,fun t ht x k hk => congrArg (z * ·) (h₀ t ht x k hk)⟩

theorem sub (h : FlightFramePrincipal I d A F a) (g : FlightFramePrincipal I d B G b)
    (hI : IsOpen I) : FlightFramePrincipal I d
      (fun t l => A t l - B t l) (fun t x k => F t x k - G t x k) (a-b) := by
  refine (h.add (g.scale hI (-1)) hI).congr ?_ ?_ ?_
  · intro t _ l _
    apply ContinuousLinearMap.ext
    intro u
    simp only [neg_apply,add_apply,smul_apply,neg_one_smul,sub_eq_add_neg]
  · intro t _ x k _
    rw [neg_one_mul,sub_eq_add_neg]
  intro k _
  rw [Pi.sub_apply,Pi.add_apply,neg_one_mul,sub_eq_add_neg]

theorem sum {ι : Type*} [Fintype ι] {X : ι → E → ℝ → Op}
    {P : ι → E → Symbol} {c : ι → Space3 → ℂ}
    (hI : IsOpen I) (h : ∀ i, FlightFramePrincipal I d (X i) (P i) (c i)) :
    FlightFramePrincipal I d (fun t l => ∑ i, X i t l)
      (fun t x k => ∑ i, P i t x k) (fun k => ∑ i, c i k) := by
  choose H hH h₀ using h
  exact ⟨_,FlightFrameExpansion.sum Finset.univ hI (fun i _ => hH i),
    fun t ht x k hk => Finset.sum_congr rfl fun i _ => h₀ i t ht x k hk⟩

theorem flip (h : FlightFramePrincipal I d A F a) (hI : IsOpen I) :
    FlightFramePrincipal I d (fun t l => flightFrameFlip (A t l))
      (fun t x k => conj (F t x (-k))) (fun k => conj (a (-k))) := by
  obtain ⟨_,hU,h₀⟩ := h
  exact ⟨_,hU.flip hI,fun t ht x k hk => congrArg conj (h₀ t ht x (-k) (neg_ne_zero.mpr hk))⟩

theorem delay (h : FlightFramePrincipal I d A F 0) {m : ℕ} (hm : 0 < m) :
    FlightFramePrincipal I (d+m) (fun t l => ((l:ℂ)⁻¹)^(2*m) • A t l) 0 0 := by
  obtain ⟨_,hU,_⟩ := h
  obtain ⟨V,hV,h₀,_⟩ := hU.delay m
  refine ⟨V,hV,fun t ht x k hk => ?_⟩
  rw [h₀ 0 hm]

end FlightFramePrincipal

end QG.Scalar.Fields
