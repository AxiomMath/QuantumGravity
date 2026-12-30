import QG.Scalar.Fields.Flight.Columns.FlightFramePairProduct

/-! Annular version of the high-frequency composition law in `sp:III:frame-endcalc`. One
sequence serves every accuracy, every scale and all carriers. All nonleading terms decay in
space. -/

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

theorem FlightFrameDegree.composition (h : FlightFrameDegree I d F a)
    (g : FlightFrameDegree I e G b) (hI : IsOpen I) :
    ∃ H : ℕ → E → Symbol,
      (∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = F t x k * G t x k) ∧
      (∀ j : ℕ, FlightFrameDegree I (d+e-(j:ℝ)) (H j)
        (fun k => if j = 0 then a k * b k else 0)) ∧
      ∀ K : Set E, IsCompact K → K ⊆ I → ∀ N : ℕ,
        FlightFrameApproximation K (2*(N+1)) (fun t l => W (F t) l ∘L W (G t) l)
          (fun t l => ∑ j ∈ Finset.range (N+1), ((l:ℂ)⁻¹)^(2*j) • W (H j t) l) := by
  classical
  obtain ⟨ι,hι,p,c,u,hp,hu,hdu,hF,hFlat⟩ := h.sep.homogeneous h.hom h.flat
  obtain ⟨κ,hκ,q,r,w,hq,hw,hdw,hG,hFlat'⟩ := g.sep.homogeneous g.hom g.flat
  let D (i : ι) (s : κ) := flightFramePairJet (p i) (u i) (q s) (w s)
  let U (i : ι) (s : κ) (j : ℕ) (k : Space3) :=
    if j = 0 then ((c i:ℂ)*u i k) * ((r s:ℂ)*w s k) else 0
  have hD (i : ι) (s : κ) (j : ℕ) (v : Fin j → Axis) :
      FlightFrameDegree I (d+e-j) (D i s j v) (U i s j) :=
    flight_frame_pair_degree hI (hp i) (hu i) (hdu i) (hq s) (hw s) (hdw s) j v
  let H (j : ℕ) (t : E) (x k : Space3) := ∑ i, ∑ s, ∑ v, D i s j v t x k
  refine ⟨H,?_,?_,?_⟩
  · intro t ht x k hk
    rw [hF t ht x k hk,hG t ht x k hk,Finset.sum_mul_sum]
    simp only [H,D,Fintype.sum_unique,flight_frame_pair_zero]
  · intro j
    have hT := FlightFrameDegree.sum Finset.univ fun i _ =>
      FlightFrameDegree.sum Finset.univ fun s _ =>
        FlightFrameDegree.sum Finset.univ fun v _ => hD i s j v
    refine hT.congr (fun _ _ _ _ _ => rfl) ?_
    intro k hk
    by_cases hj : j = 0
    · subst j
      rw [hFlat k hk,hFlat' k hk,Finset.sum_mul_sum]
      simp only [U,ite_true,Fintype.sum_unique]
    simp [U,hj]
  intro K hK hKI N
  have hProd := FlightFrameApproximation.sum Finset.univ fun i _ =>
    FlightFrameApproximation.sum Finset.univ fun s _ =>
      flight_frame_pair_product hI hK hKI (hp i) (hu i) (hq s) (hw s) N
  refine (FlightFrameApproximation.of_eq ?_).trans (hProd.trans (.of_eq ?_))
  · intro t ht l _
    have h₁ (i) := FlightFrameDegree.single (hp i) (hu i) (hdu i)
    have h₂ (s) := FlightFrameDegree.single (hq s) (hw s) (hdw s)
    rw [flight_frame_window_congr (hF t (hKI ht)),flight_frame_window_congr (hG t (hKI ht)),
      flight_frame_window_sum Finset.univ (fun i _ => (h₁ i).sep) hI (hKI ht),
      flight_frame_window_sum Finset.univ (fun s _ => (h₂ s).sep) hI (hKI ht)]
    rw [ContinuousLinearMap.finsetSum_comp]
    simp only [ContinuousLinearMap.comp_finsetSum]
  intro t ht l _
  have hWindow (j : ℕ) :
      W (H j t) l = ∑ i, ∑ s, ∑ v, W (D i s j v t) l := by
    have h₀ i s := FlightFrameSeparable.sum Finset.univ fun v _ => (hD i s j v).sep
    have h₁ i := FlightFrameSeparable.sum Finset.univ fun s _ => h₀ i s
    unfold H
    rw [flight_frame_window_sum Finset.univ (fun i _ => h₁ i) hI (hKI ht)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [flight_frame_window_sum Finset.univ (fun s _ => h₀ i s) hI (hKI ht)]
    exact Finset.sum_congr rfl fun s _ =>
      flight_frame_window_sum Finset.univ (fun v _ => (hD i s j v).sep) hI (hKI ht) l
  simp only [hWindow,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.range (N+1))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm (s := Finset.range (N+1))]

end QG.Scalar.Fields
