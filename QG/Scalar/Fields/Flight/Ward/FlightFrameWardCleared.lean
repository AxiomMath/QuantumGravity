import QG.Scalar.Fields.Flight.Ward.FlightFrameWardSum

/-! A common power of the radius works for all marks, angular
degrees and labels, before any derivative or Fourier price is
specified. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192


variable {ι : Type} {D : FlightFrameWardField ι}
  {f g : ι → ModeIndex → Label → QuotientPoint → ℝ}

def FlightFrameWardCleared (D : FlightFrameWardField ι)
    (f : ι → ModeIndex → Label → QuotientPoint → ℝ) : Prop :=
  ∃ (n : ℕ) (G : ι → ModeIndex → Label → QuotientPoint → ℝ), FlightFrameWardSum D G ∧
    ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → G i j w q = q.2^n * f i j w q

namespace FlightFrameWardCleared

theorem congr (hf : FlightFrameWardCleared D f)
    (he : ∀ i j w, ∀ q ∈ D.U, 0 < q.2 → g i j w q = f i j w q) :
    FlightFrameWardCleared D g := by
  obtain ⟨n,G,hG,h⟩ := hf
  exact ⟨n,G,hG,fun i j w q hq hr => by rw [he i j w q hq hr,h i j w q hq hr]⟩

theorem add (hf : FlightFrameWardCleared D f) (hg : FlightFrameWardCleared D g) :
    FlightFrameWardCleared D (fun i j w q => f i j w q + g i j w q) := by
  obtain ⟨n,F,hF,h⟩ := hf
  obtain ⟨m,G,hG,h'⟩ := hg
  refine ⟨n+m,_,(hF.radius m).add (hG.radius n),?_⟩
  intro i j w q hq hr
  rw [h i j w q hq hr,h' i j w q hq hr,pow_add]
  ring

theorem factor {a : ι → ModeIndex → QuotientPoint → ℝ}
    (ha : FlightFrameWardSymbol ι D.U a) (hf : FlightFrameWardCleared D f) :
    FlightFrameWardCleared D (fun i j w q => a i j q * f i j w q) := by
  induction ha generalizing f with
  | smooth hK p hp g hg =>
    obtain ⟨n,F,hF,h⟩ := hf
    refine ⟨n,_,hF.scale hK p hp g hg,?_⟩
    intro i j w q hq hr
    rw [h i j w q hq hr,mul_left_comm]
  | mode a k hC ha =>
    obtain ⟨n,F,hF,h⟩ := hf
    refine ⟨n,_,hF.mode a k hC ha,?_⟩
    intro i j w q hq hr
    rw [h i j w q hq hr,mul_left_comm]
  | pole =>
    obtain ⟨n,F,hF,h⟩ := hf
    refine ⟨n+1,F,hF,?_⟩
    intro i j w q hq hr
    rw [h i j w q hq hr,pow_succ,mul_assoc,mul_inv_cancel_left₀ hr.ne']
  | add _ _ ih jh =>
    exact ((ih hf).add (jh hf)).congr fun _ _ _ _ _ _ => add_mul ..
  | mul _ _ ih jh =>
    exact (ih (jh hf)).congr fun _ _ _ _ _ _ => mul_assoc ..
  | congr _ he ih =>
    exact (ih hf).congr fun i j w q hq hr => by rw [he i j q hq hr]

end FlightFrameWardCleared

theorem FlightFrameWardExpansion.clear (hf : FlightFrameWardExpansion D f) :
    FlightFrameWardCleared D f := by
  induction hf with
  | zero =>
    exact ⟨0,_,.zero,fun _ _ _ _ _ _ => (mul_zero _).symm⟩
  | jet l a d g hg =>
    refine ⟨0,_,.entry D.compact (fun i _ => D.mark i) (fun i _ => D.site i)
      g hg l a d (fun _ => 1) 0 zero_le_one (fun _ => by simp),?_⟩
    intro i j w q _ _
    rw [pow_zero]
  | add _ _ ih jh => exact ih.add jh
  | scale h _ ih => exact .factor h ih
  | congr _ h ih => exact ih.congr h

end QG.Scalar.Fields
