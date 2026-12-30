import QG.Scalar.Dynamics.Einstein.MarkedWords.WordBudget

/-! Through an arbitrary fixed word of signed ordinary and marked
changes. At the first generator retain the last ordinary block on
each term. At the second generator only the mixed bound is needed. -/

noncomputable section

open Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {ι : Type} {s : WordScale ι}
  {p η : ℝ} {v : ι → completedHilbert.E} {U : ℝ → Unitary completedHilbert completedHilbert}

theorem Ready.follow (h : R.Ready s p η v) (hr : R.Enclosed) (hp : 1 ≤ p) (hη : 0 < η)
    (hU : R.PriceWord U) : R.Ready s p η (fun i => U (s.L i) (v i)) := by
  induction hU generalizing v with
  | ordinary hU => exact h.ordinary hU
  | trans _ _ h₁ h₂ => exact h₂ (h₁ h)
  | @marked X hX =>
    have g := h.add ((h.correction hp hX).ready hr hp hη)
    simpa only [add_sub_cancel] using g

/-- Finite sums of incident columns followed by their remaining
block, still indexed by the original input. -/
inductive Entering (R : ShiftRows c) (s : WordScale ι) (p η : ℝ) :
    (ι → completedHilbert.E) → Prop
  | block {a : ι → completedHilbert.E} {W : ℝ → Unitary completedHilbert completedHilbert}
      (h : R.Incident s p η a) (hW : R.OrdinaryBlock W) :
      Entering R s p η (fun i => W (s.L i) (a i))
  | add {a b : ι → completedHilbert.E} (ha : Entering R s p η a) (hb : Entering R s p η b) :
      Entering R s p η (fun i => a i + b i)

theorem Incident.enter (h : R.Incident s p η v) : R.Entering s p η v :=
  .block h (OrdinaryBlock.refl R)

theorem Entering.ready (h : R.Entering s p η v) (hr : R.Enclosed) (hp : 1 ≤ p) (hη : 0 < η) :
    R.Ready s p η v := by
  induction h with
  | block h hW => exact (h.ready hr hp hη).ordinary hW
  | add _ _ h₁ h₂ => exact h₁.add h₂

theorem Entering.ordinary (h : R.Entering s p η v) (hU : R.OrdinaryBlock U) :
    R.Entering s p η (fun i => U (s.L i) (v i)) := by
  induction h with
  | @block a W h hW =>
    exact Entering.block (a := a) (W := fun L => (W L).trans (U L)) h (hW.trans hU)
  | add _ _ h₁ h₂ =>
    simp only [map_add]
    exact .add h₁ h₂

theorem Entering.follow (h : R.Entering s p η v) (hr : R.Enclosed) (hp : 1 ≤ p) (hη : 0 < η)
    (hU : R.PriceWord U) : R.Entering s p η (fun i => U (s.L i) (v i)) := by
  induction hU generalizing v with
  | ordinary hU => exact h.ordinary hU
  | trans _ _ h₁ h₂ => exact h₂ (h₁ h)
  | @marked X hX =>
    have g := h.add (((h.ready hr hp hη).correction hp hX).enter)
    simpa only [add_sub_cancel] using g

theorem Ready.mixed (h : R.Ready s (23/15) η v) (hr : R.Enclosed)
    {V : Unitary completedHilbert completedHilbert}
    (hFix : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → V v = v)
    (hV : PowerOrderOn (base c).F.energy V.symm univ (23/15) 1) :
    ∃ C ≥ (1:ℝ), ∀ i, ResponseCutMixedBound (base c) completedSectors
      ((base c).J (V.symm (v i))) (C*s.P i) := by
  obtain ⟨D,hD,C,hC,price⟩ := h _ (OrdinaryBlock.refl R)
  obtain ⟨M,hM,test⟩ := hr.mixed_pass hD hFix hV
  refine ⟨M*C,one_le_mul_of_one_le_of_one_le hM hC,fun i => ?_⟩
  rw [mul_assoc]
  exact test (mul_nonneg (zero_le_one.trans hC) (s.hP i)) (price i).2

end QG.Scalar.Dynamics.Radiation.ShiftRows
