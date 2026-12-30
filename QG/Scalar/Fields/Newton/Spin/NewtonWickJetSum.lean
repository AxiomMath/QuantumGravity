import QG.Scalar.Fields.Newton.Spin.NewtonWickJet
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList

/-! Signed Wick expansions add on the fixed physical energy projection. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace NewtonWickJet

variable {c : Constants} {j : ℕ} {a : ℝ}
    {T U : ∀ r : ℝ, 1 ≤ r → Op completedHilbert}
    {t s : {f : Amp // Amplitude f} → ℂ}

/-- Add the compressed operators and their scalar reads at the same shell. -/
theorem add (hT : NewtonWickJet c j a T t) (hU : NewtonWickJet c j a U s) :
    NewtonWickJet c j a (fun r hr => T r hr + U r hr) (fun f => t f + s f) := by
  obtain ⟨C, hC, hT⟩ := hT
  obtain ⟨D, hD, hU⟩ := hU
  refine ⟨C + D, add_nonneg hC hD, ?_⟩
  intro L r hL hr hLR hRL f hf hw hE hPrice e heLow heHigh x P
  let dilation : Unitary completedHilbert completedHilbert := x.F.scaling r
  let cut : Op completedHilbert := P
  have hScalar : newtonShellValue (fun g => t g + s g) L r =
      newtonShellValue t L r + newtonShellValue s L r := by
    funext g
    by_cases hg : Amplitude (newtonShellLabel g L r) <;>
      simp [newtonShellValue, hg, Complex.add_re]
  have hOperator : cut * carry dilation (T r hr + U r hr) * cut =
      cut * carry dilation (T r hr) * cut + cut * carry dilation (U r hr) * cut := by
    apply ContinuousLinearMap.ext
    intro v
    simp only [mul_apply_eq_comp, carryApply, add_apply, map_add]
  change NewtonSignedJet completedSectors c L f (cut * carry dilation (T r hr + U r hr) * cut)
    (newtonShellValue (fun g => t g + s g) L r) (C + D)
  rw [hOperator, hScalar]
  exact (hT hL hr hLR hRL hf hw hE hPrice heLow heHigh).add
    (hU hL hr hLR hRL hf hw hE hPrice heLow heHigh)

/-- Sum the signed expansions of an ordered list of physical Wick terms. -/
theorem sum {ι : Type} (l : List ι) (F : ι → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (g : ι → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ i ∈ l, NewtonWickJet c j a (F i) (g i)) :
    NewtonWickJet c j a (fun r hr => (l.map fun i => F i r hr).sum)
      (fun f => (l.map fun i => g i f).sum) := by
  induction l with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    refine ⟨0, le_rfl, ?_⟩
    intro L r hL hr hLR hRL f hf hw hE hPrice e heLow heHigh x P
    let dilation : Unitary completedHilbert completedHilbert := x.F.scaling r
    let cut : Op completedHilbert := P
    have hScalar : newtonShellValue (fun _ => 0) L r = (fun _ => 0) := by
      funext g
      by_cases hg : Amplitude (newtonShellLabel g L r) <;> simp [newtonShellValue, hg]
    have hOperator : cut * carry dilation 0 * cut = 0 := by
      apply ContinuousLinearMap.ext
      intro v
      simp only [mul_apply_eq_comp, carryApply, zero_apply, map_zero]
    change NewtonSignedJet completedSectors c L f (cut * carry dilation 0 * cut)
      (newtonShellValue (fun _ => 0) L r) 0
    rw [hOperator, hScalar]
    simpa only [zero_smul, abs_zero] using NewtonSignedJet.const completedSectors c L f 0
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

end NewtonWickJet

/-- Collect the physical signed jets of all polarizations in the Taylor list. -/
theorem newton_wick_polarizations {c : Constants} {j : ℕ} {a : ℝ}
    (T : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n), NewtonWickJet c j a (T ε A) (t ε A))
    (ps : List TrialRealTaylorTerm) :
    NewtonWickJet c j a
      (fun r hr => (ps.flatMap fun p => p.polarization.map fun e => T e.1 e.2 r hr).sum)
      (fun f => (ps.map fun p => (p.polarization.map fun e => t e.1 e.2 f).sum).sum) := by
  induction ps with
  | nil =>
    simpa only [List.flatMap_nil, List.map_nil, List.sum_nil] using
      NewtonWickJet.sum (c := c) (j := j) (a := a) ([] : List Unit)
        (fun _ _ _ => 0) (fun _ _ => 0) (fun _ hi => (List.not_mem_nil hi).elim)
  | cons p ps ih =>
    have hp := NewtonWickJet.sum (c := c) (j := j) (a := a) p.polarization
      (fun e => T e.1 e.2) (fun e => t e.1 e.2) (fun e _ => h e.1 e.2)
    simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons]
    exact hp.add ih

end QG.Scalar.Fields
