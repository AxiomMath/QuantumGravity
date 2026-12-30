import QG.Scalar.Fields.Newton.Spin.ShortWickJet
import QG.Scalar.Fields.Newton.Activation.ShortJetAlgebra
import QG.Scalar.Fields.Newton.Spin.NewtonTaylorList

/-! Short Wick expansions add on the fixed physical energy projection. -/

noncomputable section

open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace ShortWickJet

variable {q : ℕ} {c : Constants} {j : ℕ} {a : ℝ}
    {T U : ∀ r : ℝ, 1 ≤ r → Op completedHilbert}
    {t s : {f : Amp // Amplitude f} → ℂ}

/-- Add the compressed operators and their scalar reads at the same shell. -/
theorem add (hT : ShortWickJet q c j a T t) (hU : ShortWickJet q c j a U s) :
    ShortWickJet q c j a (fun r hr => T r hr + U r hr) (fun f => t f + s f) := by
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
  change ShortJets q completedSectors c L f (cut * carry dilation (T r hr + U r hr) * cut)
    (newtonShellValue (fun g => t g + s g) L r) (C + D)
  rw [hOperator, hScalar]
  exact (hT hL hr hLR hRL hf hw hE hPrice heLow heHigh).add
    (hU hL hr hLR hRL hf hw hE hPrice heLow heHigh)

/-- Sum the short expansions of an ordered list of physical Wick terms. -/
theorem sum {ι : Type} (l : List ι) (F : ι → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (g : ι → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ i ∈ l, ShortWickJet q c j a (F i) (g i)) :
    ShortWickJet q c j a (fun r hr => (l.map fun i => F i r hr).sum)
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
    change ShortJets q completedSectors c L f (cut * carry dilation 0 * cut)
      (newtonShellValue (fun _ => 0) L r) 0
    rw [hOperator, hScalar]
    simpa only [zero_smul, abs_zero] using ShortJets.const q completedSectors c hL f 0
  | cons i l ih =>
    simpa only [List.map_cons, List.sum_cons] using
      (h i List.mem_cons_self).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

end ShortWickJet

/-- Collect the physical short jets of all polarizations in the Taylor list. -/
theorem short_wick_polarizations {q : ℕ} {c : Constants} {j : ℕ} {a : ℝ}
    (T : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → ∀ r : ℝ, 1 ≤ r → Op completedHilbert)
    (t : ∀ {n : ℕ}, (Fin n → Bool) → TrialTaylorForm n → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ {n : ℕ} (ε : Fin n → Bool) (A : TrialTaylorForm n), ShortWickJet q c j a (T ε A) (t ε A))
    (ps : List TrialRealTaylorTerm) :
    ShortWickJet q c j a
      (fun r hr => (ps.flatMap fun p => p.polarization.map fun e => T e.1 e.2 r hr).sum)
      (fun f => (ps.map fun p => (p.polarization.map fun e => t e.1 e.2 f).sum).sum) := by
  induction ps with
  | nil =>
    simpa only [List.flatMap_nil, List.map_nil, List.sum_nil] using
      ShortWickJet.sum (q := q) (c := c) (j := j) (a := a) ([] : List Unit)
        (fun _ _ _ => 0) (fun _ _ => 0) (fun _ hi => (List.not_mem_nil hi).elim)
  | cons p ps ih =>
    have hp := ShortWickJet.sum (q := q) (c := c) (j := j) (a := a) p.polarization
      (fun e => T e.1 e.2) (fun e => t e.1 e.2) (fun e _ => h e.1 e.2)
    simp only [List.flatMap_cons, List.map_cons, List.sum_append, List.sum_cons]
    exact hp.add ih

end QG.Scalar.Fields
