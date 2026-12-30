import QG.Scalar.Integration.Splitting.RegisteredGroupStep
import QG.Scalar.Fields.Newton.Profiles.NewtonColourRow

/-! The dated-shell energy ceiling survives both limits in each colour row. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Fields Scattering
open Scattering.RadialRegistration (base)

set_option autoImplicit false

private theorem boundedEnergy_commute {c : Constants} {X : Op completedHilbert}
    {d : ℝ} {v : completedHilbert.E}
    (hX : Commute X ((base c).F.energy.P (Iic d))) (hv : boundedEnergy (base c) d v) :
    boundedEnergy (base c) d (X v) :=
  (DFunLike.congr_fun hX.eq.symm v).trans (congrArg X hv)

private theorem boundedEnergy_limit {c : Constants} {ι : Type*} {l : Filter ι} [l.NeBot]
    {d : ℝ} {u : ι → completedHilbert.E} {v : completedHilbert.E}
    (h : Tendsto u l (𝓝 v)) (hu : ∀ᶠ i in l, boundedEnergy (base c) d (u i)) :
    boundedEnergy (base c) d v := by
  let P : Op completedHilbert := (base c).F.energy.P (Iic d)
  exact (isClosed_eq P.continuous continuous_id).mem_of_tendsto h hu

/-- The uncut operator row has the same uniform energy propagation as each dated shell. -/
theorem groupRow_step {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
    {keep : ℕ → Prop} [DecidablePred keep] {K : ℕ → Op completedHilbert}
    (hB : ∀ i, NewtonColourMask c (B i)) (h : NewtonColourAt w U B keep K)
    (n : ℕ) {d : ℝ} {v : completedHilbert.E} (hv : boundedEnergy (base c) d v) :
    boundedEnergy (base c) (d + 2 * w.C₁) (K n v) := by
  let P (D : ℝ) : Op completedHilbert := (base c).F.energy.P (Iic D)
  let Q : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hQ : boundedEnergy (base c) d (Q v) :=
    boundedEnergy_commute (number_energy_commute (base c) n d) hv
  apply boundedEnergy_limit (h.strong n v)
  refine Eventually.of_forall fun j => ?_
  let A (i : ℕ) : Op completedHilbert :=
    if keep i then B i * w.datedShell completedSectors (U j) i * B i * Q else 0
  have hSum : HasSum A (P j * K n * P j) := h.window j (Nat.cast_nonneg j) n
  have hTerm (i : ℕ) : boundedEnergy (base c) (d + 2 * w.C₁) (A i v) := by
    by_cases hi : keep i
    · have hInput : boundedEnergy (base c) d (B i (Q v)) :=
        boundedEnergy_commute ((hB i).energy measurableSet_Iic) hQ
      have hShell := groupShell_step w (U j) i hInput
      have hOutput := boundedEnergy_commute ((hB i).energy measurableSet_Iic) hShell
      simpa only [A, ite_eq_left hi, mul_apply_eq_comp, Function.comp_apply] using hOutput
    · change P (d + 2 * w.C₁) (A i v) = A i v
      simp only [A, ite_eq_right hi, zero_apply, map_zero]
  have ht : Tendsto (fun k => (∑ i ∈ Finset.range k, A i) v) atTop
      (𝓝 ((P j * K n * P j) v)) :=
    ((ContinuousLinearMap.apply ℂ completedHilbert.E v).continuous.tendsto _).comp
      hSum.tendsto_sum_nat
  apply boundedEnergy_limit ht
  refine Eventually.of_forall fun k => ?_
  change P (d + 2 * w.C₁) ((∑ i ∈ Finset.range k, A i) v) = (∑ i ∈ Finset.range k, A i) v
  simp only [sum_apply, map_sum]
  exact Finset.sum_congr rfl fun i _ => hTerm i


end QG.Scalar.Integration.RegisteredSplitting
