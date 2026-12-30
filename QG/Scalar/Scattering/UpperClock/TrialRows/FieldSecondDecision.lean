import QG.Scalar.Scattering.UpperClock.TrialRows.FieldCoarseDecision
import QG.Scalar.Scattering.LowerClock.FieldCompression

/-! A common coefficient and field action for the second trial decision. -/

noncomputable section
open Filter Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral

namespace QG.Scalar.Scattering

open QG.Scalar.Binding.BoundedBlockSpectrum (boundedSpectrum boundedSpectrum_operator)
open private times_neBot from QG.Scalar.Scattering.Radial.RadialTranslateComposition
open private coarseFreeEnergy_selfAdjoint from QG.Scalar.Scattering.UpperClock.Operators.UpperCoarseTrial
open private inducedFree_cut_commutes inducedFree_cut_noEigen
  from QG.Scalar.Scattering.UpperClock.TrialRows.FieldInducedFree

set_option autoImplicit false

/-- The second block intertwines with its induced counterpart, including
both full input columns of the Gram perturbation. -/
private theorem PhaseRealization.Intertwines.secondBlock
    {ι : Type*} {l : Filter ι} {G H : Hilbert} {J : PhaseRealization l G H}
    {U E C : Op H} {V A B : Op G}
    (hU : J.Intertwines J U V) (hE : J.Intertwines J E A) (hC : J.Intertwines J C B)
    (hUa : IsSelfAdjoint U) (hEa : IsSelfAdjoint E) (hCa : IsSelfAdjoint C)
    (hVa : IsSelfAdjoint V) (hAa : IsSelfAdjoint A) (hBa : IsSelfAdjoint B) (s : ℝ) :
    J.Intertwines J (secondTrialBlock U E C s) (secondTrialBlock V A B s) := by
  have hCompl := J.intertwines_one.sub hU
  unfold secondTrialBlock secondTrialGram
  simp only [star_mul, star_sub, star_one, hUa.star_eq, hEa.star_eq, hCa.star_eq,
    hVa.star_eq, hAa.star_eq, hBa.star_eq]
  exact ((hU.mul (hE.add hC)).mul hU).add
    ((((hU.mul hC).mul (hC.mul hU)).add
      ((hU.mul (hE.mul hCompl)).mul ((hCompl.mul hE).mul hU))).smul (s : ℂ))

variable {c : Constants}

/-- One coefficient for the second trial meets the physical Gram budget and
gives atom-free cuts preserving both field closures at every prescribed positive boundary. -/
theorem exists_fieldSecondDecision (x : Realized c) {U C : Op x.H}
    (hU : IsStarProjection U) (hC : IsSelfAdjoint C) {d : ℝ} (hd : 0 < d)
    (hSupport : x.F.energy.P (Iio (2*d)) * U = U)
    (hUact : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) U)
    (hCact : ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) C)
    {ι : Type*} [Countable ι] (b : ι → ℝ) (hb : ∀ j, 0 < b j) :
    let E := coarseFreeEnergy x d
    ∃ s : ℝ, 0 < s ∧ ‖(s : ℂ) • secondTrialGram U E C‖ ≤ Real.exp (-d) ∧
      ∀ j,
        let S := boundedSpectrum (secondTrialBlock U E C s)
          (secondTrialBlock_selfAdjoint hU (coarseFreeEnergy_selfAdjoint x hd) hC s)
        S.P {b j} = 0 ∧
          ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (S.P (Iio (b j))) := by
  classical
  intro E
  let P := x.F.energy.P (Iio (2*d))
  let F := E * P
  have hE := coarseFreeEnergy_selfAdjoint x hd
  have hF : IsSelfAdjoint F := by
    change star (E * P) = E * P
    rw [star_mul, hE.star_eq, (x.F.energy.symm _ measurableSet_Iio).star_eq,
      (inducedFree_cut_commutes x hd).eq]
  have hFU : F * U = E * U := by
    change (E * P) * U = E * U
    rw [mul_assoc, hSupport]
  obtain ⟨R⟩ := exists_fieldRealization x
  choose V hVint using fun out => (R.fieldAction_iff_intertwines out U).mp (hUact out)
  have hV (out : Bool) : IsStarProjection (V out) := by
    let := times_neBot out
    exact (hVint out).projection hU
  choose A hA hAint using fun out => R.exists_selfAdjoint_intertwines out hE
    (fieldCoarseFreeEnergy x hd out)
  choose B hB hBint using fun out => R.exists_selfAdjoint_intertwines out hC (hCact out)
  choose D hD hDint using fun out => R.exists_selfAdjoint_intertwines out hF
    ((fieldCoarseFreeEnergy x hd out).comp (fieldFamilies_energy x measurableSet_Iio out))
  have hDV (out : Bool) : D out * V out = A out * V out := by
    let := times_neBot out
    have h := (hDint out).mul (hVint out)
    rw [hFU] at h
    exact h.unique ((hAint out).mul (hVint out))
  let L : Option Bool → Hilbert
    | none => x.H
    | some _ => R.G
  let row : (i : Option Bool) → Op (L i)
    | none => U
    | some out => V out
  let free : (i : Option Bool) → Op (L i)
    | none => E
    | some out => A out
  let cutFree : (i : Option Bool) → Op (L i)
    | none => F
    | some out => D out
  let interaction : (i : Option Bool) → Op (L i)
    | none => C
    | some out => B out
  have hRow : ∀ i, IsStarProjection (row i) := fun
    | none => hU
    | some out => hV out
  have hFree : ∀ i, IsSelfAdjoint (free i) := fun
    | none => hE
    | some out => hA out
  have hCutFree : ∀ i, IsSelfAdjoint (cutFree i) := fun
    | none => hF
    | some out => hD out
  have hInteraction : ∀ i, IsSelfAdjoint (interaction i) := fun
    | none => hC
    | some out => hB out
  have hOnRow : ∀ i, cutFree i * row i = free i * row i := fun
    | none => hFU
    | some out => hDV out
  let S (i : Option Bool) := boundedSpectrum (cutFree i) (hCutFree i)
  have hGraph (i : Option Bool) (v : (L i).E) (hv : row i v = v) :
      Graph (S i).operator v (free i v) := by
    change Graph (boundedSpectrum (cutFree i) (hCutFree i)).operator v (free i v)
    rw [boundedSpectrum_operator, everywhereGraph]
    have h := DFunLike.congr_fun (hOnRow i) v
    change cutFree i (row i v) = free i (row i v) at h
    simpa only [hv] using h
  have hFreeAtom (i : Option Bool) (j : ι) : (S i).P {b j} = 0 := by
    apply boundedSpectrum_point_eq_zero_of_noEigen
    cases i with
    | none => exact inducedFree_cut_noEigen x hd (hb j)
    | some out =>
      exact fieldInducedFreeCut_noEigen x out R.G R.D R.dense (R.signed out) (R.signed_core out)
        hd (D out) (hD out) (hDint out) (hb j)
  obtain ⟨s, hs, hBudget, hAtom⟩ := exists_commonSecondTrialCoefficient_noAtoms
    (H := L) (fun _ => inferInstance) S row free interaction hRow hFree hInteraction hGraph
    (fun _ => b) (fun _ => hb) hFreeAtom (fun _ => Real.exp (-d)) (fun _ => Real.exp_pos _)
  refine ⟨s, hs, hBudget none, fun j => ⟨hAtom none j, fun out => ?_⟩⟩
  have hInt := (hVint out).secondBlock (hAint out) (hBint out)
    hU.isSelfAdjoint hE hC (hV out).isSelfAdjoint (hA out) (hB out) s
  have hCut := hInt.boundedSpectrum_Iio (secondTrialBlock_selfAdjoint hU hE hC s)
    (secondTrialBlock_selfAdjoint (hV out) (hA out) (hB out) s) (b j) (hAtom (some out) j)
  exact (R.fieldAction_iff_intertwines out _).mpr ⟨_, hCut⟩

end QG.Scalar.Scattering
