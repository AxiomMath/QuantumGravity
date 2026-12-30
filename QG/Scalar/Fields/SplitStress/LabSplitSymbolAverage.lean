import QG.Scalar.Fields.SplitStress.LabSplitSymbol
import QG.Scalar.Fields.SplitStress.LabSplitFubini

/-! The finite ordinary coherent form as a time-space average. -/

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Boson Removal
open Canonical.AppliedStress (timeBump centerBump)

set_option autoImplicit false

/-- The absolutely integrable time-space expression for the ordinary split
form on coherent vectors, with the original Fock overlap. -/
theorem labSplitOrdinaryForm_average {H : Hilbert} (S : Sectors H)
    (c : Constants) (R : Smoothing) (h : Mat3) (i j : Index)
    {ρ : ℝ} (hρ : 0 < ρ) (r : Space3) (n : ℕ)
    (hh : h.PosDef) (hclose : ∀ a b, |h a b - (1 : Mat3) a b| ≤ 3/16)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    let F (p : ℝ × Space3) :=
      let A := amplitude c.hbar (labSplitAxes c h (labSplitBump R n p.2) i)
      let B := amplitude c.hbar (labSplitAxes c h (labSplitBump R n p.2) j)
      ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
        ((pairAmp (freeFlight p.1 f) A - pairAmp A (freeFlight p.1 g)) *
          (pairAmp B (freeFlight p.1 g) - pairAmp (freeFlight p.1 f) B) *
          Complex.exp (pairAmp f g))
    Integrable F ∧ labSplitOrdinaryForm S c R h i j ρ r n (S.expVec f) (S.expVec g) = ∫ p, F p := by
  intro F
  let L (a b : Index) (e e' : Bool) (u v : Amp) (p : ℝ × Space3) :=
    (timeBump R ρ p.1 : ℂ) * (centerBump R ρ r p.2 : ℂ) *
      labSplitFlightPair c R h n a e u p.1 p.2 * labSplitFlightPair c R h n b e' v p.1 p.2
  let mixed (a b : Index) := L a b true false f g
  let creation := L i j true true f f
  let annihilation := L i j false false g g
  have hMixed (a b : Index) : Integrable (mixed a b) ∧
      (∫ p, mixed a b p) = ∫ q : MomentumPair,
        labSplitMixedPair c R h a b sc sc ρ r n q * conj (f q.1 sc) * g q.2 sc := by
    obtain ⟨hInt, _, hEq⟩ := labSplitFlightPair_fubini c R h hρ r n a b true false hf hg
    refine ⟨hInt, ?_⟩
    simpa only [mixed, L, labSplitLegConj, labSplitLegSign, labSplitScalarAmplitude, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, Bool.not_false, one_mul, neg_one_mul, ← sub_eq_add_neg,
      labSplitMixedPair, mul_assoc] using hEq
  have hCreation : Integrable creation ∧
      (∫ p, creation p) = ∫ q : MomentumPair,
        labSplitOrdinaryCreation c R h i j sc sc ρ r n q * conj (f q.1 sc) * conj (f q.2 sc) := by
    obtain ⟨hInt, _, hEq⟩ := labSplitFlightPair_fubini c R h hρ r n i j true true hf hf
    refine ⟨hInt, ?_⟩
    simpa only [creation, L, labSplitLegConj, labSplitLegSign, labSplitScalarAmplitude, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_true, one_mul, labSplitOrdinaryCreation, mul_assoc] using hEq
  have hAnnihilation : Integrable annihilation ∧
      (∫ p, annihilation p) = ∫ q : MomentumPair,
        labSplitOrdinaryAnnihilation c R h i j sc sc ρ r n q * g q.1 sc * g q.2 sc := by
    obtain ⟨hInt, _, hEq⟩ := labSplitFlightPair_fubini c R h hρ r n i j false false hg hg
    refine ⟨hInt, ?_⟩
    simpa only [annihilation, L, labSplitLegConj, labSplitLegSign, labSplitScalarAmplitude, ite_true, ite_false,
      Bool.false_eq_true, Bool.not_false, neg_one_mul, ← neg_add, labSplitOrdinaryAnnihilation,
      mul_assoc] using hEq
  let D (p : ℝ × Space3) := (mixed i j p + mixed j i p) - (creation p + annihilation p)
  have hMixedSum : Integrable (fun p => mixed i j p + mixed j i p) :=
    (hMixed i j).1.add (hMixed j i).1
  have hPureSum : Integrable (fun p => creation p + annihilation p) :=
    hCreation.1.add hAnnihilation.1
  have hD : Integrable D := hMixedSum.sub hPureSum
  have hF : F = fun p => D p * Complex.exp (pairAmp f g) := by
    funext p
    simp only [F, D, mixed, creation, annihilation, L, Complex.ofReal_mul, labSplitFlightPair,
      ite_true, ite_false, Bool.false_eq_true]
    ring
  rw [hF]
  refine ⟨hD.mul_const _, ?_⟩
  rw [labSplitOrdinaryForm_coherent S c R h i j hρ r n hh hclose hf hg, integral_mul_const]
  congr 1
  symm
  change (∫ p, (mixed i j p + mixed j i p) - (creation p + annihilation p)) = _
  rw [integral_sub hMixedSum hPureSum,
    integral_add (hMixed i j).1 (hMixed j i).1, integral_add hCreation.1 hAnnihilation.1,
    (hMixed i j).2, (hMixed j i).2, hCreation.2, hAnnihilation.2]

end QG.Scalar.Fields
