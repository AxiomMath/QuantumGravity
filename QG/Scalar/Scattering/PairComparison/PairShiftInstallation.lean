import QG.Scalar.Scattering.PairComparison.PairShiftOperator
import QG.Scalar.Scattering.PairComparison.PairShiftEntry

/-! The lower shift for the independent pair comparison uses both
raising terms on scalar inputs and their Hilbert adjoint. -/

noncomputable section
open NormedSpace
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass RadialGroup
open Canonical.LowerClock (low)

theorem exists_pairShift {c : Constants} (x : Realized c) (ϑ : Cutoff)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass/2) :
    ∃ S : Flow x, S.entries (pairShiftEntry x (hardShiftData c hB hb)) ∧
      ∀ s, (∀ v, low x B (S.run s v - v) = S.run s v - v) ∧
        GraphControl x.F.energy (S.run s) ∧ DS.jointPowers x.F (S.run s) ∧
        ∀ out, FieldAction out (fieldFamilies x) (fieldFamilies x) (unitaryOp (S.run s)) ∧
          translates x (S.run s) out 1 := by
  obtain ⟨R,he,hgate,hstep,hlim,hfield⟩ := exists_pairShiftOperator x ϑ hB hb
  let X := R - R.adjoint
  have hX : X.adjoint = -X := by simp [X, neg_sub]
  refine ⟨pairShiftFlow X hX, pairShiftFlow_entries hB hb R he hX, fun s => ?_⟩
  obtain ⟨hd,hg,hn,ht⟩ := pairShiftFlow_bounds X hX hB hgate hstep hlim s
  refine ⟨hd,hg,hn,fun out => ⟨?_,ht out⟩⟩
  have eq : unitaryOp ((pairShiftFlow X hX).run s) = exp (s • X) :=
    ContinuousLinearMap.ext (pairShiftFlow_apply X hX s)
  rw [eq, RCLike.real_smul_eq_coe_smul (K := ℂ), RCLike.ofReal_eq_complex_ofReal]
  exact fieldFamilies_exp ((hfield out).smul _)

end QG.Scalar.Scattering
