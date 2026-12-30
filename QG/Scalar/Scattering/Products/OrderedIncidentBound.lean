import QG.Scalar.Scattering.Products.OrderedBound
import QG.Scalar.Scattering.Products.OrderedIncident
import QG.Scalar.Scattering.Products.OrderedAxis

/-! The physical singleton bounds and the final ordered normalization. -/

noncomputable section

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

/-- Both incident singleton terms satisfy time-uniform Gram bounds on their input. -/
theorem orderedIncident_bound (z : Residues p f w) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {n : ℕ} (j : Fin n → MarkKind) (i : Fin n) :
    OrderedBound {i} (fun t g => p.single (freeFlight t (z.undo (j i) (g i)))) ∧
      OrderedBound {i}
        (fun t g => markComplex (j i) (orderedShift S) (freeFlight t (z.undo (j i) (g i)))) := by
  classical
  choose U hNorm hAct hSupport using (fun t : ℝ => exists_incidentOperator z (j i) t)
  have hSingle : OrderedBound {i} (fun t g => p.single (freeFlight t (z.undo (j i) (g i)))) :=
    (OrderedBound.single p i U hNorm).congr fun t g hg => hAct t (g i) (hg i)
  obtain ⟨T, -, hT, -⟩ := exists_orderedShift p S hF (j i)
  exact ⟨hSingle, (hSingle.map T).congr fun t g hg =>
    hT _ (incident_valid z (j i) t (hg i))⟩

/-- The factorial normalization and the unitary (J) preserve the Gram bound. -/
theorem orderedNormalize_bound {n : ℕ} {b : ℝ → (Fin n → Amp) → x.H.E}
    (h : OrderedBound Finset.univ b) :
    OrderedBound Finset.univ (fun t g => (Real.sqrt (n.factorial : ℝ))⁻¹ • x.J (b t g)) := by
  let T : Op x.H :=
    (Real.sqrt (n.factorial : ℝ))⁻¹ • x.J.toContinuousLinearEquiv.toContinuousLinearMap
  exact h.map T

end QG.Scalar.Scattering
