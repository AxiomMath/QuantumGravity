import QG.Approximation.Regulators.ControlledModel
import QG.Approximation.Regulators.OrientedResidual
import QG.Approximation.Regulators.ResidualPower

/-! First-order comparison in every number graph, after subtracting the true minima. The permanent reference can vary inside the family. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {n g s w u : ℕ} {b : HilbertBasis (Occupation n) ℂ H.E}
    {C κ Δ hbar δ : ℝ} {D : ℕ → ℝ} {T V : Entries n}
    {O W : ScalarModel.Oscillator H hbar g s} {r : H.E}

def insertionCost (n w u : ℕ) (C : ℝ) (D : ℕ → ℝ) (p : ℕ) :=
  sparseCost n w p * groundBound C D (p+u)

def groundCost (n w u : ℕ) (C Δ : ℝ) (D : ℕ → ℝ) (p : ℕ) :=
  let B := insertionCost n w u C D
  D p * residualCost C ((2 / (7*Δ/8)) * B 0) (fun q => D q * B (u*q)) p

namespace ControlledModel
variable (h : ControlledModel b w u C D T O) (h' : ControlledModel b w u C D V W)
include h h'

theorem residual (he : EntryOrder w u δ
    (translateEntries T (-O.bottom) - translateEntries V (-W.bottom))) :
    ∃ y, Graph O.dyn.energy.operator W.dyn.S.vacuum y ∧
      ∀ p : ℕ, InPower b p y (insertionCost n w u C D p * δ) := by
  obtain ⟨y,hy,_⟩ := h.energy.matrix.action h.energy.columns (h'.ground (0+u))
  refine ⟨y,hy,fun p => ?_⟩
  have hb := he.difference h.energy.columns h'.energy.columns (h'.ground (p+u)) hy W.dyn.zero
  rw [sub_zero] at hb
  exact hb.mono (by unfold insertionCost; exact le_of_eq (by ring))

theorem vacuum_error (he : EntryOrder w u δ
    (translateEntries T (-O.bottom) - translateEntries V (-W.bottom)))
    (ht : Cutoffs.Trial O r κ Δ) (ho : Cutoffs.Oriented O.dyn r)
    (ht' : Cutoffs.Trial W r κ Δ) (ho' : Cutoffs.Oriented W.dyn r) (p : ℕ) :
    InPower b p (O.dyn.S.vacuum-W.dyn.S.vacuum) (groundCost n w u C Δ D p * δ) := by
  obtain ⟨y,hy,hb⟩ := h.residual h' he
  obtain ⟨A,ha,hp⟩ := h.powers
  have hs : Graph A.operator (W.dyn.S.vacuum-O.dyn.S.vacuum)
      (O.bottom • (W.dyn.S.vacuum-O.dyn.S.vacuum) + y) := by
    rw [ha,smul_sub,show ∀ v z : H.E, v-z+y = (y+v)-z by intros; abel]
    exact graphSub ((O.shifted _ _).mp hy) O.attained
  have hΔ : 0 < 7*Δ/8 := by have := ht.gap; positivity
  let B := insertionCost n w u C D
  have hx : ‖W.dyn.S.vacuum - O.dyn.S.vacuum‖ ≤ ((2 / (7*Δ/8)) * B 0) * δ := by
    rw [mul_assoc]
    exact (oriented_residual ht ho (Cutoffs.vacuumNorm _)
      ⟨_,norm_nonneg _,ht'.phase ho'⟩ hy).trans
        (mul_le_mul_of_nonneg_left (hb 0).norm (by positivity))
  have hc (q : ℕ) : A.graphBound q y (D q * B (u*q) * δ) := by
    rw [mul_assoc]
    exact hp.graph_upper (hb _)
  have hz := hp.graph_lower (p := p) (residual_power hp.positive h.bound hx hs
    (D := fun q => D q * B (u*q)) hc p)
  exact hz.symm.mono (by unfold groundCost; rw [mul_assoc])

end ControlledModel
end QG.Approximation
