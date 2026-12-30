import QG.Approximation.GramKernels.ProbeAction
import QG.Approximation.GramKernels.ProbeStability
import QG.Approximation.GramKernels.FoldedWords
import QG.Approximation.GramKernels.EqualTimeLaws

/-! Compute the Gram tests for an expansion before taking any estimates. The coherent summands carry an arbitrary finite multiplicity Gram matrix. -/

noncomputable section
open Filter Set
open scoped Topology InnerProductSpace ComplexConjugate ContDiff
namespace QG.Approximation
open ScalarModel QG.Spectral

variable {ι : Type} {H : Hilbert} {c : Constants} {D : Dynamics H c.hbar}
    {C : Continuum c.hbar} {k j : ℕ} {V : ActivePlane} {L : LabelLists} {B δ ε : ℝ}

def samplePair (G : FormPair) (a b : Label) (w : List Pulse) :=
  shared G a b * Script.test (asScript w) (readings G (inputs w) a b)

namespace Expansion

variable (E : Expansion (c := c) V D k)

def anchor (i a) := V.label (E.shift i a)

def gainAt (i j a b) := conj (E.coeff i a) * E.coeff j b * ⟪E.ground i a,E.ground j b⟫_ℂ

def answer (i j) (w : List Pulse) :=
  ∑ a, ∑ b, E.gainAt i j a b * samplePair (fullForm c.hbar) (E.anchor i a) (E.anchor j b) w

abbrev Indices (i j) := Fin (E.count i) × Fin (E.count j)

def weights (i j) (x : E.Indices i j) :=
  E.gainAt i j x.1 x.2 * shared (fullForm c.hbar) (E.anchor i x.1) (E.anchor j x.2)

def dataAt (i j) (z : ι → Label) (x : E.Indices i j) :=
  readings (activeForm c.hbar V) z (E.anchor i x.1) (E.anchor j x.2)

end Expansion

namespace Expansion

variable (E : Expansion (c := c) V C.D k)

theorem finite_mode (i a) :
    E.mode i a = (V.restrict (current C.D)).W (E.anchor i a) (E.ground i a) := by
  simp only [ActivePlane.restrict,anchor,V.fix]
  rfl

theorem same_shared (i j a b) :
    shared (fullForm c.hbar) (E.anchor i a) (E.anchor j b) =
      shared (activeForm c.hbar V) (E.anchor i a) (E.anchor j b) := by
  simp only [shared,anchor,activeForm_eq,V.fix]

theorem term_value [Fintype ι] (hr : ∀ i a, (current C.D).ReadyAt (E.mode i a))
    (i j a b) (w : Script ι) (z : ι → Label) :
    ⟪E.mode i a,(V.restrict (current C.D)).act (w.play z) (E.mode j b)⟫_ℂ =
      shared (fullForm c.hbar) (E.anchor i a) (E.anchor j b) *
        ⟪E.ground i a,E.ground j b⟫_ℂ * Script.test w (E.dataAt i j z (a,b)) := by
  have hb := V.ready (hr j b)
  rw [E.finite_mode j b] at hb
  rw [E.finite_mode i a,E.finite_mode j b,E.same_shared]
  exact (V.law (D := C.D) C.skew).compute (V.vacua (C := C) _ _) z _ hb w _

theorem active_blend [Fintype ι] (hr : ∀ i a, (current C.D).ReadyAt (E.mode i a))
    (i j) (w : Script ι) (z : ι → Label) :
    Script.blend w (E.weights i j) (E.dataAt i j z) 0 =
      ⟪E.sum i,(V.restrict (current C.D)).act (w.play z) (E.sum j)⟫_ℂ := by
  rw [Script.blend,Fintype.sum_prod_type,sum,sum,
    (Snapshot.ReadyAt.sum (fun b => V.ready (hr j b)) _).2,sum_inner]
  apply Finset.sum_congr rfl
  intro a _
  rw [inner_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [add_zero,inner_smul_left,inner_smul_right,E.term_value hr]
  unfold weights gainAt
  ring

end Expansion
end QG.Approximation
