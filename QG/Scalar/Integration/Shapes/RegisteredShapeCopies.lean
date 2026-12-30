import QG.Scalar.Integration.Shapes.RegisteredShapeGram
import QG.Scalar.Integration.Shapes.RegisteredShapeShift

/-! One physical isometry advances every signed slot of every raw
flight. The scalar and residual waves stay fixed on its whole orbit. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw Canonical.PolygonView
open Canonical.EmissionSpace (Copies Placed signed)
open QG.Scalar.Microscopic.PhysicalPolygonResidualSupport (Windows)
open QG.Scalar.Microscopic.PhysicalPolygonFocusSeparation (occupied_inner_eq_zero)

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option quotPrecheck false

variable {c : Constants} {active : ScalarModel.BH.IdleLaw.Setting → Prop} {n first : ℕ}
    (D : Family active n first) (q : Fin n)
    (floor : ∀ t : {s // active s}, first ≤ t.val.1) (x : Realized c)

local notation "A[" t "]" => D.chart q floor t
local notation "p[" t "]" => D.packed q floor t

variable (d : ∀ t : {s // active s}, Mesh t.val) (initial : {s // active s} → ℕ) (τ C : {s // active s} → ℝ)
    (hw : ∀ t : {s // active s}, Windows t.val (C t))

local notation "Input[" t "]" => SlotIndex x p[t] (d t) (initial t) (τ t) (C t)
local notation "S[" t "]" => D.chain q floor t (d t)
local notation "packet[" t "," k "]" => (S[t]).shapes k

include hw in
/-- All keys share one shift. A vector with any admissible residual,
including one outside the original feed, is sent to a placement on
the successor shape for the same frame, radial bin and signs. -/
theorem exists_copies :
    ∃ U : Iso x.H x.H, Nonempty (∀ t : {s // active s}, Copies (x := x) QG.Scalar.Binding.radiusCalibration
      (initial t) (τ t) (C t) (d t) (D.shapes q floor t) U) := by
  let Labels : Type := Σ t : {s // active s}, Input[t]
  let v (k : ℕ) (i : Labels) : x.H.E := D.vector q floor i.1 (hw i.1) packet[i.1,k] i.2
  have placed (t : {s // active s}) (k : ℕ) (i : Input[t]) :
      Placed x A[t] (signed packet[t,k] (d t) i.slot i.signs i.key i.reverse)
        i.residual (v k ⟨t, i⟩) :=
    D.vector_placed q floor t (hw t) packet[t,k] i
  have across {s t : {s // active s}} (hne : s ≠ t) (k l : ℕ) (i : Input[s]) (j : Input[t]) :
      ⟪v k ⟨s,i⟩, v l ⟨t,j⟩⟫_ℂ = 0 :=
    occupied_inner_eq_zero A[s] A[t] (D.geometry q floor s x).2.2.2.1
      (D.geometry q floor t x).2.2.2.1 (D.separated q floor hne)
      (placed s k i).1 (placed t l j).1
  have gram (k : ℕ) : Matrix.gram ℂ (v k) = Matrix.gram ℂ (v (k+1)) := by
    ext ⟨s,i⟩ ⟨t,j⟩
    change ⟪v k ⟨s,i⟩, v k ⟨t,j⟩⟫_ℂ = ⟪v (k+1) ⟨s,i⟩, v (k+1) ⟨t,j⟩⟫_ℂ
    by_cases h : s = t
    · subst t
      exact D.vector_gram q floor s (hw s) packet[s,k] packet[s,k+1] i j
    · rw [across h, across h]
  have apart (k l : ℕ) (hne : k ≠ l) (a b : Labels) : ⟪v k a, v l b⟫_ℂ = 0 := by
    obtain ⟨s,i⟩ := a
    obtain ⟨t,j⟩ := b
    by_cases h : s = t
    · subst t
      apply QG.Scalar.Microscopic.PhysicalAdmittedColours.placed_inner_eq_zero (placed s k i) (placed s l j)
      refine fun _ => ae_of_all _ fun a _ => ?_
      by_cases hz : signed packet[s,k] (d s) i.slot i.signs i.key i.reverse a.energy a.shape = 0
      · exact Or.inl hz
      · refine Or.inr (not_ne_iff.mp fun hn => ?_)
        exact disjoint_left.mp ((S[s]).disjoint hne)
          ((S[s]).support k i.slot i.signs i.key i.reverse _ _ hz)
          ((S[s]).support l j.slot j.signs j.key j.reverse _ _ hn)
    · exact across h k l i j
  obtain ⟨U, shift⟩ := exists_shift (H := x.H) v gram apart
  refine ⟨U, ⟨fun t => ⟨(S[t]).shapes, (S[t]).original, (S[t]).colours,
    (S[t]).disjoint, (S[t]).support, ?_, ?_⟩⟩⟩
  · intro F hF k z e j rev
    exact ⟨_, placed t k ⟨F, hF, z, e, j, rev⟩⟩
  · intro F hF k z e j rev u hu
    let i : Input[t] := ⟨F, hF, z, e, j, rev⟩
    have he : u = v k ⟨t,i⟩ := D.eq_vector q floor t (hw t) packet[t,k] i hu
    rw [he, shift]
    exact placed t (k+1) i

end QG.Scalar.Integration.RegisteredEmission.ShapeGrid.Family
