import QG.Canonical.AppliedStress
import QG.Boson.GraphEstimates
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

/-! Continuous field graph values at the freely offset split-row inputs. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Boson.Removal (graphInverse graphInverse_iff)
open QG.Canonical.AppliedStress (fifth)
open private assigned_field_vacuum from QG.Scalar.Fields.Returns.Closing.RareReturnPhysicalDifference

set_option autoImplicit false

/-- The field identification transports the entire maximal Stone graph. -/
theorem labSplitGraph_transport {c : Constants} {x : Realized c}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) (z : Label) (u y : x.H.E) :
    Graph (a.field S b z).operator u y ↔ Graph (x.D.field z).operator (x.J u) (x.J y) := by
  have hLaw : ∀ v, (x.D.field z).law (x.J v) = (a.field S b z).law v := by
    apply stone_law (a.stone S b z) (x.D.stone z) x.J
    intro t v
    change x.D.S.act (.disp (t • z)) (x.J v) = x.J ((a.cutField S b).W (t • z) v)
    rw [x.Q.fields, x.J.symm_apply_apply, hx]
    rfl
  exact transferGraph hLaw freqMeas u y

/-- Every fifth-domain input has continuous physical field values along its
free offset, and the vacuum has continuous field values on the same labels. -/
theorem labSplitGraph {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E),
      (∀ v, Continuous (fun p : ℝ × Label => Y v p.1 p.2)) ∧ Continuous V ∧
        (∀ v s z, Graph (x.D.field z).operator (Lab.offset x s v.val) (Y v s z)) ∧
        (∀ z, Graph (x.D.field z).operator x.o (V z)) := by
  let E := x.F.energy
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hScale : PowerScale S c.hbar E := by
    change PowerScale S c.hbar x.F.energy
    rw [hF]
    exact S.energyScale c.quantum
  obtain ⟨T, hT, hGraph, _⟩ := a.regularized b hScale
  have hFirst (v : fifth x) : ∃ w, Graph (E.power 1) (x.J.symm v.val) w := by
    have hDom : x.J.symm v.val ∈ (E.power 5).domain := v.property.2
    have hFive : Graph (E.power 5) (x.J.symm v.val) (E.power 5 ⟨_, hDom⟩) := ⟨hDom, rfl⟩
    obtain ⟨w, hw, _⟩ := powerMono hScale.nonnegative (by norm_num : (1 : ℝ) ≤ 5) hFive
    exact ⟨w, hw⟩
  choose W hW using hFirst
  let Y (v : fifth x) (s : ℝ) (z : Label) : x.H.E := x.J (T z (x.F.free s (W v)))
  let V (z : Label) : x.H.E := x.J (T z x.o)
  have hFree (u : x.H.E) : Continuous (fun s : ℝ => x.F.free s u) := by
    simp_rw [← translations_time x.F]
    have hTime : Continuous (fun s : ℝ => ((-s, 0) : Four)) :=
      continuous_neg.prodMk continuous_const
    exact (translations_strong (hbar := c.hbar) x.F.charge u).comp hTime
  refine ⟨Y, V, ?_, ?_, ?_, ?_⟩
  · intro v
    exact x.J.continuous.comp
      ((hT.comp continuous_snd).clm_apply ((hFree (W v)).comp continuous_fst))
  · exact x.J.continuous.comp (hT.clm_apply continuous_const)
  · intro v s z
    change Graph (x.D.field z).operator (x.J (x.F.free s (x.J.symm v.val)))
      (x.J (T z (x.F.free s (W v))))
    apply (labSplitGraph_transport a S b hx z _ _).mp
    have hPower : Graph (E.power 1) (x.F.free s (x.J.symm v.val)) (x.F.free s (W v)) :=
      boundedPreserves (powerMeas 1) (forwardBB c.hbar s) (hW v)
    have hInput := (graphInverse_iff hScale.nonnegative 1 _ _).mp
      (by simpa only [Nat.cast_one] using hPower)
    rw [hInput]
    exact hGraph z _
  · intro z
    have hVac : Graph (E.power 1) x.o x.o := by
      rw [show x.o = x.F.o from x.Q.vacuum]
      simpa only [zero_add] using (powerOne E x.F.o 0).mpr (vacuum_energy x.F)
    have hInv := (graphInverse_iff hScale.nonnegative 1 _ _).mp
      (by simpa only [Nat.cast_one] using hVac)
    have hVacGraph := hGraph z x.o
    rw [← hInv] at hVacGraph
    have h := (labSplitGraph_transport a S b hx z _ _).mp hVacGraph
    simpa only [assigned_field_vacuum hf, V] using h

end QG.Scalar.Fields
