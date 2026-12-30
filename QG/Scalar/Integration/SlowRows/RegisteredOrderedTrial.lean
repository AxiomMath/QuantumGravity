import QG.Scalar.Fields.Transfers.MovingOrderedWaitForms
import QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
import QG.Scalar.Integration.SlowRows.RegisteredShellTrial
import QG.Scalar.Fields.Operators.OrientedSource
import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

/-! Apply the full ordered trial on the original registered carrier. -/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Integration

open ScalarModel Witness Boson QG.Approximation Recognition Spectral Fields Scattering
open private wave_eq_of_operator_eq from QG.Scalar.Integration.SlowRows.RegisteredLowerRadialEnds
open private actualWait_symm from QG.Scalar.Fields.Operators.OrientedSource

variable {c : Constants} {x : Realized c} {a ζ : ℝ}

private theorem freeEnergy_nonnegative (x : Realized c) : x.F.energy.nonnegative := by
  rw [Spectrum.nonnegative, x.F.totalEnergy _ measurableSet_Iio]
  exact positiveMarginal x.F.charge (Boson.charge_future x.F c.quantum.le)

/-- The trial constructed from the original shell list has the free domain,
the measured relative form estimate, and exact free action off the shells. -/
theorem exists_registeredOrderedTrial (A : ℕ → MovingOrderedWaitShell x.H)
    (D : TrialShellBounds x.F.energy (fun j => (A j).interaction ((2 : ℝ)^j)) a ζ)
    (hζ : ζ < 1) :
    ∃ T : Spectrum x.H, T.operator = D.operator ∧ T.nonnegative ∧
      Stone T (movingOrderedFreeGroup T).U ∧
      T.operator.domain = x.F.energy.operator.domain ∧
      (∀ v w, Graph T.operator v w ↔ ∃ b, Graph x.F.energy.operator v b ∧
        w = b + ∑' j, (A j).interaction ((2 : ℝ)^j) v) ∧
      (∀ v w, Graph x.F.energy.operator v w → (∀ j, x.F.energy.P (trialShell a j) v = 0) →
        Graph T.operator v w) ∧
      (∀ v : x.F.energy.operator.domain,
        |(⟪(v : x.H.E), D.operator v⟫_ℂ).re -
          (⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re| ≤
          ζ * (⟪(v : x.H.E), x.F.energy.operator v⟫_ℂ).re) := by
  obtain ⟨T, hStone, hT, hGraph, hOutside⟩ :=
    movingOrderedWait_exists_spectrum (freeEnergy_nonnegative x) D hζ
  obtain ⟨hPos, hForm⟩ :=
    movingOrderedWait_spectrum_nonnegative (freeEnergy_nonnegative x) D hζ.le hT
  refine ⟨T, hT, hPos, hStone, ?_, hGraph, hOutside, hForm⟩
  rw [hT, ← D.operator_domain]

/-- At a physical edge the bounded interaction acting on the original
free cap is the cap of the difference of the two maximal generators. -/
theorem orderedTrial_edge_graph {C : ℕ → Op x.H} {T : Spectrum x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hT : T.operator = D.operator)
    {b : ℝ} (hb : 0 < b) (v : x.H.E) :
    let P := x.F.energy.P (Iic (32*b))
    ∃ w, Graph T.operator (P v) w ∧
      D.compression (32*b) v = P (w - coarseFreeEnergy x b (P v)) := by
  intro P
  have hFree := coarseFreeEnergy_graph (x := x) hb v
  let u : x.F.energy.operator.domain := ⟨P v,hFree.choose⟩
  refine ⟨D.operator u, ?_, ?_⟩
  · rw [hT]
    exact ⟨hFree.choose, rfl⟩
  · rw [coarseShellCompression_eq x D hb v]
    apply congrArg P
    change D.interaction u = x.F.energy.operator u + D.interaction u - coarseFreeEnergy x b (P v)
    rw [hFree.choose_spec, add_sub_cancel_left]

/-- On the exact free spectral complement of all ordered shells the
trial and free phase agree at every signed time, on the entire Hilbert space. -/
theorem orderedTrial_offShell_group {C : ℕ → Op x.H} {T : Spectrum x.H}
    (D : TrialShellBounds x.F.energy C a ζ) (hT : T.operator = D.operator)
    (t : ℝ) (v : x.H.E) :
    let P := x.F.energy.P ((⋃ j : ℕ, trialShell a j)ᶜ)
    (movingOrderedFreeGroup T).U t (P v) = (movingOrderedFreeGroup x.F.energy).U t (P v) := by
  let S := (⋃ j : ℕ, trialShell a j)ᶜ
  let E := x.F.energy
  let P := E.P S
  have hS : MeasurableSet S := (MeasurableSet.iUnion (fun _ => measurableSet_Icc)).compl
  have hzero (j : ℕ) : E.P (trialShell a j) * P = 0 := by
    have hEmpty : trialShell a j ∩ S = ∅ :=
      disjoint_iff_inter_eq_empty.mp (disjoint_compl_right_iff_subset.mpr (subset_iUnion (trialShell a) j))
    change E.P (trialShell a j) * E.P S = 0
    rw [← E.inter _ _ (show MeasurableSet (trialShell a j) from measurableSet_Icc) hS, hEmpty]
    ext u : 1
    exact (lawZero _ MeasurableSet.empty u).mp measure_empty
  have hGraph (u w : x.H.E) (h : Graph E.operator u w) : Graph T.operator (P u) ((1 : ℝ) • P w) := by
    have hu : Graph E.operator (P u) (P w) := by
      change Graph (E.mult freq) (E.P S u) (E.P S w)
      rw [← boundedInd E hS]
      exact boundedPreserves freqMeas (indBB hS) h
    have hc (j : ℕ) : C j (P u) = 0 := by
      have hij : E.P (trialShell a j) (P u) = 0 := DFunLike.congr_fun (hzero j) u
      rw [← DFunLike.congr_fun (D.support j).2 (P u), mul_apply_eq_comp, hij, map_zero]
    rw [hT, one_smul]
    refine ⟨hu.choose, ?_⟩
    change E.operator ⟨P u,hu.choose⟩ + ∑' j, C j (P u) = P w
    simp only [hu.choose_spec, hc, tsum_zero, add_zero]
  have h := stone_group_intertwines (movingOrderedFreeGroup_stone E)
    (movingOrderedFreeGroup_stone T) P 1 hGraph t v
  simp only [one_mul] at h
  change P (E.bounded (wave t) v) = T.bounded (wave t) (P v) at h
  change T.bounded (wave t) (P v) = E.bounded (wave t) (P v)
  rw [← h]
  simp only [P, ← boundedInd E hS, boundedMul E (waveBB t) (indBB hS),
    boundedMul E (indBB hS) (waveBB t), mul_comm (wave t) (ind S)]

theorem orderedTrial_wait_of_operator {T : Spectrum x.H}
    (hT : x.D.energy.operator = T.operator) (t : ℝ) (v : x.H.E) :
    x.wait t v = (movingOrderedFreeGroup T).U (-t/c.hbar) v ∧
      (x.wait t).symm v = (movingOrderedFreeGroup T).U (t/c.hbar) v := by
  have hForward (s : ℝ) :
      x.wait s v = (movingOrderedFreeGroup T).U (-s/c.hbar) v := by
    rw [Realized.wait, Dynamics.wait, forwardWave]
    exact wave_eq_of_operator_eq hT _ v
  refine ⟨hForward t, ?_⟩
  rw [actualWait_symm, hForward, neg_neg]

variable {P : WeightedAxes} {m k : ℕ → ℕ}
    (F : FactorFamily (elementaryBoundary c))
    (p : CutPlan F.finalLaws P m) (q : CutPlan F.stopLaws P k)
    (o s : OperatingData completedHilbert)

/-- The final and stopped registrations have a common time generator.
An identification with the ordered trial at the final cut therefore gives
the original forward wait and inverse wait on both cuts. -/
theorem registeredOrderedTrial_wait_pair {T : Spectrum completedHilbert}
    (hT : (finalCut F p o).D.energy.operator = T.operator)
    (t : ℝ) (v : completedHilbert.E) :
    ((finalCut F p o).wait t v = (movingOrderedFreeGroup T).U (-t/c.hbar) v ∧
      ((finalCut F p o).wait t).symm v = (movingOrderedFreeGroup T).U (t/c.hbar) v) ∧
    ((stoppedCut F q s).wait t v = (movingOrderedFreeGroup T).U (-t/c.hbar) v ∧
      ((stoppedCut F q s).wait t).symm v = (movingOrderedFreeGroup T).U (t/c.hbar) v) :=
  ⟨orderedTrial_wait_of_operator hT t v, orderedTrial_wait_of_operator hT t v⟩

/-- Identifying the final time generator transfers the maximal domain
and the exact ordered graph formula to both registered cuts. -/
theorem registeredOrderedTrial_graph_pair {C : ℕ → Op completedHilbert}
    (D : TrialShellBounds (finalCut F p o).F.energy C a ζ)
    (hD : (finalCut F p o).D.energy.operator = D.operator) :
    let E := (finalCut F p o).F.energy
    let X := (finalCut F p o).D.energy.operator
    let Y := (stoppedCut F q s).D.energy.operator
    let g (v w : completedHilbert.E) := ∃ b : completedHilbert.E, Graph E.operator v b ∧ w = b + ∑' j, C j v
    X.domain = E.operator.domain ∧ Y.domain = E.operator.domain ∧
      (∀ v w, Graph X v w ↔ g v w) ∧ (∀ v w, Graph Y v w ↔ g v w) := by
  intro E X Y g
  have hDomain : X.domain = E.operator.domain := by
    change (finalCut F p o).D.energy.operator.domain = _
    rw [hD, ← D.operator_domain]
  have hGraph (v w : completedHilbert.E) : Graph X v w ↔ g v w := by
    change Graph (finalCut F p o).D.energy.operator v w ↔ _
    rw [hD]
    constructor
    · rintro ⟨hv, hw⟩
      exact ⟨E.operator ⟨v,hv⟩, ⟨hv,rfl⟩, hw.symm⟩
    · rintro ⟨b, ⟨hv,hb⟩, rfl⟩
      exact ⟨hv, by rw [← hb]; rfl⟩
  exact ⟨hDomain, hDomain, hGraph, hGraph⟩

/-- The same spectral complement gives exact registered free evolution
at both cut registrations and in both directions. -/
theorem registeredOrderedTrial_offShell_pair {C : ℕ → Op completedHilbert}
    (D : TrialShellBounds (finalCut F p o).F.energy C a ζ)
    (hD : (finalCut F p o).D.energy.operator = D.operator)
    (t : ℝ) (v : completedHilbert.E) :
    let E := (finalCut F p o).F
    let w := E.energy.P ((⋃ j : ℕ, trialShell a j)ᶜ) v
    ((finalCut F p o).wait t w = E.free t w ∧
      ((finalCut F p o).wait t).symm w = E.free (-t) w) ∧
    ((stoppedCut F q s).wait t w = E.free t w ∧
      ((stoppedCut F q s).wait t).symm w = E.free (-t) w) := by
  intro E w
  let T := (finalCut F p o).D.energy
  have hBoth (r : ℝ) :
      (movingOrderedFreeGroup T).U r w = E.free (-r*c.hbar) w :=
    (orderedTrial_offShell_group D hD r v).trans
      (movingOrderedFreeGroup_physical c.quantum E r w)
  have hForward : (movingOrderedFreeGroup T).U (-t/c.hbar) w = E.free t w := by
    rw [hBoth, show -(-t/c.hbar)*c.hbar = t by field_simp [c.quantum.ne']]
  have hReverse : (movingOrderedFreeGroup T).U (t/c.hbar) w = E.free (-t) w := by
    rw [hBoth, show -(t/c.hbar)*c.hbar = -t by field_simp [c.quantum.ne']]
  obtain ⟨⟨hf, hf'⟩, ⟨hs, hs'⟩⟩ :=
    registeredOrderedTrial_wait_pair F p q o s (T := T) rfl t w
  exact ⟨⟨hf.trans hForward, hf'.trans hReverse⟩, ⟨hs.trans hForward, hs'.trans hReverse⟩⟩

end QG.Scalar.Integration
