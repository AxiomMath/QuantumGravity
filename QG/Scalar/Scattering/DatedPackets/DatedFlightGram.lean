import QG.Scalar.Scattering.DatedPackets.DatedFlightPolynomial

/-! Each weight extends separately in the ordered Gram norm, uniformly
over the physical flight time. -/

noncomputable section
open Finset

namespace QG.Scalar.Scattering
open ScalarModel Boson

variable {H : Hilbert} {n : ℕ}

private theorem datedFlightWeight_bound (S : Sectors H) (T : Op H) (N : ℕ)
    (u r : Fin n → ℝ → (Fin n → Amp) → H.E)
    (hu : ∀ i, OrderedBound {i} (u i)) (hr : ∀ i, OrderedBound {i} (r i))
    (A : Finset (Fin n)) (k : ℕ) :
    OrderedBound A (fun t g => datedFlightWeight S T N (fun i => u i t g)
      (fun i => r i t g) A k) := by
  induction A using Finset.strongInductionOn generalizing k with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      simp_rw [datedFlightWeight_empty]
      exact OrderedBound.empty _
    let d (U : Finset (Fin n)) (t : ℝ) (g : Fin n → Amp) :=
      if k = 0 then 0 else datedFlightWeight S T N (fun i => u i t g) (fun i => r i t g) U (k-1)
    have hd (U : Finset (Fin n)) (hU : U ⊂ A) : OrderedBound U (d U) := by
      by_cases hk : k = 0
      · exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp [d, hk]⟩
      · simpa only [d, ite_eq_right hk] using ih U hU (k-1)
    simp_rw [datedFlightWeight_step S T N _ _ hA, datedFlightStep]
    apply OrderedBound.map _ (orderedRecover S N)
    apply OrderedBound.sum A
    intro i hi
    have hiCut : ({i} : Finset (Fin n)) ∪ A.erase i = A := by
      rw [singleton_union, insert_erase hi]
    have hiDis : Disjoint ({i} : Finset (Fin n)) (A.erase i) :=
      disjoint_singleton_left.mpr (notMem_erase i A)
    have hSingle := (hu i).tensor (ih _ (erase_ssubset hi) k) hiDis
    have hCross := ((hr i).tensor (hd _ (erase_ssubset hi)) hiDis).map
      (Complex.I • orderedCrossing S T N)
    rw [hiCut] at hSingle hCross
    apply (hSingle.add hCross).add
    apply OrderedBound.sum (A.filter (· < i))
    intro j hj
    obtain ⟨hjA,hji⟩ := mem_filter.mp hj
    have hjRest := mem_erase.mpr ⟨ne_of_lt hji,hjA⟩
    have hCut : ({j} : Finset (Fin n)) ∪ {i} ∪ (A.erase i).erase j = A := by
      rw [union_comm ({j} : Finset (Fin n)) {i}, union_assoc, singleton_union j, insert_erase hjRest,
        hiCut]
    have hDis : Disjoint (({j} : Finset (Fin n)) ∪ {i}) ((A.erase i).erase j) :=
      disjoint_union_left.mpr ⟨disjoint_singleton_left.mpr (notMem_erase j _),
        disjoint_singleton_left.mpr fun h => notMem_erase i A (mem_of_mem_erase h)⟩
    have hPair := ((hr j).tensor (hr i)
      (disjoint_singleton.mpr (ne_of_lt hji))).map (-(orderedOpening S T).adjoint)
    have hp := hPair.tensor (hd _ ((erase_ssubset hjRest).trans (erase_ssubset hi))) hDis
    rw [hCut] at hp
    exact hp

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x}

/-- Every degree has its own operator bound before symmetrization. -/
theorem datedFlightProduct_bound (z : Residues p f w) (S : Sectors x.H) (T : Op x.H)
    (hF : x.F = S.fock c.hbar) (j : Fin n → MarkKind) (k : ℕ) :
    OrderedBound univ (fun t g => datedFlightProduct z S T j t g k) := by
  let q (i : Fin n) (t : ℝ) (g : Fin n → Amp) := freeFlight t (z.undo (j i) (g i))
  have h := datedFlightWeight_bound S T (2*n+6)
    (fun i t g => p.single (q i t g)) (fun i t g => markComplex (j i) (orderedShift S) (q i t g))
    (fun i => (orderedIncident_bound z S hF j i).1)
    (fun i => (orderedIncident_bound z S hF j i).2) univ k
  exact h.map ((Real.sqrt (n.factorial : ℝ))⁻¹ • ContinuousLinearMap.id ℂ x.H.E)

end QG.Scalar.Scattering
