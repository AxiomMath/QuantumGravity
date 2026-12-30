import QG.Scalar.Scattering.DatedPackets.DatedFlightColumns

/-! The ordered Gram bounds are uniform over operators with opening norm at most one. -/

noncomputable section

open Finset ContinuousLinearMap

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private crossingSplit from QG.Scalar.Scattering.Products.OrderedCrossing

private theorem datedFlightUniform_map {ι E F : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    {A : Finset ι} {d : ℝ → (ι → Amp) → E} (hd : OrderedBound A d)
    (T : ℝ → E →L[ℂ] F) {K : ℝ} (hK : ∀ t, ‖T t‖ ≤ K) :
    OrderedBound A (fun t g => T t (d t g)) := by
  obtain ⟨B, hB, hb⟩ := hd
  refine ⟨K * B, mul_nonneg ((norm_nonneg (T 0)).trans (hK 0)) hB, fun t k g z hg => ?_⟩
  have hSum : (∑ i, z i • T t (d t (g i))) = T t (∑ i, z i • d t (g i)) := by
    rw [map_sum]
    simp only [map_smul]
  rw [hSum]
  calc
    _ ≤ (K * ‖∑ i, z i • d t (g i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) ((T t).le_of_opNorm_le (hK t) _) 2
    _ = K ^ 2 * ‖∑ i, z i • d t (g i)‖ ^ 2 := mul_pow _ _ _
    _ ≤ K ^ 2 * (B ^ 2 * orderedForm (fun i l => ∏ j ∈ A, pairAmp (g i j) (g l j)) z) :=
      mul_le_mul_of_nonneg_left (hb t k g z hg) (sq_nonneg _)
    _ = _ := by rw [mul_pow, mul_assoc]

private theorem datedFlightUniform_crossing {H : Hilbert} (S : Sectors H) (T : Op H)
    (N : ℕ) (hT : ‖orderedOpening S T‖ ≤ 1) :
    ‖orderedCrossing S T N‖ ≤ 2 * ‖crossingSplit S N‖ := by
  let I := ContinuousLinearMap.id ℂ H.E
  let Λ := orderedOpening S T
  let K := crossingSplit S N
  have hI : ‖I‖ ≤ 1 := norm_id_le
  have hΛ : ‖Λ‖ ≤ 1 := hT
  have hΛAdj : ‖Λ.adjoint‖ ≤ 1 := by rwa [adjoint.norm_map]
  have hIK : ‖orderedTensorMap I K‖ ≤ ‖K‖ :=
    (orderedTensorMap_norm_le I K).trans (mul_le_of_le_one_left (norm_nonneg _) hI)
  have hIKAdj : ‖orderedTensorMap I K.adjoint‖ ≤ ‖K‖ := by
    refine (orderedTensorMap_norm_le I K.adjoint).trans ?_
    rw [adjoint.norm_map]
    exact mul_le_of_le_one_left (norm_nonneg _) hI
  have hΛI : ‖orderedTensorMap Λ I‖ ≤ 1 :=
    (orderedTensorMap_norm_le Λ I).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hI).trans hΛ)
  have hΛAdjI : ‖orderedTensorMap Λ.adjoint I‖ ≤ 1 :=
    (orderedTensorMap_norm_le Λ.adjoint I).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hI).trans hΛAdj)
  have hUnassociate : ‖orderedUnassociate ∘L orderedTensorMap Λ I‖ ≤ 1 :=
    (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) orderedUnassociate_norm_le).trans hΛI)
  have hAssociate : ‖orderedAssociate ∘L orderedTensorMap I K‖ ≤ ‖K‖ :=
    (opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) orderedAssociate_norm_le).trans hIK)
  have hOpen :
      ‖orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L orderedTensorMap Λ I‖ ≤ ‖K‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hUnassociate).trans hIKAdj)
  have hContract :
      ‖orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K‖ ≤ ‖K‖ :=
    (opNorm_comp_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hΛAdjI).trans hAssociate)
  change ‖(orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L orderedTensorMap Λ I) -
    (orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K)‖ ≤ 2 * ‖K‖
  refine (norm_sub_le
    (orderedTensorMap I K.adjoint ∘L orderedUnassociate ∘L orderedTensorMap Λ I)
    (orderedTensorMap Λ.adjoint I ∘L orderedAssociate ∘L orderedTensorMap I K)).trans ?_
  exact (add_le_add hOpen hContract).trans_eq (two_mul _).symm

private theorem datedFlightUniform_weight {H : Hilbert} {n : ℕ} (S : Sectors H)
    (T : ℝ → Op H) (hT : ∀ t, ‖orderedOpening S (T t)‖ ≤ 1) (N : ℕ)
    (u r : Fin n → ℝ → (Fin n → Amp) → H.E)
    (hu : ∀ i, OrderedBound {i} (u i)) (hr : ∀ i, OrderedBound {i} (r i))
    (A : Finset (Fin n)) (k : ℕ) :
    OrderedBound A (fun t g =>
      datedFlightWeight S (T t) N (fun i => u i t g) (fun i => r i t g) A k) := by
  have hCross (t : ℝ) : ‖Complex.I • orderedCrossing S (T t) N‖ ≤ 2 * ‖crossingSplit S N‖ := by
    apply opNorm_le_bound _ (by positivity)
    intro v
    change ‖Complex.I • orderedCrossing S (T t) N v‖ ≤ _
    rw [norm_smul, Complex.norm_I, one_mul]
    exact (orderedCrossing S (T t) N).le_of_opNorm_le
      (datedFlightUniform_crossing S (T t) N (hT t)) v
  have hOpening (t : ℝ) : ‖-(orderedOpening S (T t)).adjoint‖ ≤ 1 := by
    rw [norm_neg, adjoint.norm_map]
    exact hT t
  induction A using Finset.strongInductionOn generalizing k with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      simp_rw [datedFlightWeight_empty]
      exact OrderedBound.empty _
    let d (U : Finset (Fin n)) (t : ℝ) (g : Fin n → Amp) :=
      if k = 0 then 0 else datedFlightWeight S (T t) N (fun i => u i t g) (fun i => r i t g) U (k-1)
    have hd (U : Finset (Fin n)) (hU : U ⊂ A) : OrderedBound U (d U) := by
      by_cases hk : k = 0
      · exact ⟨0, le_rfl, fun _ _ _ _ _ => by simp [d, hk]⟩
      · simpa only [d, ite_eq_right hk] using ih U hU (k-1)
    simp_rw [datedFlightWeight_step S _ N _ _ hA, datedFlightStep]
    apply OrderedBound.map _ (orderedRecover S N)
    apply OrderedBound.sum A
    intro i hi
    have hiCut : ({i} : Finset (Fin n)) ∪ A.erase i = A := by
      rw [singleton_union, insert_erase hi]
    have hiDis : Disjoint ({i} : Finset (Fin n)) (A.erase i) :=
      disjoint_singleton_left.mpr (notMem_erase i A)
    have hSingle := (hu i).tensor (ih _ (erase_ssubset hi) k) hiDis
    have hCrossed := datedFlightUniform_map ((hr i).tensor (hd _ (erase_ssubset hi)) hiDis)
      (fun t => Complex.I • orderedCrossing S (T t) N) hCross
    rw [hiCut] at hSingle hCrossed
    apply (hSingle.add hCrossed).add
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
    have hPair := datedFlightUniform_map ((hr j).tensor (hr i)
      (disjoint_singleton.mpr (ne_of_lt hji))) (fun t => -(orderedOpening S (T t)).adjoint) hOpening
    have hp := hPair.tensor (hd _ ((erase_ssubset hjRest).trans (erase_ssubset hi))) hDis
    rw [hCut] at hp
    exact hp

private theorem datedFlightUniform_reindex {ι E : Type}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {A : Finset ι} {u : ℝ → (ι → Amp) → E} (h : OrderedBound A u) (r : ℝ → ℝ) :
    OrderedBound A (fun t => u (r t)) := by
  obtain ⟨C, hC, hU⟩ := h
  exact ⟨C, hC, fun t => hU (r t)⟩

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {n : ℕ}

private theorem datedFlightUniform_product (z : Residues p f w) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : Fin n → MarkKind) (k : ℕ)
    (T : ℝ → Op x.H) (hT : ∀ t, ‖orderedOpening S (T t)‖ ≤ 1) (r : ℝ → ℝ) :
    OrderedBound univ (fun t g => datedFlightProduct z S (T t) j (r t) g k) := by
  let q (i : Fin n) (t : ℝ) (g : Fin n → Amp) := freeFlight (r t) (z.undo (j i) (g i))
  have h := datedFlightUniform_weight S T hT (2*n+6)
    (fun i t g => p.single (q i t g)) (fun i t g => markComplex (j i) (orderedShift S) (q i t g))
    (fun i => datedFlightUniform_reindex (orderedIncident_bound z S hF j i).1 r)
    (fun i => datedFlightUniform_reindex (orderedIncident_bound z S hF j i).2 r) univ k
  exact h.map ((Real.sqrt (n.factorial : ℝ))⁻¹ • ContinuousLinearMap.id ℂ x.H.E)

/-- Every extension of the fixed-degree physical coefficient admits the same
Cartesian norm bound for all times and all openings of norm at most one. -/
theorem datedFlight_uniform (z : Residues p f w) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (j : Fin n → MarkKind) (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ (T : Op x.H), ‖orderedOpening S T‖ ≤ 1 →
      ∀ (D : DatedFlightColumns z S T j) t u, Ordered (cartesian c u) →
        ‖D.C k t u‖ ≤ B * normSector (cartesian c u) := by
  by_contra hNot
  push Not at hNot
  have hBad (m : ℕ) :
      ∃ (T : Op x.H), ‖orderedOpening S T‖ ≤ 1 ∧
        ∃ (D : DatedFlightColumns z S T j) (t : ℝ) (u : Sector n), Ordered (cartesian c u) ∧
          (m : ℝ) * normSector (cartesian c u) < ‖D.C k t u‖ :=
    hNot m (Nat.cast_nonneg m)
  choose T hT D t u hu hLarge using hBad
  obtain ⟨B, hB, hGram⟩ := datedFlightUniform_product z S hF j k
    (fun s => T ⌊s⌋₊) (fun s => hT ⌊s⌋₊) (fun s => t ⌊s⌋₊)
  obtain ⟨m, hm⟩ := exists_nat_gt B
  have hGramAt := hGram (m : ℝ)
  simp only [Nat.floor_natCast] at hGramAt
  obtain ⟨C, hC, hb⟩ := orderedExtension c
    (fun g => datedFlightProduct z S (T m) j (t m) g k) hB hGramAt
  have hSame : (D m).C k (t m) (u m) = C (u m) := by
    apply sub_eq_zero.mp
    refine datedFlight_vanish (fun v => (D m).C k (t m) v - C v)
      (B := (D m).price k + B) ?_ ?_ ?_ (hu m)
    · intro v hv
      rw [add_mul]
      exact (norm_sub_le _ _).trans (add_le_add ((D m).bound k (t m) v hv) (hb v hv).1)
    · intro v d hv hd a
      rw [(D m).linear k (t m) v d hv hd a, (hb v hv).2 d hd a, smul_sub]
      abel
    · intro g hg
      rw [(D m).product k (t m) g hg, hC g hg, sub_self]
  have hUpper : ‖(D m).C k (t m) (u m)‖ ≤ (m : ℝ) * normSector (cartesian c (u m)) := by
    rw [hSame]
    exact ((hb (u m) (hu m)).1).trans
      (mul_le_mul_of_nonneg_right hm.le (Real.sqrt_nonneg _))
  exact (not_lt_of_ge hUpper) (hLarge m)

end QG.Scalar.Scattering
