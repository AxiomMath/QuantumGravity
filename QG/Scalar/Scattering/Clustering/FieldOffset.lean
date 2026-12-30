import QG.Scalar.Scattering.PhaseSpace.PairSpectralMeasure

/-! Lifting a full-measure first-offset condition along a spare Cartesian leg. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

/-- Translating a spare leg varies the first offset while preserving the
pair total and the second offset. -/
theorem fieldOffset_ae {n : ℕ} (i j : Fin n) (B C : Finset (Fin n))
    (hi : i ∈ B) (hj : j ∈ C) (hBC : Disjoint B C) (hB : 2 ≤ B.card)
    (G : Set (Four × Space3 × Space3)) (hm : MeasurableSet G)
    (hG : ∀ P ∈ futureCone, ∀ b : Space3, ∀ᵐ a : Space3 ∂volume, (P,a,b) ∈ G) :
    ∀ᵐ q : Shell n ∂volume, let P := total ![q i,q j]
      P ∈ futureCone → (P, ∑ k ∈ B.erase i, q k, ∑ k ∈ C.erase j, q k) ∈ G := by
  have hErase : 0 < (B.erase i).card := by
    rw [Finset.card_erase_of_mem hi]
    omega
  obtain ⟨u, hu⟩ := Finset.card_pos.mp hErase
  have huB : u ∈ B := Finset.mem_of_mem_erase hu
  have huC : u ∉ C := fun h => Finset.disjoint_left.mp hBC huB h
  have hiu : i ≠ u := (Finset.ne_of_mem_erase hu).symm
  have hju : j ≠ u := fun h => huC (h ▸ hj)
  let P (q : Shell n) := total ![q i,q j]
  let a (q : Shell n) := ∑ k ∈ B.erase i, q k
  let b (q : Shell n) := ∑ k ∈ C.erase j, q k
  have hp : Measurable P := by
    unfold P total
    refine Finset.measurable_sum _ fun k _ => ?_
    fin_cases k
    · change Measurable (fun q : Shell n => nullVec (q i))
      unfold nullVec
      fun_prop
    · change Measurable (fun q : Shell n => nullVec (q j))
      unfold nullVec
      fun_prop
  have ham : Measurable a := Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  have hbm : Measurable b := Finset.measurable_sum _ fun k _ => measurable_pi_apply k
  have hM : MeasurableSet {z : Shell n × Space3 | P z.1 ∈ futureCone →
      (P z.1, a z.1 + z.2, b z.1) ∈ G} := by
    simp only [imp_iff_not_or]
    exact ((hp.comp measurable_fst) isOpen_futureCone.measurableSet).compl.union
      (hm.preimage ((hp.comp measurable_fst).prodMk
        (((ham.comp measurable_fst).add measurable_snd).prodMk (hbm.comp measurable_fst))))
  have hsections : ∀ᵐ q : Shell n ∂volume, ∀ᵐ r : Space3 ∂volume,
      P q ∈ futureCone → (P q, a q + r, b q) ∈ G := by
    refine Eventually.of_forall fun q => ?_
    by_cases hP : P q ∈ futureCone
    · exact ((measurePreserving_add_left volume (a q)).quasiMeasurePreserving.ae (hG (P q) hP (b q))).mono
        fun _ hr _ => hr
    · exact Eventually.of_forall fun _ hp' => (hP hp').elim
  have hswap : ∀ᵐ r : Space3 ∂volume, ∀ᵐ q : Shell n ∂volume,
      P q ∈ futureCone → (P q, a q + r, b q) ∈ G := (Measure.ae_ae_comm hM).mp hsections
  obtain ⟨r, hr⟩ := hswap.exists
  let δ : Shell n := Pi.single u (-r)
  have hPt (q : Shell n) : P (q + δ) = P q := by
    simp only [P, δ, Pi.add_apply, Pi.single_eq_of_ne hiu, Pi.single_eq_of_ne hju, add_zero]
  have hAt (q : Shell n) : a (q + δ) + r = a q := by
    have hδ : (∑ k ∈ B.erase i, δ k) = -r := by
      classical
      rw [Finset.sum_eq_single u]
      · simp only [δ, Pi.single_eq_same]
      · intro k _ hku
        simp only [δ, Pi.single_eq_of_ne hku]
      · exact fun h => (h hu).elim
    simp only [a, Pi.add_apply, Finset.sum_add_distrib, hδ, add_assoc, neg_add_cancel, add_zero]
  have hBt (q : Shell n) : b (q + δ) = b q := by
    apply Finset.sum_congr rfl
    intro k hk
    have hku : k ≠ u := fun h => huC (h ▸ Finset.mem_of_mem_erase hk)
    simp only [δ, Pi.add_apply, Pi.single_eq_of_ne hku, add_zero]
  filter_upwards [(measurePreserving_add_right volume δ).quasiMeasurePreserving.ae hr] with q hq
  change P q ∈ futureCone → (P q,a q,b q) ∈ G
  change P (q + δ) ∈ futureCone → (P (q + δ),a (q + δ) + r,b (q + δ)) ∈ G at hq
  rwa [hPt q, hAt q, hBt q] at hq

end QG.Scalar.Scattering
