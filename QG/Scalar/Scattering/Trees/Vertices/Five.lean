import QG.Scalar.Scattering.SoftLimits.Packets.LocalHard
import QG.Scalar.Scattering.Trees.Vertices.Shape
import QG.Scalar.Scattering.SoftLimits.Packets.Singleton

/-! The actual three-graviton recoil point and smooth packet hypotheses. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem fiveCoefficient_pos (c : Constants) (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    0 < fiveCoefficient c d η := by
  have hv := vertex_pos c
  have ha : 0 < 1 - η := sub_pos.mpr hη.2
  have hb : 0 < 1 - (1 - η) := by simpa using hη.1
  unfold fiveCoefficient
  positivity

theorem fiveShape_conserves (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∑ i, fiveShape d η i = 0 := by
  rw [← fiveShape_signed, Fintype.sum_sum_type]
  simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, Finset.sum_neg_distrib]
  change total (fiveIn d η) + -total (fiveOut d η) = 0
  rw [fiveIn_total d η hd, fiveOut_total d η hd hη, add_neg_cancel]

theorem fiveShape_internal (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1)
    (B : Finset (PairIndex 2 3)) (hB : B ∈ internal (PairIndex 2 3)) :
    squareMass (fiveShape d η) B ≠ 0 := by
  have hp (C : Finset (PairIndex 2 3)) (hC : C.card = 2) :
      squareMass (fiveShape d η) C ≠ 0 := by
    obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.mp hC
    exact fiveShape_pairs d η hd hη i j hij
  by_cases hc : B.card = 2
  · exact hp B hc
  have hcard : Fintype.card (PairIndex 2 3) = 5 := by simp [PairIndex]
  have hcomp : Bᶜ.card = 2 := by
    have h := (Finset.mem_filter.mp hB).2
    rw [Finset.card_compl]
    omega
  have hsum : ∑ i ∈ Bᶜ, fiveShape d η i = -∑ i ∈ B, fiveShape d η i := by
    apply eq_neg_of_add_eq_zero_left
    rw [Finset.sum_compl_add_sum, fiveShape_conserves d η hd hη]
  simpa [squareMass, hsum, minkowski] using hp _ hcomp

theorem five_hard (d η : ℝ) (hd : 0 < d) (hη : η ∈ Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Hard (Metric.closedBall (fiveIn d η) δ) (Metric.closedBall (fiveOut d η) δ) := by
  apply hard_near _ _ (fiveIn_shell d η hd) (fiveOut_shell d η hd hη)
  rw [fiveShape_signed]
  exact fiveShape_internal d η hd hη

theorem aroundFive_packets (c : Constants) {d η δ : ℝ} {u : Sector 2} {v : Sector 3}
    (h : aroundFive d η δ u v)
    (hUV : Hard (Metric.closedBall (fiveIn d η) δ) (Metric.closedBall (fiveOut d η) δ)) :
    SmoothPackets c {u} (Metric.closedBall (fiveIn d η) δ) ∧
      SmoothPackets c {v} (Metric.closedBall (fiveOut d η) δ) ∧ ScalarPair u ∧ TensorTriple v := by
  obtain ⟨hU, hV, b, hb, hp, hq, _⟩ := hUV
  obtain ⟨hu, hv, hcu, hcv, A, B, hA, hB, _⟩ := h
  refine ⟨smooth_singleton c hU (fun p h i => norm_pos_iff.mp (hb.trans_le ((hp p h).1 i)))
    hu hcu, smooth_singleton c hV (fun q h i => norm_pos_iff.mp (hb.trans_le ((hq q h).1 i)))
    hv hcv, ?_, ?_⟩
  · intro k i hi
    rw [hA, ite_eq_right hi]
  · rintro k j ⟨a, ha⟩
    rw [hB, Finset.prod_eq_zero (Finset.mem_univ a) _, mul_zero]
    simp [ha, sc, basisMode, scalarMode, traceWith]

end QG.Scalar.Scattering
