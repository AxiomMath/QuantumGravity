import QG.Scalar.Scattering.PhaseSpace.Kinematics

noncomputable section
open Filter
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel

/-- Reversing a conserving pair negates its signed momenta and preserves
the squared mass of each corresponding internal block. -/
theorem hard_swap {r s : ℕ} {P : Set (Shell r)} {Q : Set (Shell s)}
    (h : Hard P Q) : Hard Q P := by
  obtain ⟨hP, hQ, δ, hδ, hp, hq, hblocks⟩ := h
  refine ⟨hQ, hP, δ, hδ, hq, hp, ?_⟩
  intro q hq' p hp' hcons B hB
  let e := Equiv.sumComm (Fin s) (Fin r)
  have hsign (i : PairIndex s r) : signedLegs p q (e i) = -signedLegs q p i := by
    cases i <;> simp [e, signedLegs]
  have hcons' : (∑ i, signedLegs p q i) = 0 := by
    rw [← Equiv.sum_comp e (signedLegs p q)]
    simp only [hsign, Finset.sum_neg_distrib, hcons, neg_zero]
  have hB' : B.map e.toEmbedding ∈ internal (PairIndex r s) := by
    simpa only [internal, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
      true_and, Finset.card_map, ← Fintype.card_congr e] using hB
  have hmass : squareMass (signedLegs p q) (B.map e.toEmbedding) =
      squareMass (signedLegs q p) B := by
    simp only [squareMass, Finset.sum_map, Equiv.toEmbedding_apply, hsign, Finset.sum_neg_distrib]
    simp [minkowski]
  rw [← hmass]
  exact hblocks p hp' q hq' hcons' _ hB'

/-- Nonzero external legs, positive shell masses and nonzero internal
virtualities persist with a common positive margin on small closed balls. -/
theorem hard_near {r s : ℕ} (p : Shell r) (q : Shell s)
    (hp : massShell p) (hq : massShell q)
    (hi : ∀ B ∈ internal (PairIndex r s), squareMass (signedLegs p q) B ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), Hard (Metric.closedBall p δ) (Metric.closedBall q δ) := by
  let center : ℝ × (Shell r × Shell s) := (0, p, q)
  have hnear (f : Shell r × Shell s → ℝ) (hc : Continuous f) (hf : 0 < f (p, q)) :
      ∀ᶠ z in 𝓝 center, z.1 < f z.2 :=
    continuous_fst.continuousAt.eventually_lt (hc.comp continuous_snd).continuousAt hf
  have hlegsP : ∀ᶠ z in 𝓝 center, ∀ i : Fin r, z.1 < ‖z.2.1 i‖ := by
    refine eventually_all.mpr fun i => hnear (fun u => ‖u.1 i‖) ?_ (norm_pos_iff.mpr (hp.1 i))
    fun_prop
  have hlegsQ : ∀ᶠ z in 𝓝 center, ∀ i : Fin s, z.1 < ‖z.2.2 i‖ := by
    refine eventually_all.mpr fun i => hnear (fun u => ‖u.2 i‖) ?_ (norm_pos_iff.mpr (hq.1 i))
    fun_prop
  have hmass (n : ℕ) : Continuous (fun u : Shell n => invariantMass (total u)) := by
    unfold invariantMass minkowski total nullVec
    fun_prop
  have hmassP : ∀ᶠ z in 𝓝 center, z.1 < invariantMass (total z.2.1) :=
    hnear (fun u => invariantMass (total u.1)) ((hmass r).comp continuous_fst) hp.2
  have hmassQ : ∀ᶠ z in 𝓝 center, z.1 < invariantMass (total z.2.2) :=
    hnear (fun u => invariantMass (total u.2)) ((hmass s).comp continuous_snd) hq.2
  have hleg (i : PairIndex r s) : Continuous (fun u : Shell r × Shell s => signedLegs u.1 u.2 i) := by
    cases i <;> simp only [signedLegs, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, nullVec] <;>
      fun_prop
  have hvirtualities : ∀ᶠ z in 𝓝 center, ∀ B ∈ internal (PairIndex r s),
      z.1 < |squareMass (signedLegs z.2.1 z.2.2) B| :=
    (internal (PairIndex r s)).eventually_all.mpr fun B hB => by
      refine hnear (fun u => |squareMass (signedLegs u.1 u.2) B|) ?_ (abs_pos.mpr (hi B hB))
      have hsum : Continuous (fun u : Shell r × Shell s => ∑ i ∈ B, signedLegs u.1 u.2 i) :=
        continuous_finsetSum _ (fun i _ => hleg i)
      unfold squareMass minkowski
      fun_prop
  have hall := hlegsP.and (hmassP.and (hlegsQ.and (hmassQ.and hvirtualities)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hall
  filter_upwards [Ioo_mem_nhdsGT hε] with δ hδ
  have hdist (p' : Shell r) (hp' : p' ∈ Metric.closedBall p δ)
      (q' : Shell s) (hq' : q' ∈ Metric.closedBall q δ) :
      dist ((ε / 2 : ℝ), p', q') center < ε := by
    change dist ((ε / 2 : ℝ), p', q') ((0 : ℝ), p, q) < ε
    rw [Prod.dist_eq, Prod.dist_eq, max_lt_iff, max_lt_iff]
    refine ⟨?_, (Metric.mem_closedBall.mp hp').trans_lt hδ.2,
      (Metric.mem_closedBall.mp hq').trans_lt hδ.2⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
    linarith
  have hδ₀ : 0 ≤ δ := hδ.1.le
  refine ⟨isCompact_closedBall _ _, isCompact_closedBall _ _, ε / 2, by positivity, ?_, ?_, ?_⟩
  · intro p' hp'
    obtain ⟨hlegs, hmass', _, _, _⟩ := hball (hdist p' hp' q (Metric.mem_closedBall_self hδ₀))
    exact ⟨fun i => (hlegs i).le, hmass'.le⟩
  · intro q' hq'
    obtain ⟨_, _, hlegs, hmass', _⟩ := hball (hdist p (Metric.mem_closedBall_self hδ₀) q' hq')
    exact ⟨fun i => (hlegs i).le, hmass'.le⟩
  · intro p' hp' q' hq' _ B hB
    exact ((hball (hdist p' hp' q' hq')).2.2.2.2 B hB).le

end QG.Scalar.Scattering
