import QG.Scalar.Scattering.Collision.Generators.CoreDense
import QG.Scalar.Scattering.Products.FieldApproximation
import QG.Scalar.Scattering.Clustering.FieldSplitCharge
import QG.Scalar.Scattering.Gram
import QG.Scalar.Scattering.Products.PoleSingleTest

/-! The spatial free phase of a single group is a split-output approximation
above the vacuum and one-particle occupations. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Recognition
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense
open private fock_charge_bounded_wave from QG.Scalar.Scattering.Products.PoleSingleTest

private def oneGroup (n : ℕ) : SignedPhasePartition n :=
  {(Finset.univ, false)}

private theorem oneGroup_split {n : ℕ} (hn : 2 ≤ n) : IsSplitPartition (oneGroup n) := by
  classical
  unfold oneGroup
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro a ha
    have ha' := Finset.mem_singleton.mp ha
    subst a
    apply Finset.card_pos.mp
    simpa only [Finset.card_univ, Fintype.card_fin] using (show 0 < n by omega)
  · intro i
    refine ⟨(Finset.univ, false), ⟨Finset.mem_singleton_self _, Finset.mem_univ _⟩, ?_⟩
    exact fun a ha => Finset.mem_singleton.mp ha.1
  · exact (Finset.card_le_card (Finset.filter_subset _ _)).trans (Finset.card_singleton _).le
  · exact ⟨(Finset.univ, false), Finset.mem_singleton_self _, by
      simpa only [Finset.card_univ, Fintype.card_fin] using hn⟩

private theorem oneGroup_phase (c : Constants) {n : ℕ} (t : ℝ) (k : Shell n) :
    signedPhaseFactor c (oneGroup n) t k = forward c.hbar t ‖(freeTotal c.hbar k).2‖ := by
  simp only [signedPhaseFactor, signedPhaseEnergy, oneGroup, Finset.sum_singleton, Bool.false_eq_true,
    ite_false, one_mul, Boson.freeTotal_space, forwardWave, wave, cis, neg_div]

private theorem oneGroup_symbol_borel (c : Constants) (t : ℝ) :
    IsBoundedBorel (fun P : Four => forward c.hbar t ‖P.2‖) :=
  Boson.bb_comp (g := fun P : Four => ‖P.2‖) (forwardBB c.hbar t) measurable_snd.norm

/-- On finite occupations above one, the spatial phase uses one positive group
containing all legs. The inverse free phase therefore yields a split output. -/
theorem field_one_group_finite {c : Constants} (x : Realized c) {N : ℕ} {v : x.H.E}
    (h₀ : x.F.wave 0 v =ᵐ[volume] 0) (h₁ : x.F.wave 1 v =ᵐ[volume] 0)
    (hv : finiteCount x N v) :
    SplitOutput x (fun t => x.F.free (-t)
      (x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) v)) := by
  classical
  let A (t : ℝ) (P : Four) := forward c.hbar t ‖P.2‖
  have hA (t : ℝ) : IsBoundedBorel (A t) := oneGroup_symbol_borel c t
  have hcharge (n : ℕ) (t : ℝ) :
      ∀ᵐ k ∂volume, x.F.wave n (x.F.charge.bounded (A t) v) k =
        A t (freeTotal c.hbar k) • x.F.wave n v k :=
    fock_charge_bounded_wave x.F (hA t) v n
  have hzero (n : ℕ) (t : ℝ) (h : x.F.wave n v =ᵐ[volume] 0) :
      x.F.wave n (x.F.charge.bounded (A t) v) =ᵐ[volume] 0 := by
    filter_upwards [hcharge n t, h] with k hK hk
    rw [hK, show x.F.wave n v k = 0 from hk, smul_zero]
    rfl
  apply splitOutput_of_signed x (fun t => x.F.charge.bounded (A t) v) N
  · intro n hn t
    exact hzero n t ((finiteCount_iff N v).mp hv n hn)
  · intro n
    by_cases hn : 2 ≤ n
    · let f (p : SignedPhasePartition n) : Sector n :=
        if p = oneGroup n then x.F.wave n v else 0
      refine ⟨f, ⟨?_, ?_⟩, ?_⟩
      · intro p i
        by_cases hp : p = oneGroup n
        · simpa [f, hp] using (x.F.valid n v).1 i
        · simp [f, hp]
      · intro p hp
        have hne : p ≠ oneGroup n := fun h => hp (h ▸ oneGroup_split hn)
        simp [f, hne]
      · intro t
        filter_upwards [hcharge n t] with k hk
        rw [hk]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, signedPhaseSector, f, ite_apply, Pi.zero_apply,
          mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true, oneGroup_phase, A]
    · have hvlow : x.F.wave n v =ᵐ[volume] 0 := by
        rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
        · exact h₀
        · exact h₁
      refine ⟨0, ⟨fun p i => ?_, fun _ _ => rfl⟩, fun t => ?_⟩
      · simp
      · filter_upwards [hzero n t hvlow] with k hk
        rw [show x.F.wave n (x.F.charge.bounded (A t) v) k = 0 from hk]
        funext i
        simp [signedPhaseSector]

/-- Truncating the occupation number approximates the inverse free family
uniformly in time, because each spectral multiplier is contractive. -/
theorem field_one_group {c : Constants} (x : Realized c) (out : Bool) {v : x.H.E}
    (h₀ : x.F.wave 0 v =ᵐ[volume] 0) (h₁ : x.F.wave 1 v =ᵐ[volume] 0) :
    FieldApproximation x (SplitOutput x) out (fun t => x.F.free (-t)
      (x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖) v)) := by
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_nhds.mp (spectrum_Iic_tendsto x.F.number v) ε hε).exists
  let w := x.F.number.P (Set.Iic (N : ℝ)) v
  have hclose : ‖v - w‖ < ε := by
    rw [norm_sub_rev, ← dist_eq_norm]
    exact hN
  have hcut : finiteCount x N w := by
    unfold finiteCount w
    simpa only [Set.inter_self, mul_apply_eq_comp] using
      (DFunLike.congr_fun (x.F.number.inter (Set.Iic (N : ℝ)) (Set.Iic (N : ℝ))
        measurableSet_Iic measurableSet_Iic) v).symm
  have hlow (n : ℕ) (hn : x.F.wave n v =ᵐ[volume] 0) :
      x.F.wave n w =ᵐ[volume] 0 := by
    filter_upwards [x.F.count (Set.Iic (N : ℝ)) measurableSet_Iic n v, hn] with k hk hz
    rw [hk, show x.F.wave n v k = 0 from hz, ite_self]
    rfl
  refine ⟨_, field_one_group_finite x (hlow 0 h₀) (hlow 1 h₁) hcut,
    Eventually.of_forall fun t => ?_⟩
  let B := x.F.charge.bounded (fun P : Four => forward c.hbar t ‖P.2‖)
  have hB : ‖B‖ ≤ 1 := boundedNorm x.F.charge (oneGroup_symbol_borel c t) zero_le_one
    (fun P => by rw [forwardWave, waveNorm])
  change ‖x.F.free (-t) (B v) - x.F.free (-t) (B w)‖ ≤ ε
  rw [← map_sub, free_norm, ← map_sub]
  exact ((B.le_of_opNorm_le hB (v - w)).trans_eq (one_mul _)).trans hclose.le

end QG.Scalar.Scattering
