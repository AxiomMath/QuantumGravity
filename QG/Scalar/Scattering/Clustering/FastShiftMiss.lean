import QG.Scalar.Scattering.Clustering.FastShiftPair
import QG.Scalar.Scattering.Clustering.FastShiftCount
import QG.Scalar.Scattering.Collision.Occupation.PairEnergyPairing

/-! The gated lowering action vanishes on hard tensor triples. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition

open private total_energy_nonneg from QG.Scalar.Scattering.Collision.Occupation.PairEnergyPairing

/-- The adjoint of the gated raising action annihilates an exact-count triple
whose tensor radii all exceed the maximal emitted radius at its energy cap. -/
theorem fastShift_adjoint_miss {c : Constants} {x : Realized c} (p : Packets x)
    {B : ℝ} (hB : 0 < B) (hb : B ≤ c.mass / 2) {D r : ℝ} (hD : 0 < D)
    (hr : D * (D / c.mass) ^ 4 < r) {V : x.H.E}
    (hV : x.F.number.P {3} V = V) (he : boundedEnergy x D V)
    (hv : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 V k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖) :
    (hardShiftGatedRaising hB hb).adjoint V = 0 := by
  let R := hardShiftGatedRaising (x := x) hB hb
  let P := x.F.number.P {(2 : ℝ)}
  let Q := x.F.number.P {(3 : ℝ)}
  have hQV : Q V = V := hV
  have hQAdj : Q.adjoint = Q := x.F.number.symm {(3 : ℝ)} (measurableSet_singleton _)
  have hRP : R * P = Q * R := fastShift_raise_count (x := x) hB hb 2
  have hVZero (n : ℕ) (hn : n ≠ 3) : x.F.wave n V =ᵐ[volume] 0 := by
    have hCast : (n : ℝ) ≠ 3 := by exact_mod_cast hn
    change ∀ᵐ k ∂volume, x.F.wave n V k = (0 : Spins n → ℂ)
    simpa only [hV, Set.mem_singleton_iff, ite_eq_right hCast] using
      x.F.count {(3 : ℝ)} (measurableSet_singleton _) n V
  apply ext_inner_right ℂ
  intro w
  change ⟪R.adjoint V, w⟫_ℂ = ⟪(0 : x.H.E), w⟫_ℂ
  rw [R.adjoint_inner_left, inner_zero_left]
  have hPCount : finiteCount x 2 (P w) := by
    change (x.F.number.P (Set.Iic (2 : ℝ)) * P) w = P w
    have hSet : Set.Iic (2 : ℝ) ∩ {(2 : ℝ)} = {(2 : ℝ)} :=
      Set.inter_eq_right.mpr (Set.singleton_subset_iff.mpr (Set.mem_Iic.mpr le_rfl))
    dsimp only [P]
    rw [← x.F.number.inter _ _ measurableSet_Iic (measurableSet_singleton _), hSet]
  have hInner : ⟪V, R (P w)⟫_ℂ = 0 := by
    rw [← (x.F.inner V (R (P w))).tsum_eq, tsum_eq_single 3]
    · unfold sectorInner
      rw [← integral_zero (μ := (volume : Measure (Shell 3))) (G := ℂ)]
      apply integral_congr_ae
      filter_upwards [fastShift_pair_soft p hB hb hPCount, (boundedEnergy_iff D V).mp he 3, hv]
        with k hSoft hEnergy hHard
      apply Finset.sum_eq_zero
      intro i _
      by_cases hZero : x.F.wave 3 V k i = 0
      · simp [hZero]
      · have hRaisedZero : x.F.wave 3 (R (P w)) k i = 0 := by
          by_contra hRaised
          obtain ⟨j, _, hSoftRadius⟩ := hSoft i hRaised
          let E := (freeTotal c.hbar k).1
          have hED : E ≤ D := le_of_not_gt fun h => hZero (congrFun (hEnergy h) i)
          have hE : 0 ≤ E := by
            dsimp only [E]
            rw [freeTotal_eq_total]
            exact total_energy_nonneg _
          have hScale : 0 ≤ E / c.mass := div_nonneg hE (planck_pos c).le
          have hPower := pow_le_pow_left₀ hScale (div_le_div_of_nonneg_right hED (planck_pos c).le) 4
          have hCap : E * (E / c.mass) ^ 4 ≤ D * (D / c.mass) ^ 4 :=
            mul_le_mul hED hPower (pow_nonneg hScale _) hD.le
          exact (not_lt_of_ge ((hHard i hZero j).2.trans (hSoftRadius.trans hCap))) hr
        simp [hRaisedZero]
    · intro n hn
      rw [Boson.sectorInner_congr (hVZero n hn) EventuallyEq.rfl]
      simp [sectorInner]
  calc
    ⟪V, R w⟫_ℂ = ⟪Q V, R w⟫_ℂ := by rw [hQV]
    _ = ⟪V, Q (R w)⟫_ℂ := by rw [← Q.adjoint_inner_left, hQAdj]
    _ = ⟪V, R (P w)⟫_ℂ := by
      change ⟪V, (Q * R) w⟫_ℂ = ⟪V, (R * P) w⟫_ℂ
      rw [hRP]
    _ = 0 := hInner

/-- The free energy multiplier preserves the hard tensor support condition. -/
theorem fastShift_hard_free {c : Constants} (x : Realized c) (t : ℝ)
    {r : ℝ} {V : x.H.E} (hv : ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 V k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖) :
    ∀ᵐ k ∂volume, ∀ i, x.F.wave 3 (x.F.free t V) k i ≠ 0 →
      ∀ j, i j ≠ sc ∧ r ≤ ‖c.hbar • k j‖ := by
  filter_upwards [fock_energy_bounded_wave x.F (forwardBB c.hbar t) 3 V, hv] with k hFree hHard
  intro i hOut
  apply hHard i
  intro hZero
  apply hOut
  change x.F.wave 3 (x.F.free t V) k = _ at hFree
  rw [hFree, Pi.smul_apply, hZero, smul_zero]

end QG.Scalar.Scattering
