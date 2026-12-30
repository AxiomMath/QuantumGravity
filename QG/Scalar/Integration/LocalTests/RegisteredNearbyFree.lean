import QG.Scalar.Integration.LocalTests.RegisteredNearby
import QG.Scalar.Scattering.Delay.DelaySectorLimit

/-! The full nearby-cluster multiplier vanishes on every free sector
orbit at both time ends. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredNearby

open ScalarModel Recognition Scattering Canonical.RadialDelay
open private positionCoord closeWeight_bounds from QG.Canonical.RadialDelay
open private closeWeight_formula one_sub_prod_le_sum from QG.Scalar.Scattering.Delay.DelayMaskLimit
open private closeMultiplier closeMultiplier_ae from QG.Scalar.Scattering.Delay.RadialDelayMotion

set_option autoImplicit false

private theorem nearbyPairs_nonempty {n : ℕ} {A : Finset (Fin n)} (hA : A.card = 16) :
    (nearbyPairs A).Nonempty := by
  by_contra h
  have hsmall : A.card ≤ 1 := Finset.card_le_one_iff.mpr fun {i j} hi hj => by
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (h ⟨(i, j), by simp [nearbyPairs, hi, hj, hij]⟩).elim
    · exact hij
    · exact (h ⟨(j, i), by simp [nearbyPairs, hj, hi, hij]⟩).elim
  omega

private theorem nearbyCluster_le_closeWeight {n : ℕ} (c : Constants) (g : Bump)
    (D : ℝ) {A : Finset (Fin n)} (hA : A.card = 16) (z : Position n) :
    nearbyCluster c g D A z ≤ closeWeight c g D z := by
  obtain ⟨p, hp⟩ := nearbyPairs_nonempty hA
  have hp' : p ∈ delayClosePairs n := (Finset.mem_filter.mp hp).1
  have hc : nearbyCluster c g D A z ≤ delayPairWeight c g D p z := by
    unfold nearbyCluster
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one₀
        (f := fun p => delayPairWeight c g D p z) (Finset.singleton_subset_iff.mpr hp)
        (fun _ _ => (g.bounds _).1) (fun _ _ _ => (g.bounds _).2))
  have hpBound :
      (∏ p ∈ delayClosePairs n, (1 - delayPairWeight c g D p z)) ≤
        1 - delayPairWeight c g D p z := by
    simpa only [Finset.prod_singleton] using
      (Finset.prod_le_prod_of_subset_of_le_one₀
        (f := fun p => 1 - delayPairWeight c g D p z) (Finset.singleton_subset_iff.mpr hp')
        (fun _ _ => sub_nonneg.mpr (g.bounds _).2)
        (fun _ _ _ => sub_le_self _ (g.bounds _).1))
  rw [closeWeight_formula]
  linarith only [hc, hpBound]

private theorem nearbyWeight_le_closeWeight {n : ℕ} (c : Constants) (g : Bump)
    (D : ℝ) (S : Finset (Fin n)) (z : Position n) :
    nearbyWeight c g D S z ≤ ((S.powersetCard 16).card : ℝ) * closeWeight c g D z := by
  calc
    _ ≤ ∑ A ∈ S.powersetCard 16, nearbyCluster c g D A z :=
      one_sub_prod_le_sum _ (fun A => nearbyCluster_bounds c g D A z)
    _ ≤ ∑ _A ∈ S.powersetCard 16, closeWeight c g D z :=
      Finset.sum_le_sum fun _ hA =>
        nearbyCluster_le_closeWeight c g D (Finset.mem_powersetCard.mp hA).2 z
    _ = _ := by simp

private theorem nearbyMultiplier_normSq_le {n : ℕ} (c : Constants) (g : Bump)
    (D : ℝ) (S : Finset (Fin n)) (u : Lp ℂ 2 (volume : Measure (Position n))) :
    ‖nearbyMultiplier c g D S u‖ ^ 2 ≤
      ((S.powersetCard 16).card : ℝ) ^ 2 * ∫ z, ‖(closeWeight c g D z : ℂ) * u z‖ ^ 2 := by
  have hNear := (Lp.memLp (nearbyMultiplier c g D S u)).ae_eq (nearbyMultiplier_ae c g D S u)
  have hClose := (Lp.memLp (closeMultiplier c g n D u)).ae_eq (closeMultiplier_ae c g D u)
  have hRep : hNear.toLp _ = nearbyMultiplier c g D S u :=
    Lp.ext (hNear.coeFn_toLp.trans (nearbyMultiplier_ae c g D S u).symm)
  rw [← hRep, ← sqRepEq hNear, sqNorm hNear, ← integral_const_mul]
  apply integral_mono (hNear.integrable_norm_pow (by decide))
    ((hClose.integrable_norm_pow (by decide)).const_mul _)
  intro z
  simp only [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simpa only [mul_pow, mul_assoc] using
    mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (nearbyWeight_bounds c g D S z).1
        (nearbyWeight_le_closeWeight c g D S z) 2) (sq_nonneg ‖u z‖)

/-- Strong decay of the compressed nearby-sector operation on the actual
free orbit. The cocompact filter retains both signed time ends. -/
theorem nearbySector_free {c : Constants} (x : Realized c) (g : Bump) (n : ℕ)
    {D : ℝ} (hD : D ≠ 0) (v : x.H.E) :
    Tendsto (fun t => nearbySector x g n D (x.F.free t v)) (cocompact ℝ) (𝓝 0) := by
  let S : Finset (Fin n) := Finset.univ
  have hTerm (s : Spins n) :
      Tendsto (fun t => (positionCoord x s).adjoint
        (nearbyMultiplier c g D S (positionCoord x s (x.F.free t v)))) (cocompact ℝ) (𝓝 0) := by
    let ψ (t : ℝ) := positionCoord x s (x.F.free t v)
    have hClose := closeWeight_normSq_tendsto_of_pairs c g D
      (ψ := fun t => ⇑(ψ t)) (fun t => Lp.memLp (ψ t))
      (fun p hp => delaySectorPair_free_tendsto x g D hD s p (ne_of_lt hp) v)
    have hUpper := hClose.const_mul (((S.powersetCard 16).card : ℝ) ^ 2)
    rw [mul_zero] at hUpper
    have hSq : Tendsto (fun t => ‖nearbyMultiplier c g D S (ψ t)‖ ^ 2)
        (cocompact ℝ) (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
        (fun _ => sq_nonneg _) (fun t => nearbyMultiplier_normSq_le c g D S (ψ t))
    have hn := hSq.sqrt
    rw [Real.sqrt_zero] at hn
    have hStrong : Tendsto (fun t => nearbyMultiplier c g D S (ψ t)) (cocompact ℝ) (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr
        (hn.congr fun _ => Real.sqrt_sq (norm_nonneg _))
    have hOut := ((positionCoord x s).adjoint.continuous.tendsto 0).comp hStrong
    rw [map_zero] at hOut
    exact hOut.congr fun _ => rfl
  simpa only [nearbySector, sum_apply, ContinuousLinearMap.comp_apply, Finset.sum_const_zero, S] using
    tendsto_finsetSum (Finset.univ : Finset (Spins n)) (fun s _ => hTerm s)

end QG.Scalar.Integration.RegisteredNearby
