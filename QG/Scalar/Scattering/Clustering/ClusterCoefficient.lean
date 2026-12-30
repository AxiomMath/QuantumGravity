import QG.Scalar.Scattering.Clustering.ClusterPowerDenseReduction
import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Finite interpolation of homogeneous collision-defect coefficients. -/

noncomputable section

open Filter
open scoped Classical Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition

open private clusterCoherent_count_scale from QG.Scalar.Scattering.Clustering.ClusterCoherentDense
open private clusterPower_defect_multilinear from QG.Scalar.Scattering.Clustering.ClusterPowerDenseReduction

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

/-- Decay of each fixed total input degree, with its actual output
occupation projected before taking the limit. -/
def ClusterPowerSumDecay (x : Realized c) (S : Sectors x.H) : Prop :=
  ∀ {k : ℕ} (N : ℕ) (f : Fin k → Amp), (∀ i, Amplitude (f i)) →
    ∀ D : ℝ, 0 ≤ D → (∀ i, ∀ p : Space3, D < ‖p‖ → f i p = 0) →
    ∀ y : ℕ → Fin k → Four,
      (∀ i j, i ≠ j →
        Tendsto (fun m => minkowski (y m i - y m j) (y m i - y m j)) atTop atTop) →
      ∀ n : ℕ, Tendsto (fun m => ∑ a ∈ Finset.piAntidiag Finset.univ N,
        x.F.number.P {(n : ℝ)} (clusterDefect x (y m)
          (fun i => orderedCount S (a i) (S.expVec (f i))))) atTop (𝓝 0)

private theorem clusterCoefficient_geometric {L : ℕ} (hL : L ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ L) {a b : ℕ} (ha : a < L) (hb : b < L) :
    (∑ j : Fin L, (ζ ^ (j : ℕ)) ^ b / (ζ ^ (j : ℕ)) ^ a) =
      if b = a then (L : ℂ) else 0 := by
  have hPow (j : ℕ) : (ζ^j)^b / (ζ^j)^a = (ζ^b / ζ^a)^j := by
    rw [div_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm j b, mul_comm j a]
  simp_rw [hPow, Fin.sum_univ_eq_sum_range]
  have hz : ζ ^ a ≠ 0 := pow_ne_zero _ (hζ.ne_zero hL)
  by_cases hba : b = a
  · subst b
    simp [div_self hz]
  · rw [ite_eq_right hba]
    let r := ζ^b / ζ^a
    have hr : r ≠ 1 := fun he => hba (hζ.pow_inj hb ha ((div_eq_one_iff_eq hz).mp he))
    have hCycle : r^L = 1 := by
      dsimp only [r]
      rw [div_pow, ← pow_mul, ← pow_mul, mul_comm b L, mul_comm a L,
        pow_mul, pow_mul, hζ.pow_eq_one, one_pow, one_pow, div_one]
    have he := geom_sum_mul r L
    rw [hCycle, sub_self] at he
    exact (mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hr)

private def clusterCoefficient_monomial {k L : ℕ} (ζ : ℂ)
    (t : Fin k → Fin L) (a : Fin k → ℕ) : ℂ :=
  ∏ i, (ζ ^ (t i : ℕ)) ^ a i

private theorem clusterCoefficient_orthogonality {k L : ℕ} (hL : L ≠ 0) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ L) {a b : Fin k → ℕ} (ha : ∀ i, a i < L) (hb : ∀ i, b i < L) :
    (∑ t : Fin k → Fin L, clusterCoefficient_monomial ζ t b / clusterCoefficient_monomial ζ t a) =
      if b = a then (L : ℂ)^k else 0 := by
  have he : (∑ t : Fin k → Fin L,
      ∏ i, (ζ ^ (t i : ℕ)) ^ b i / (ζ ^ (t i : ℕ)) ^ a i) =
      ∏ i : Fin k, ∑ j : Fin L, (ζ ^ (j : ℕ)) ^ b i / (ζ ^ (j : ℕ)) ^ a i := by
    simpa only [Fintype.piFinset_univ] using Finset.sum_prod_piFinset
      (Finset.univ : Finset (Fin L)) (fun (i : Fin k) j => (ζ ^ (j : ℕ)) ^ b i / (ζ ^ (j : ℕ)) ^ a i)
  simp only [clusterCoefficient_monomial, ← Finset.prod_div_distrib, he]
  simp_rw [clusterCoefficient_geometric hL hζ (ha _) (hb _)]
  by_cases hba : b = a
  · subst b
    simp
  · rw [ite_eq_right hba]
    obtain ⟨j, hj⟩ : ∃ j, b j ≠ a j := by
      by_contra! hall
      exact hba (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)

private theorem clusterCoefficient_extract {E : Type*} [AddCommGroup E] [Module ℂ E]
    {k L : ℕ} (hL : L ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ L)
    {s : Finset (Fin k → ℕ)} {a : Fin k → ℕ} (ha : a ∈ s)
    (hBound : ∀ b ∈ s, ∀ i, b i < L) (v : (Fin k → ℕ) → E) :
    (∑ t : Fin k → Fin L, (clusterCoefficient_monomial ζ t a)⁻¹ •
      (∑ b ∈ s, clusterCoefficient_monomial ζ t b • v b)) = (L : ℂ)^k • v a := by
  calc
    _ = ∑ b ∈ s, (∑ t : Fin k → Fin L,
          clusterCoefficient_monomial ζ t b / clusterCoefficient_monomial ζ t a) • v b := by
      simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun t _ => ?_
      rw [div_eq_mul_inv, mul_comm]
    _ = ∑ b ∈ s, (if b = a then (L : ℂ)^k else 0) • v b := by
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [clusterCoefficient_orthogonality hL hζ (hBound a ha) (hBound b hb)]
    _ = _ := by
      rw [Finset.sum_eq_single_of_mem a ha]
      · rw [ite_eq_left rfl]
      · intro b _ hba
        rw [ite_eq_right hba, zero_smul]

private theorem clusterCoefficient_scale (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) {k N : ℕ} {D : ℝ} (hD : 0 ≤ D)
    {f : Fin k → Amp} (hf : ∀ i, Amplitude (f i))
    (hSupp : ∀ i, ∀ p : Space3, D < ‖p‖ → f i p = 0) (z : Fin k → Four)
    (b : Fin k → ℕ) (hb : ∀ i, b i ≤ N) (t : Fin k → ℂ) :
    clusterDefect x z (fun i => orderedCount S (b i) (S.expVec (t i • f i))) =
      (∏ i, t i ^ b i) • clusterDefect x z (fun i => orderedCount S (b i) (S.expVec (f i))) := by
  obtain ⟨M, hM⟩ := clusterPower_defect_multilinear S hF ho h g hr N hD z
  let u (i : Fin k) : clusterPowerSpan S N D :=
    ⟨orderedCount S (b i) (S.expVec (f i)), Submodule.subset_span ⟨b i, hb i, f i, hf i, hSupp i, rfl⟩⟩
  have hu (i : Fin k) : ((t i ^ b i • u i : clusterPowerSpan S N D) : x.H.E) =
      orderedCount S (b i) (S.expVec (t i • f i)) :=
    (clusterCoherent_count_scale S (t i) (hf i) (b i)).symm
  simpa only [hM, hu, u] using M.map_smul_univ (fun i => t i ^ b i) u

/-- Separate the fixed-degree occupation coefficients by evaluating scaled
amplitudes on a finite grid of complex roots of unity. -/
theorem clusterPowerDecay_of_sum (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (ho : x.o = S.vac) (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (hd : ClusterPowerSumDecay x S) : ClusterPowerDecay x S := by
  intro k a f hf D hD hSupp y hSep n
  let N := ∑ i, a i
  let s := Finset.piAntidiag (Finset.univ : Finset (Fin k)) N
  let L := N+1
  have hL : L ≠ 0 := Nat.succ_ne_zero _
  let ζ := Complex.exp (2 * Real.pi * Complex.I / L)
  have hζ : IsPrimitiveRoot ζ L := Complex.isPrimitiveRoot_exp L hL
  have ha : a ∈ s := by simp [s, N]
  have hBound (b : Fin k → ℕ) (hb : b ∈ s) (i : Fin k) : b i < L := by
    have he : ∑ j, b j = N := (Finset.mem_piAntidiag.mp hb).1
    change b i < N+1
    refine Nat.lt_succ_of_le ?_
    rw [← he]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  let v (m : ℕ) (b : Fin k → ℕ) := x.F.number.P {(n : ℝ)}
    (clusterDefect x (y m) (fun i => orderedCount S (b i) (S.expVec (f i))))
  have hEval (t : Fin k → Fin L) :
      Tendsto (fun m => ∑ b ∈ s, clusterCoefficient_monomial ζ t b • v m b) atTop (𝓝 0) := by
    let q (i : Fin k) : ℂ := ζ ^ (t i : ℕ)
    have ht := hd N (fun i => q i • f i) (fun i => amplitude_smul (q i) (hf i))
      D hD (fun i p hp => by simp [hSupp i p hp]) y hSep n
    apply ht.congr
    intro m
    apply Finset.sum_congr rfl
    intro b hb
    rw [clusterCoefficient_scale S hF ho h g hr hD hf hSupp (y m) b
      (fun i => Nat.le_of_lt_succ (hBound b hb i)) q, map_smul]
    rfl
  have hSum : Tendsto (fun m =>
      ∑ t : Fin k → Fin L, (clusterCoefficient_monomial ζ t a)⁻¹ •
        (∑ b ∈ s, clusterCoefficient_monomial ζ t b • v m b)) atTop (𝓝 0) := by
    have hTerm (t : Fin k → Fin L) : Tendsto (fun m => (clusterCoefficient_monomial ζ t a)⁻¹ •
        (∑ b ∈ s, clusterCoefficient_monomial ζ t b • v m b)) atTop (𝓝 0) := by
      simpa only [smul_zero] using (hEval t).const_smul (clusterCoefficient_monomial ζ t a)⁻¹
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ (fun t _ => hTerm t)
  have hScaled : Tendsto (fun m => (L : ℂ)^k • v m a) atTop (𝓝 0) :=
    hSum.congr (fun m => clusterCoefficient_extract hL hζ ha hBound (v m))
  have hNe : (L : ℂ)^k ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hL)
  simpa only [smul_zero, smul_smul, inv_mul_cancel₀ hNe, one_smul] using
    hScaled.const_smul (((L : ℂ)^k)⁻¹)

end QG.Scalar.Scattering
