import QG.Scalar.Scattering.Collision.Generators.FixedTotalQuarticMeasure
import QG.Scalar.Scattering.Collision.Occupation.FixedTotalSchurPairing
import QG.Scalar.Scattering.Collision.Mixed.MixedFibreCount
import QG.Scalar.Scattering.Collision.Generators.LiftSymmetry

/-! The finite-occupation Wick form at one shared four-total. The profile
variation is the exact quartic in the fixed-total bound, even when all
number-changing vertices are retained in each trial. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

def appendSpins (a n : ℕ) (i : Spins (2+a)) (k : Spins n) : Spins (2+(a+n)) :=
  Fin.append i k ∘ Fin.cast (Nat.add_assoc 2 a n).symm

private theorem appendSpins_quartic (n : ℕ) (i : Spins 2) (k : Spins n) :
    appendSpins 0 n i k = Fin.append i (k ∘ Fin.cast (Nat.zero_add n)) := by
  funext p
  refine Fin.addCases (fun j => ?_) (fun j => ?_) p
  · change Fin.append i k (Fin.cast _ (j.castAdd (0+n))) = Fin.append i _ (j.castAdd (0+n))
    rw [show Fin.cast (Nat.add_assoc 2 0 n).symm (j.castAdd (0+n)) = j.castAdd n from Fin.ext rfl]
    simp only [Fin.append_left]
  · change Fin.append i k (Fin.cast _ (j.natAdd 2)) = Fin.append i _ (j.natAdd 2)
    rw [show Fin.cast (Nat.add_assoc 2 0 n).symm (j.natAdd 2) =
      (Fin.cast (Nat.zero_add n) j).natAdd 2 from Fin.ext rfl]
    simp only [Fin.append_right, Function.comp_apply]

private theorem quartic_sum_cast {m n : ℕ} (h : m = n)
    (F : Spins m → ℂ) :
    ∑ k : Spins n, F (k ∘ Fin.cast h) = ∑ k : Spins m, F k := by
  subst n
  simp

def fixedTotalEntry (M : BlockLaw) (a b n : ℕ)
    (u v : ∀ n, Sector (2+n)) (i : Spins (2+a)) (j : Spins (2+b))
    (z : SpectatorShells a b n) : ℂ :=
  ∑ k : Spins n,
    conj (v (b+n) z.2 (appendSpins b n j k)) *
      M (2+a) (2+b) (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j *
      u (a+n) z.1 (appendSpins a n i k)

/-- Conditional active row and column controls give an integrable
fixed-total entry if their weighted occupation norms are finite. -/
theorem fixedTotalEntry_integrable_of_schur {M : BlockLaw} (a b n : ℕ)
    {E : ℝ} {P : Four} (hP : P.1 ≤ E) (u v : ∀ n, Sector (2+n))
    (i : Spins (2+a)) (j : Spins (2+b))
    (hM : Measurable (fun z : Shell (2+a) × Shell (2+b) => M (2+a) (2+b) z.1 z.2 i j))
    {L : Shell (2+a) → ℝ≥0∞} (hL : Measurable L)
    {R : Shell (2+b) → ℝ≥0∞} (hR : Measurable R)
    (hin : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ p ∂occupationFibreMeasure a Q,
      (∫⁻ q, ‖M (2+a) (2+b) p q i j‖ₑ ∂occupationFibreMeasure b Q) ≤ L p)
    (hout : ∀ Q : Four, Q.1 ≤ E → ∀ᵐ q ∂occupationFibreMeasure b Q,
      (∫⁻ p, ‖M (2+a) (2+b) p q i j‖ₑ ∂occupationFibreMeasure a Q) ≤ R q)
    (hu : ∀ k, Measurable (fun p => u (a+n) p (appendSpins a n i k)))
    (hv : ∀ k, Measurable (fun q => v (b+n) q (appendSpins b n j k)))
    (hU : ∀ k, (∫⁻ p, L (spectatorActiveShell a n p) * ‖u (a+n) p (appendSpins a n i k)‖ₑ ^ 2
      ∂occupationFibreMeasure (a+n) P) < ∞)
    (hV : ∀ k, (∫⁻ q, R (spectatorActiveShell b n q) * ‖v (b+n) q (appendSpins b n j k)‖ₑ ^ 2
      ∂occupationFibreMeasure (b+n) P) < ∞) :
    Integrable (fixedTotalEntry M a b n u v i j) (fixedTotalSpectatorMeasure a b n P) := by
  let f (k : Spins n) (z : SpectatorShells a b n) : ℂ :=
    conj (v (b+n) z.2 (appendSpins b n j k)) *
      M (2+a) (2+b) (spectatorActiveShell a n z.1) (spectatorActiveShell b n z.2) i j *
      u (a+n) z.1 (appendSpins a n i k)
  change Integrable (fun z => ∑ k, f k z) (fixedTotalSpectatorMeasure a b n P)
  refine integrable_finsetSum (f := f) Finset.univ (fun k _ => ?_)
  have hm := hM.comp (((measurable_spectatorActiveShell a n).comp measurable_fst).prodMk
    ((measurable_spectatorActiveShell b n).comp measurable_snd))
  have hf := ((Complex.continuous_conj.measurable.comp ((hv k).comp measurable_snd)).mul hm).mul ((hu k).comp measurable_fst)
  refine ⟨hf.aestronglyMeasurable, hasFiniteIntegral_iff_enorm.mpr ?_⟩
  exact (fixedTotalSpectator_schur a b n hP hM hL hR hin hout (hu k) (hv k)).trans_lt
    (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hU k).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hV k).ne))

/-- The coefficient and spin indices are those of the canonical Wick lift. -/
def fixedTotalLifted (M : BlockLaw) (P : Four) (a b n : ℕ)
    (u v : ∀ n, Sector (2+n)) : ℂ :=
  (Real.sqrt ((2+(a+n)).factorial * (2+(b+n)).factorial : ℝ) /
    (n.factorial * Real.sqrt ((2+a).factorial * (2+b).factorial : ℝ)) : ℝ) *
      ∑ i : Spins (2+a), ∑ j : Spins (2+b),
        ∫ z, fixedTotalEntry M a b n u v i j z ∂fixedTotalSpectatorMeasure a b n P

/-- Keep incoming and outgoing occupations at most N+2. The outer sum
selects the actual shared spectator length of each term. -/
def fixedTotalLiftElement (M : BlockLaw) (P : Four) (N : ℕ)
    (u v : ∀ n, Sector (2+n)) : ℂ :=
  ∑ n ∈ Finset.range (N+1), ∑ a ∈ Finset.range (N-n+1), ∑ b ∈ Finset.range (N-n+1),
    fixedTotalLifted M P a b n u v

theorem fixedTotalLifted_adjoint (M : BlockLaw) (hM : SymmetricBlocks M)
    (P : Four) (a b n : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLifted M P b a n v u = conj (fixedTotalLifted M P a b n u v) := by
  have hs : MeasurePreserving (Prod.swap : SpectatorShells a b n → SpectatorShells b a n)
      (fixedTotalSpectatorMeasure a b n P) (fixedTotalSpectatorMeasure b a n P) :=
    ⟨measurable_swap, fixedTotalSpectatorMeasure_swap b a n P⟩
  simp only [fixedTotalLifted, map_mul, Complex.conj_ofReal, map_sum,
    mul_comm ((2+(b+n)).factorial : ℝ) ((2+(a+n)).factorial : ℝ),
    mul_comm ((2+b).factorial : ℝ) ((2+a).factorial : ℝ)]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← hs.integral_comp (Homeomorph.prodComm _ _).measurableEmbedding, ← integral_conj]
  apply integral_congr_ae
  filter_upwards [ae_fixedTotalSpectatorMeasure_active_total a b n P] with z hz
  simp only [fixedTotalEntry, Prod.fst_swap, Prod.snd_swap, map_sum,
    map_mul, Complex.conj_conj, hM (2+a) (2+b) _ _ i j hz]
  exact Finset.sum_congr rfl fun k _ => by ac_rfl

theorem fixedTotalLiftElement_adjoint (M : BlockLaw) (hM : SymmetricBlocks M)
    (P : Four) (N : ℕ) (u v : ∀ n, Sector (2+n)) :
    fixedTotalLiftElement M P N v u = conj (fixedTotalLiftElement M P N u v) := by
  simp only [fixedTotalLiftElement, map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    fixedTotalLifted_adjoint M hM P a b n u v

theorem symmetric_trialPrescribedBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) :
    SymmetricBlocks (trialPrescribedBlock A c β) := by
  have hpair (p q : Shell 2) (i j : Spins 2) (h : total p = total q) :
      trialPairCorrection A c β q p j i = conj (trialPairCorrection A c β p q i j) := by
    unfold trialPairCorrection
    rw [pairCos_swap p q i j h, ← h]
    by_cases hmix : mixedPair i ∧ mixedPair j
    · have hswap : mixedPair j ∧ mixedPair i := hmix.symm
      simp only [ite_eq_left hmix, ite_eq_left hswap, treeEntry_adjoint c p q i j, map_mul,
        map_div₀, map_ofNat, Complex.conj_ofReal]
    · have hswap : ¬(mixedPair j ∧ mixedPair i) := fun hs => hmix hs.symm
      simp [hmix, hswap]
  intro r s p q i j h
  rcases r with _ | _ | _ | r <;> rcases s with _ | _ | _ | s
  all_goals
    first
    | exact prescribedBlock_adjoint A c true p q i j h
    | change pairKernel A c false q p j i + trialPairCorrection A c β q p j i =
        conj (pairKernel A c false p q i j + trialPairCorrection A c β p q i j)
      rw [map_add, pairKernel_adjoint A c false p q i j h, hpair p q i j h]

/-- Only the quartic needs integrability to subtract the two trial forms.
All the other entries cancel by pointwise equality of their kernels. -/
def FixedTotalTrialQuarticIntegrable (M : BlockLaw) (P : Four)
    (u v : ∀ n, Sector (2+n)) : Prop :=
  ∀ n i j, Integrable (fixedTotalEntry M 0 0 n u v i j)
    (fixedTotalSpectatorMeasure 0 0 n P)

private theorem fixedTotalLifted_trial_sub (A : CollisionData) (c : Constants)
    (β γ : ℝ → ℝ) (P : Four) (a b n : ℕ) (u v : ∀ n, Sector (2+n))
    (hβ : FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P u v)
    (hγ : FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c γ) P u v) :
    fixedTotalLifted (trialPrescribedBlock A c β) P a b n u v -
      fixedTotalLifted (trialPrescribedBlock A c γ) P a b n u v =
      if a = 0 ∧ b = 0 then trialPairFibreForm A c β γ P (u n) (v n) else 0 := by
  by_cases hc : a = 0 ∧ b = 0
  · obtain ⟨rfl,rfl⟩ := hc
    rw [ite_eq_left ⟨rfl,rfl⟩]
    unfold fixedTotalLifted
    simp only [← mul_sub, ← Finset.sum_sub_distrib]
    have hk :
        trialPrescribedBlock A c β 2 2 - trialPrescribedBlock A c γ 2 2 =
          trialPairCorrection A c (β - γ) := trialPrescribedBlock_sub A c β γ 2 2
    simp_rw [← integral_sub (hβ n _ _) (hγ n _ _)]
    have he (i j : Spins 2) (z : SpectatorShells 0 0 n) :
        fixedTotalEntry (trialPrescribedBlock A c β) 0 0 n u v i j z -
          fixedTotalEntry (trialPrescribedBlock A c γ) 0 0 n u v i j z =
        ∑ k : Spins (0+n), conj (v (0+n) z.2 (Fin.append j k)) *
          trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
          u (0+n) z.1 (Fin.append i k) := by
      unfold fixedTotalEntry
      rw [← Finset.sum_sub_distrib, spectatorActiveShell_quartic_eq]
      simp_rw [appendSpins_quartic]
      rw [← quartic_sum_cast (Nat.zero_add n)]
      apply Finset.sum_congr rfl
      intro k _
      rw [← mul_sub_right_distrib, ← mul_sub, ← hk]
      rfl
    simp_rw [he, fixedTotalSpectatorMeasure_quartic_eq]
    let Q (m : ℕ) : ℂ :=
      (Real.sqrt ((2+n).factorial * (2+n).factorial : ℝ) /
        (n.factorial * Real.sqrt ((Nat.factorial 2) * (Nat.factorial 2) : ℝ)) : ℝ) *
        ∑ i : Spins 2, ∑ j : Spins 2, ∫ z, ∑ k : Spins m,
          conj (v m z.2 (Fin.append j k)) *
            trialPairCorrection A c (β-γ) (activePair z.1) (activePair z.2) i j *
            u m z.1 (Fin.append i k) ∂pairSpectatorFibreMeasure m P
    have hcoef : (2+(0+n)).factorial = (2+n).factorial := by rw [Nat.zero_add]
    rw [hcoef]
    exact congrArg Q (Nat.zero_add n)
  · rw [ite_eq_right (by simpa using hc)]
    have hk : trialPrescribedBlock A c β (2+a) (2+b) =
        trialPrescribedBlock A c γ (2+a) (2+b) := by
      rw [← sub_eq_zero, trialPrescribedBlock_sub]
      rw [Nat.add_comm 2 a, Nat.add_comm 2 b]
      cases a <;> cases b <;> first | rfl | exact (hc ⟨rfl,rfl⟩).elim
    unfold fixedTotalLifted fixedTotalEntry
    simp_rw [hk, sub_self]

theorem fixedTotalLiftElement_trial_sub (A : CollisionData) (c : Constants)
    (β γ : ℝ → ℝ) (P : Four) (N : ℕ) (u v : ∀ n, Sector (2+n))
    (hβ : FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P u v)
    (hγ : FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c γ) P u v) :
    fixedTotalLiftElement (trialPrescribedBlock A c β) P N u v -
      fixedTotalLiftElement (trialPrescribedBlock A c γ) P N u v =
      ∑ n ∈ Finset.range (N+1), trialPairFibreForm A c β γ P (u n) (v n) := by
  simp only [fixedTotalLiftElement, ← Finset.sum_sub_distrib, fixedTotalLifted_trial_sub A c β γ P _ _ _ u v hβ hγ]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.sum_eq_single 0]
  · simp only [true_and, Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true]
  · intro a _ ha
    simp [ha]
  · exact fun h => (h (Finset.mem_range.mpr (Nat.zero_lt_succ _))).elim

/-- The quartic variation estimate is a bound on the full finite-occupation
form. Its constant is uniform in the timelike total and the count cutoff. -/
theorem fixedTotalLiftElement_trial_sub_bound (A : CollisionData) (c : Constants) :
    ∃ K ≥ (0 : ℝ), ∀ {P : Four}, P ∈ futureCone →
      ∀ (β γ : ℝ → ℝ), Measurable β → Measurable γ → ∀ {D T : ℝ}, 0 ≤ D →
      c.G * invariantMass P ^ 2 / c.hbar ≤ T →
      (∀ s ∈ Set.Ioc (0 : ℝ) T, |β s - γ s| ≤ D * s ^ (3/2 : ℝ)) →
      ∀ (N : ℕ) (u v : ∀ n, Sector (2+n)),
      (∀ n i, Measurable (fun q => u n q i)) →
      (∀ n i, Measurable (fun q => v n q i)) →
      (∀ n (σ : Equiv.Perm (Fin (2+n))) q i, u n (q ∘ σ) (i ∘ σ) = u n q i) →
      (∀ n (σ : Equiv.Perm (Fin (2+n))) q i, v n (q ∘ σ) (i ∘ σ) = v n q i) →
      FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c β) P u v →
      FixedTotalTrialQuarticIntegrable (trialPrescribedBlock A c γ) P u v →
      let t := c.G * invariantMass P ^ 2 / c.hbar
      let C := ENNReal.ofReal (K * (D * t ^ (5/2 : ℝ)))
      ‖fixedTotalLiftElement (trialPrescribedBlock A c β) P N u v -
        fixedTotalLiftElement (trialPrescribedBlock A c γ) P N u v‖ₑ ≤
        C * (∑ n ∈ Finset.range (N+1), ∫⁻ q, mixedFibreDensity (u n) q ∂occupationFibreMeasure n P) ^ (1/2 : ℝ) *
          (∑ n ∈ Finset.range (N+1), ∫⁻ q, mixedFibreDensity (v n) q ∂occupationFibreMeasure n P) ^ (1/2 : ℝ) := by
  obtain ⟨K,hK,h⟩ := trialPairFibreCore_bound A c
  refine ⟨K,hK,?_⟩
  intro P hP β γ hβ hγ D T hD hT hprofile N u v hu hv husym hvsym hiβ hiγ t C
  rw [fixedTotalLiftElement_trial_sub A c β γ P N u v hiβ hiγ]
  exact h hP β γ hβ hγ hD hT hprofile (Finset.range (N+1)) u v hu hv husym hvsym

end QG.Scalar.Scattering
