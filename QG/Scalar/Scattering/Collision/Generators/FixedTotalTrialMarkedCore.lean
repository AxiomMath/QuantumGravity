import QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore
import QG.Scalar.Scattering.Collision.Generators.CollisionLiftAddition

/-! The trial quartic and both marked blocks on one physical occupation graph core. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Spectral Recognition

open private trialQuarticBlock_zero symmetric_trialQuarticBlock trialQuarticBlock_integrable
  trialQuarticBlock_column_bound from QG.Scalar.Scattering.Collision.Generators.FixedTotalTrialPairCore
open private exists_fixedTotal_graphCore_of_column_bound from QG.Scalar.Scattering.Collision.Occupation.FixedTotalMarkedCore

theorem fixedTotalEntry_add_blocks (M L : BlockLaw) (a b n : ℕ)
    (u v : ∀ n, Sector (2+n)) (i : Spins (2+a)) (j : Spins (2+b)) :
    fixedTotalEntry (M + L) a b n u v i j =
      fixedTotalEntry M a b n u v i j + fixedTotalEntry L a b n u v i j := by
  funext q
  simp only [fixedTotalEntry, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

theorem fixedTotalCompressionIntegrable_add (M L : BlockLaw)
    {P : Four} {hP : P ∈ futureCone} {N : ℕ}
    (hM : FixedTotalCompressionIntegrable M P hP N)
    (hL : FixedTotalCompressionIntegrable L P hP N) :
    FixedTotalCompressionIntegrable (M + L) P hP N := by
  intro n hn a ha b hb u v i j
  rw [fixedTotalEntry_add_blocks]
  exact (hM n hn a ha b hb u v i j).add (hL n hn a ha b hb u v i j)

theorem fixedTotalOccupationCoreElement_add_blocks (M L : BlockLaw)
    {P : Four} {hP : P ∈ futureCone}
    (hM : ∀ N, FixedTotalCompressionIntegrable M P hP N)
    (hL : ∀ N, FixedTotalCompressionIntegrable L P hP N)
    (u v : fixedTotalFiniteOccupations P hP) :
    fixedTotalOccupationCoreElement (M + L) u v =
      fixedTotalOccupationCoreElement M u v + fixedTotalOccupationCoreElement L u v := by
  let N := max u.property.choose v.property.choose
  let U := fixedTotalOccupationSumWave u.val
  let V := fixedTotalOccupationSumWave v.val
  have he (n a b : ℕ) (hn : n ∈ Finset.range (N+1)) (ha : a ∈ Finset.range (N-n+1))
      (hb : b ∈ Finset.range (N-n+1)) :
      fixedTotalLifted (M+L) P a b n U V =
        fixedTotalLifted M P a b n U V + fixedTotalLifted L P a b n U V := by
    unfold fixedTotalLifted
    have h (i : Spins (2+a)) (j : Spins (2+b)) :
        (∫ z, fixedTotalEntry (M + L) a b n U V i j z ∂fixedTotalSpectatorMeasure a b n P) =
          (∫ z, fixedTotalEntry M a b n U V i j z ∂fixedTotalSpectatorMeasure a b n P) +
          ∫ z, fixedTotalEntry L a b n U V i j z ∂fixedTotalSpectatorMeasure a b n P := by
      rw [fixedTotalEntry_add_blocks]
      exact integral_add (hM N n hn a ha b hb u.val v.val i j)
        (hL N n hn a ha b hb u.val v.val i j)
    simp only [h, Finset.sum_add_distrib, mul_add]
  unfold fixedTotalOccupationCoreElement fixedTotalLiftElement
  simp only [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n hn => Finset.sum_congr rfl fun a ha =>
    Finset.sum_congr rfl fun b hb => he n a b hn ha hb

/-- The portion of the trial prescription with only the quartic and its
two physical marked blocks, in both orientations. -/
def trialQuarticMarkedBlock (A : CollisionData) (c : Constants) (β : ℝ → ℝ) : BlockLaw :=
  trialQuarticBlock A c β + (originalMarkBlock A c + addedMarkBlock A c)

/-- The quartic and both physical marks have a self-adjoint closure
on the same finite-occupation graph core, with the exact Wick form. -/
theorem exists_trialQuarticMarked_fixedTotal_graphCore (A : CollisionData) (c : Constants)
    (β : ℝ → ℝ) (hβ : Measurable β) {B : ℝ} (hB : ∀ t > 0, |β t| ≤ B)
    (hA : A.ratio = ratio) (hRs : A.Rs ≤ 1/2) {P : Four} (hP : P ∈ futureCone) :
    let H := fixedTotalOccupationSumHilbert P hP
    let D := fixedTotalFiniteOccupations P hP
    ∃ T : PartialOp H, IsSelfAdjoint T ∧ IsGraphCore T D ∧
      ∃ hD : D ≤ T.domain, ∀ u v : D,
        ⟪(v : H.E), T ⟨u, hD u.property⟩⟫_ℂ =
          fixedTotalOccupationCoreElement (trialQuarticMarkedBlock A c β) u v := by
  obtain ⟨Cq, hCq, hq⟩ := trialQuarticBlock_column_bound A c β hβ hB hP
  obtain ⟨Co, hCo, ho⟩ := exists_fixedTotalOriginalMark_bound A c hA
  obtain ⟨Ca, hCa, ha⟩ := exists_fixedTotalAddedMark_bound A c hRs
  let Q := trialQuarticBlock A c β
  let O := originalMarkBlock A c
  let A' := addedMarkBlock A c
  have hsO : FixedTotalMarkedSupport O := fixedTotalOriginalMark_support A c
  have hsA : FixedTotalMarkedSupport A' := fixedTotalAddedMark_support A c
  have hIQ : ∀ N, FixedTotalCompressionIntegrable Q P hP N := trialQuarticBlock_integrable A c β hβ hB
  have hIO : ∀ N, FixedTotalCompressionIntegrable O P hP N :=
    fixedTotalMarked_compressionIntegrable O hsO
      (fun n u v => (ho hP n u v).1) (fun n u v => (ho hP n u v).2.1)
  have hIA : ∀ N, FixedTotalCompressionIntegrable A' P hP N :=
    fixedTotalMarked_compressionIntegrable A' hsA
      (fun n u v => (ha hP n u v).1) (fun n u v => (ha hP n u v).2.1)
  have hIM (N : ℕ) : FixedTotalCompressionIntegrable (O+A') P hP N :=
    fixedTotalCompressionIntegrable_add O A' (hIO N) (hIA N)
  have hoC : 0 ≤ Co * P.1 ^ 2 := by positivity
  have haC : 0 ≤ Ca * P.1 ^ 2 := by positivity
  have hcO := fixedTotalMarkedCore_column_bound O hsO hoC
    (fun n u v => (ho hP n u v).2.2.1) (fun n u v => (ho hP n u v).2.2.2)
  have hcA := fixedTotalMarkedCore_column_bound A' hsA haC
    (fun n u v => (ha hP n u v).2.2.1) (fun n u v => (ha hP n u v).2.2.2)
  refine exists_fixedTotal_graphCore_of_column_bound (Q + (O + A'))
    (symmetricBlocks_add (symmetric_trialQuarticBlock A c β)
      (symmetricBlocks_add (symmetric_originalMarkBlock A c) (symmetric_addedMarkBlock A c)))
    (fun N => fixedTotalCompressionIntegrable_add Q (O+A') (hIQ N) (hIM N)) ?_
    (C := Cq + (2*(Co*P.1^2) + 2*(Ca*P.1^2))) (by positivity) ?_
  · intro a b hab
    simp only [Pi.add_apply, Q, O, A', trialQuarticBlock_zero A c β a b (by omega),
      fixedTotalMarked_upper_step _ hsO a b hab, fixedTotalMarked_upper_step _ hsA a b hab, add_zero]
  · intro N u v hN
    rw [fixedTotalOccupationCoreElement_add_blocks Q (O+A') hIQ hIM,
      fixedTotalOccupationCoreElement_add_blocks O A' hIO hIA]
    exact ((norm_add_le _ _).trans (add_le_add (hq N u v hN)
      ((norm_add_le _ _).trans (add_le_add (hcO N u v hN) (hcA N u v hN))))).trans_eq (by ring)

end QG.Scalar.Scattering
