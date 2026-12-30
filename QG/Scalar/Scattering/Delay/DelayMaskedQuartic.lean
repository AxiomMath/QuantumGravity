import QG.Scalar.Scattering.Delay.DelayTotalGenerator
import QG.Scalar.Scattering.PairComparison.PairCompression

/-! The original physical quartic on a finite-energy delayed occupation. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ComplexConjugate ENNReal Classical

namespace QG.Scalar.Scattering

open ScalarModel Recognition Canonical.RadialDelay

variable {c : Constants} {x : Realized c}

theorem measurableSet_delayActivePair (c : Constants) (W : Windows) (n : ℕ) :
    MeasurableSet {p : Shell 2 | Q₂ c W n p} := by
  let m (p : Shell 2) := invariantMass (total p) / c.mass
  let e (p : Shell 2) := (total p).1 / c.mass
  have hm : Measurable m := by dsimp [m, invariantMass, total, nullVec, minkowski]; fun_prop
  have he : Measurable e := by dsimp [e, total, nullVec]; fun_prop
  have hj (j : Fin 2) : MeasurableSet {p : Shell 2 | fast W n (‖p j‖ / c.mass)} := by
    simp only [fast]
    exact measurableSet_le measurable_const (((measurable_pi_apply j).norm).div_const _)
  rw [show {p : Shell 2 | Q₂ c W n p} =
    ({p : Shell 2 | min (1/2) (m p ^ (1/4 : ℝ)) ≤ m p / e p} ∩
      ⋂ j : Fin 2, {p | fast W n (‖p j‖ / c.mass)}) by
        ext p
        simp [Q₂, e, m]]
  exact (measurableSet_le (measurable_const.min (hm.pow_const _)) (hm.div he)).inter
    (MeasurableSet.iInter hj)

/-- The two physical input and output masks on the original four-leg kernel. -/
def delayMaskedPairKernel (A : CollisionData) (c : Constants) (W : Windows)
    (n : ℕ) : KernelRS 2 2 :=
  fun p q i j => if Q₂ c W n p ∧ Q₂ c W n q then pairKernel A c false p q i j else 0

theorem measurable_delayMaskedPairKernel (A : CollisionData) (c : Constants) (W : Windows)
    (n : ℕ) (i j : Spins 2) :
    Measurable (fun z : Shell 2 × Shell 2 => delayMaskedPairKernel A c W n z.1 z.2 i j) := by
  have h := measurableSet_delayActivePair c W n
  let S : Set (Shell 2 × Shell 2) := {z | Q₂ c W n z.1 ∧ Q₂ c W n z.2}
  have hS : MeasurableSet S := (h.preimage measurable_fst).inter (h.preimage measurable_snd)
  change Measurable (fun z => if z ∈ S then pairKernel A c false z.1 z.2 i j else 0)
  exact Measurable.ite hS (measurable_pairKernel A c false i j) measurable_const

theorem delayMaskedPairKernel_contraction (A : CollisionData) (c : Constants) (W : Windows)
    (n : ℕ) (u v : Sector 2) (z : Shell 2 × Shell 2) :
    contraction (delayMaskedPairKernel A c W n) u v z =
      contraction (pairKernel A c false) (restrictPair c W n u) (restrictPair c W n v) z := by
  by_cases h₁ : Q₂ c W n z.1 <;> by_cases h₂ : Q₂ c W n z.2 <;>
    simp [contraction, delayMaskedPairKernel, restrictPair, h₁, h₂]

private theorem delayMaskedPairKernel_schur (A : CollisionData) (c : Constants) (W : Windows)
    (n : ℕ) (D : ℝ) :
    PairFibreSchurBound (pairEnergyNormalizedKernel (delayMaskedPairKernel A c W n)) D := by
  intro i j
  obtain ⟨C, hC, hB⟩ := pairFibreSchurBound_energyNormalized A c false D i j
  have hle (p q : Shell 2) :
      ‖pairEnergyNormalizedKernel (delayMaskedPairKernel A c W n) p q i j‖ₑ ≤
        ‖pairEnergyNormalizedKernel (pairKernel A c false) p q i j‖ₑ := by
    by_cases h : Q₂ c W n p ∧ Q₂ c W n q
    · simp only [pairEnergyNormalizedKernel, delayMaskedPairKernel, ite_eq_left h, le_refl]
    · simp [pairEnergyNormalizedKernel, delayMaskedPairKernel, h]
  refine ⟨C, hC, fun P hP hD a => ?_⟩
  exact ⟨(lintegral_mono (fun b => hle (boostedRestPair P a) (boostedRestPair P b))).trans
    (hB P hP hD a).1, (lintegral_mono (fun b => hle (boostedRestPair P b) (boostedRestPair P a))).trans
    (hB P hP hD a).2⟩

private theorem delayMaskedQuartic_symmetric (A : CollisionData) (c : Constants) (W : Windows)
    (n : ℕ) : SymmetricBlocks (pairOnlyBlock (delayMaskedPairKernel A c W n)) := by
  intro r s p q i j h
  by_cases hr : (r, s) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hr
    simp only [pairOnlyBlock_two_two, delayMaskedPairKernel]
    by_cases hmask : Q₂ c W n p ∧ Q₂ c W n q
    · rw [ite_eq_left hmask, ite_eq_left ⟨hmask.2, hmask.1⟩]
      exact pairKernel_adjoint A c false p q i j h
    · have hswap : ¬ (Q₂ c W n q ∧ Q₂ c W n p) := fun a => hmask ⟨a.2, a.1⟩
      simp [hmask, hswap]
  · have hs : (s, r) ≠ (2, 2) := fun h' => hr (congrArg Prod.swap h')
    simp [pairOnlyBlock, hr, hs]


private theorem delayMaskedQuartic_integrable (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) : CollisionLiftIntegrable p (pairOnlyBlock (delayMaskedPairKernel A c W m)) := by
  intro r s n hr hs u v a
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  by_cases hrs : (r, s) = (2, 2)
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hrs
    let K := delayMaskedPairKernel A c W m
    let D := max u.property.choose_spec.choose v.property.choose_spec.choose
    have hu : boundedEnergy x D u :=
      boundedEnergy_mono (le_max_left _ _) u.property.choose_spec.choose_spec.1
    have hv : boundedEnergy x D v :=
      boundedEnergy_mono (le_max_right _ _) v.property.choose_spec.choose_spec.1
    have hμ := measurable_delayMaskedPairKernel A c W m
    have hmarg := pairWeightedMarginals_of_fibreSchur p K hμ
      (pairFibreSchurBound_of_energy_normalized (delayMaskedPairKernel_schur A c W m D))
    have h := integrable_spectator_contraction_of_weightedMarginals p (by decide : 2 ≤ 2)
      (by decide : 2 ≤ 2) K hμ hmarg u v hu hv a
    exact ⟨h.prod_right_ae, h.integral_prod_left⟩
  · have hz (k : Shell n) : spectatorColumn (x := x)
        (pairOnlyBlock (delayMaskedPairKernel A c W m)) r s n u v a k = 0 := by
      funext z
      simp [spectatorColumn, pairOnlyBlock, hrs, contraction]
    exact ⟨Eventually.of_forall (fun k => by rw [hz]; exact integrable_zero _ _ _), by simp [hz]⟩

private def delayMaskedQuartic_core (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) : PartialOp x.H :=
  let K := delayMaskedPairKernel A c W m
  collisionLiftCoreOperator (delayMaskedQuartic_symmetric A c W m)
    (delayMaskedQuartic_integrable p A W m)
    (pairOnlyBlock_count_bound p K (measurable_delayMaskedPairKernel A c W m)
      (delayMaskedPairKernel_schur A c W m))


private def delayMaskedQuartic_linear (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) (D : ℝ) : x.H.E →ₗ[ℂ] x.H.E :=
  (collisionCompressionCut x D m).toLinearMap.comp
    ((delayMaskedQuartic_core p A W m).toFun.comp (compressionInput x D m))

private theorem delayMaskedQuartic_bounded (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) (D : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ u, ‖delayMaskedQuartic_linear p A W m D u‖ ≤ C * ‖u‖ := by
  let T := delayMaskedQuartic_core p A W m
  have hT : ∃ C : ℝ, 0 ≤ C ∧ ∀ N (u : collisionCoreSubmodule x),
      boundedEnergy x D u → finiteCount x N u → ‖T u‖ ≤ C * ((N : ℝ) + 1) * ‖u‖ := by
    unfold T delayMaskedQuartic_core
    exact collisionLiftCoreOperator_norm_le _ _ _ D
  obtain ⟨C, hC, hT⟩ := hT
  refine ⟨C * ((m : ℝ) + 1), by positivity, fun u => ?_⟩
  let u' := compressionInput x D m u
  calc
    ‖delayMaskedQuartic_linear p A W m D u‖ ≤ ‖T u'‖ :=
      collisionCompressionCut_contract D m (T u')
    _ ≤ C * ((m : ℝ) + 1) * ‖u'‖ :=
      hT m u' (compressionInput_energy D m u) (compressionInput_count D m u)
    _ ≤ _ := mul_le_mul_of_nonneg_left (collisionCompressionCut_contract D m u) (by positivity)

/-- Bounded physical quartic with active masks at total occupation m,
compressed by the same finite energy and count cut at both faces. -/
def delayMaskedQuartic (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) (D : ℝ) : Op x.H :=
  (delayMaskedQuartic_linear p A W m D).mkContinuous _
    (delayMaskedQuartic_bounded p A W m D).choose_spec.2

theorem delayMaskedQuartic_inner (p : Packets x) (A : CollisionData) (W : Windows)
    (m : ℕ) (D : ℝ) (u v : x.H.E) :
    ⟪v, delayMaskedQuartic p A W m D u⟫_ℂ =
      liftElement p (pairOnlyBlock (delayMaskedPairKernel A c W m)) m
        (collisionCompressionCut x D m u) (collisionCompressionCut x D m v) := by
  let P := collisionCompressionCut x D m
  let T := delayMaskedQuartic_core p A W m
  change ⟪v, P (T (compressionInput x D m u))⟫_ℂ = _
  have hP : P.adjoint = P := (collisionCompressionCut_selfAdjoint x D m).adjoint_eq
  rw [← P.adjoint_inner_left, hP]
  unfold T delayMaskedQuartic_core
  let u' := compressionInput x D m u
  let v' := compressionInput x D m v
  change ⟪(v' : x.H.E), collisionLiftCoreOperator _ _ _ u'⟫_ℂ = _
  rw [collisionLiftCoreOperator_inner, collisionCoreElement_eq _ _ _ _
    (compressionInput_count D m u) (compressionInput_count D m v)]
  rfl

end QG.Scalar.Scattering
