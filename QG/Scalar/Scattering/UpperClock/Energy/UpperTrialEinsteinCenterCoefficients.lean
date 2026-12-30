import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

/-! The actual center integrand as a finite list of continuous
multilinear forms. Each coefficient keeps its two center-wave slots
explicit for coefficientwise integration. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private centerPair centerPair_apply intensity localDensity from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterJets
open private strongFree
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakPair_self from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private diagonal from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialCenterMultilinear

set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 200000
set_option synthInstance.maxSize 2048

private local instance : CompleteSpace freeSpace := freeSpace_closed.completeSpace_coe

private abbrev E := ↥freeSpace
private abbrev Form (n : ℕ) := ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ
private abbrev Pair := E →L[ℝ] E →L[ℝ] ℝ
private local instance : NormedAddCommGroup (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedAddCommGroup
private local instance : NormedSpace ℝ (E →L[ℝ] ℝ) := ContinuousLinearMap.toNormedSpace

private def prepend {n : ℕ} (p : Pair) (T : Form n) : Form (n + 2) := by
  let S := LinearMap.toSpanSingleton ℝ _ T.toMultilinearMap
  let P : E →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ :=
    { toFun := fun x => (S.comp (p x).toLinearMap).uncurryLeft
      map_add' := fun x y => by
        ext u
        simp only [LinearMap.uncurryLeft_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, map_add, add_apply]
      map_smul' := fun s x => by
        ext u
        simp only [LinearMap.uncurryLeft_apply, LinearMap.comp_apply,
          ContinuousLinearMap.coe_coe, map_smul, smul_apply,
          RingHom.id_apply] }
  refine P.uncurryLeft.mkContinuous (‖p‖ * ‖T‖) ?_
  intro u
  change ‖p (u 0) (u (Fin.succ 0)) * T (Fin.tail (Fin.tail u))‖ ≤ _
  rw [norm_mul, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hp : ‖p (u 0) (u (Fin.succ 0))‖ ≤ (‖p‖ * ‖u 0‖) * ‖u (Fin.succ 0)‖ :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  have htail : (∏ i : Fin n, ‖Fin.tail (Fin.tail u) i‖) = ∏ i : Fin n, ‖u i.succ.succ‖ := rfl
  exact (mul_le_mul hp (T.le_opNorm _) (norm_nonneg _) (by positivity)).trans_eq (by rw [htail]; ring)

private theorem prepend_apply {n : ℕ} (p : Pair) (T : Form n) (u : Fin (n + 2) → E) :
    prepend p T u = p (u 0) (u (Fin.succ 0)) * T (Fin.tail (Fin.tail u)) := rfl

private def energyPair : Pair := (2 : ℝ)⁻¹ • trialWeakPhasePair

private theorem energyPair_diagonal (z : E) : energyPair z z = strongFree z := by
  simp only [energyPair, smul_apply, smul_eq_mul, weakPair_self, strongFree_weakNorm]
  ring

private def phaseTaylorCoeff (c : Constants) (n : ℕ) : Form n :=
  (n.factorial : ℝ)⁻¹ • iteratedFDeriv ℝ n (trialEinsteinPhysicalRemainder c) 0

private def localizedEnergyPair (K : E →L[ℝ] E) : Pair := energyPair.bilinearComp K K

private def densityTerm (c : Constants) (K : E →L[ℝ] E) (n : ℕ) : Form (n + 2) :=
  prepend (localizedEnergyPair K) ((phaseTaylorCoeff c n).compContinuousLinearMap (fun _ => K))

private def biasTerm (K : E →L[ℝ] E) (β : ℝ) : Form 4 :=
  β • prepend (localizedEnergyPair K)
    (prepend (localizedEnergyPair K) (ContinuousMultilinearMap.uncurry0 ℝ E (1 : ℝ)))

variable {η θ θ' : Space3 → ℝ} {A R : ℝ}
variable (L : TrialEinsteinCenterOperators η θ θ' A R) (c : Constants)

def trialEinsteinCenterTerm (n : ℕ) (b : Space3) : Form (n + 4) :=
  prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (densityTerm c (L.localize b) n)

def trialEinsteinCenterBias (β : ℝ) (b : Space3) : Form 6 :=
  prepend ((2 : ℝ)⁻¹ • centerPair (L.wave b)) (biasTerm (L.localize b) β)

theorem trialEinsteinCenterIntegrand_coefficients (N : ℕ) (β : ℝ) (x : E) (b : Space3) :
    trialEinsteinCenterIntegrand L c N β x b =
      (∑ n ∈ Finset.range (N + 3), diagonal (trialEinsteinCenterTerm L c n b) x) +
      diagonal (trialEinsteinCenterBias L β b) x := by
  have hWave : ((2 : ℝ)⁻¹ • centerPair (L.wave b)) x x = intensity (L.wave b) x := by
    rw [intensity]
    simp only [smul_apply, smul_eq_mul]
    rw [centerPair_apply, real_inner_self_eq_norm_sq]
    ring
  simp only [smul_apply, smul_eq_mul] at hWave
  have hEnergy : localizedEnergyPair (L.localize b) x x = strongFree (L.localize b x) :=
    show energyPair (L.localize b x) (L.localize b x) = _ from energyPair_diagonal _
  simp only [diagonal, trialEinsteinCenterTerm, trialEinsteinCenterBias, densityTerm, biasTerm,
    prepend_apply, smul_apply, smul_eq_mul, Fin.tail_def, hWave, hEnergy,
    ContinuousMultilinearMap.compContinuousLinearMap_apply, ContinuousMultilinearMap.uncurry0_apply,
    phaseTaylorCoeff, mul_one, ← Finset.mul_sum]
  unfold trialEinsteinCenterIntegrand localDensity trialEinsteinDensity remainderCut trialTaylorCutoff
  simp only [smul_eq_mul]
  ring

/-- Fréchet differentiation of the original Cartesian center integral
by integration of each scalar coefficient at fixed argument tuples.
The two wave slots are included in every stated coefficient supplier. -/
theorem trialEinsteinCenterMass_coefficients_fderiv (N : ℕ) (β : ℝ)
    (hI : ∀ n < N + 3, ∀ u, Integrable (fun b => trialEinsteinCenterTerm L c n b u))
    (hIβ : ∀ u, Integrable (fun b => trialEinsteinCenterBias L β b u))
    (B : ℕ → ℝ) (Bβ : ℝ)
    (hB : ∀ n < N + 3, ∀ u, |∫ b, trialEinsteinCenterTerm L c n b u| ≤ B n * ∏ i, ‖u i‖)
    (hBβ : ∀ u, |∫ b, trialEinsteinCenterBias L β b u| ≤ Bβ * ∏ i, ‖u i‖)
    (x v w : E) :
    (fderiv ℝ (trialEinsteinCenterMass L c N β) x v =
      ∫ b, trialEinsteinCenterDeriv L c N β x b v) ∧
    (fderiv ℝ (fderiv ℝ (trialEinsteinCenterMass L c N β)) x v w =
      ∫ b, trialEinsteinCenterHessian L c N β x b v w) := by
  classical
  let J := Option (Fin (N + 3))
  let degree : J → ℕ := fun j => Option.rec 6 (fun i => i.val + 4) j
  let terms (j : J) : Space3 → Form (degree j) :=
    match j with
    | none => trialEinsteinCenterBias L β
    | some i => trialEinsteinCenterTerm L c i.val
  let caps : J → ℝ := fun j => Option.rec Bβ (fun i => B i.val) j
  have hInt (j : J) (u : Fin (degree j) → E) : Integrable (fun b => terms j b u) := by
    cases j with
    | none => exact hIβ u
    | some i => exact hI i i.isLt u
  have hBound (j : J) (u : Fin (degree j) → E) :
      |∫ b, terms j b u| ≤ caps j * Finset.prod (@Finset.univ (Fin (degree j)) (Fin.fintype (degree j))) (fun i => ‖u i‖) := by
    cases j with
    | none => exact hBβ u
    | some i => exact hB i i.isLt u
  have he (b : Space3) : (fun z => ∑ j : J, diagonal (terms j b) z) =
      fun z => trialEinsteinCenterIntegrand L c N β z b := by
    funext z
    rw [trialEinsteinCenterIntegrand_coefficients L c]
    simp only [J, Fintype.sum_option, terms]
    rw [add_comm (diagonal (trialEinsteinCenterBias L β b) z)]
    exact congrArg (· + diagonal (trialEinsteinCenterBias L β b) z)
      (Fin.sum_univ_eq_sum_range (fun n => diagonal (trialEinsteinCenterTerm L c n b) z) (N + 3))
  have he₀ : (fun z => ∫ b, ∑ j : J, diagonal (terms j b) z) =
      trialEinsteinCenterMass L c N β := by
    funext z
    exact integral_congr_ae (Eventually.of_forall fun b => congrFun (he b) z)
  have he₁ (b : Space3) :
      fderiv ℝ (fun z => ∑ j : J, diagonal (terms j b) z) =
        fun z => trialEinsteinCenterDeriv L c N β z b := by
    rw [he b]
    funext z
    exact (trialEinsteinCenterIntegrand_hasFDerivAt L c N β z b).fderiv
  have h := trialCenterIntegrateFiniteCoefficients degree terms hInt caps hBound x v w
  dsimp only at h
  simp only [he₀, he₁] at h
  refine ⟨h.1, h.2.trans (integral_congr_ae (Eventually.of_forall fun b => ?_))⟩
  change fderiv ℝ (fun z => trialEinsteinCenterDeriv L c N β z b) x v w = _
  rw [(trialEinsteinCenterDeriv_hasFDerivAt L c N β x b).fderiv]

end QG.Scalar.Scattering
