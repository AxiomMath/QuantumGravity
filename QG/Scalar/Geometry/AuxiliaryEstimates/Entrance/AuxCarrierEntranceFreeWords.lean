import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular
import QG.Scalar.Geometry.MassVariation.MassRayCartesianJetNorm

/-! Every fixed-order free value and rate word has rapid annular decay. -/

noncomputable section
open QG.ScalarModel QG.Canonical QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry.Dirichlet
open scoped ContDiff

namespace QG.Scalar.Geometry.AuxiliaryPrice

open private freeMetricValue densityValuePerturbation_free from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceFreeAnnular
open private partialD_spatialDilate from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceAnnular
open private entry_scaleRates from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxCarrierEntranceDilatedEquation
open private spatialDifferentialWord_const_smul spatialDifferentialWord_pi spatialDifferentialWord_zero from
  QG.Scalar.Geometry.MassVariation.MassRayDensitySpatialJets
open private spatialDifferentialWord_clm from QG.Scalar.Geometry.MassVariation.MassRaySpatialMultiplierOrbit

private theorem spatialDifferentialWord_partialD (f : Function3) (w : List Axis) (i : Axis) :
    spatialDifferentialWord (partialD f i) w = spatialDifferentialWord f (w ++ [i]) := by
  simp only [spatialDifferentialWord, List.foldr_append, List.foldr_cons, List.foldr_nil]
  rfl

private theorem norm_spatialDifferentialWord_le {f : Function3} (w : List Axis)
    (hf : ContDiff ℝ (w.length : ℕ∞ω) f) (x : Space3) :
    ‖spatialDifferentialWord f w x‖ ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  nth_rw 1 [← List.ofFn_get w]
  exact spatialDifferentialWord_norm_le_iteratedFDeriv hf w.get x

private theorem bound_sum {ι κ : Type*} [Fintype ι] [Fintype κ] (g : ι → κ → ℝ)
    (hg : ∀ i j, 0 ≤ g i j) (i : ι) (j : κ) : g i j ≤ ∑ k, ∑ l, g k l :=
  (Finset.single_le_sum (fun l _ => hg i l) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun k => ∑ l, g k l)
      (fun k _ => Finset.sum_nonneg fun l _ => hg k l) (Finset.mem_univ i))

/-- At fixed carrier and frequency, the free wave is rapidly decaying
in every ordered rescaled value and rate word, uniformly over phase. -/
theorem CarrierEntranceSlice.rapid_dilatedFree_words {c : Constants} {S Q B : ℝ} {u : CarrierData}
    {a : ℝ → Aux} (E : CarrierEntranceSlice c Q u a) (hu : CarrierInput S Q B u)
    {η : ℝ} (hη : 0 < η) (m n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t r : ℝ) (x : Space3), 0 < r → η ≤ ‖x‖ →
      let Z₀ := fun p => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • p))
      let D₀ := fun p => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • p))
      ContDiff ℝ ∞ Z₀ ∧
      (∀ i, ContDiff ℝ ∞ (fun p => (D₀ p).entry i)) ∧
      ∀ w : List Axis, w.length ≤ n →
      r ^ m * ‖spatialDifferentialWord Z₀ w x‖ ≤ C ∧
        ∀ i, r ^ m * ‖spatialDifferentialWord (fun p => (D₀ p).entry i) w x‖ ≤ C := by
  classical
  let q (t r : ℝ) (i : Component) : Function3 := fun p => alongCarrier Q t (u.q i) (r • p)
  let p (t r : ℝ) (i : Component) : Function3 := fun z => alongCarrier Q t (u.p i) (r • z)
  choose Aq hAq bq using fun (i : Component) (k : Fin (n+2)) =>
    rapid_annular_iteratedFDeriv (hu.2 i).1 (u.regular i).1 Q hη m (k : ℕ) 0
  choose Ap hAp bp using fun (i : Component) (k : Fin (n+1)) =>
    rapid_annular_iteratedFDeriv (hu.2 i).2 (u.regular i).2 Q hη m (k : ℕ) 1
  let K := (∑ i, ∑ j, Aq i j) + ∑ i, ∑ j, Ap i j
  have hKq : 0 ≤ ∑ i, ∑ j, Aq i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hAq i j
  have hKp : 0 ≤ ∑ i, ∑ j, Ap i j :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hAp i j
  have hK : 0 ≤ K := add_nonneg hKq hKp
  let L := 1 + ‖c.kappa‖ + ‖c.kappa⁻¹‖ + ‖c.kappa‖ * ‖freeMetricValue‖
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hL₀ : 1 ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹,
      mul_nonneg (abs_nonneg c.kappa) (norm_nonneg freeMetricValue)]
  have hL₁ : ‖c.kappa‖ ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹,
      mul_nonneg (abs_nonneg c.kappa) (norm_nonneg freeMetricValue)]
  have hL₂ : ‖c.kappa⁻¹‖ ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹,
      mul_nonneg (abs_nonneg c.kappa) (norm_nonneg freeMetricValue)]
  have hL₃ : ‖c.kappa‖ * ‖freeMetricValue‖ ≤ L := by
    dsimp [L]
    linarith only [abs_nonneg c.kappa, abs_nonneg c.kappa⁻¹,
      mul_nonneg (abs_nonneg c.kappa) (norm_nonneg freeMetricValue)]
  refine ⟨L*K,by positivity,fun t r x hr hx => ?_⟩
  dsimp only
  let Z₀ := fun z => densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • z))
  let D₀ := fun z => scaleRates r (baseDensityRates c (E.amplitude t) 0 (r • z))
  let v : Space3 → Component → ℝ := fun z i => q t r i z
  let P (i : Component) : Function3 := r • p t r i
  have hq (i : Component) : ContDiff ℝ ∞ (q t r i) := by
    obtain ⟨g,hg⟩ := (hu.2 i).1.trace (u.regular i).1 Q t
    change ContDiff ℝ ∞ (fun z => alongCarrier Q t (u.q i) (r • z))
    rw [← hg]
    exact g.smooth'.comp (contDiff_id.const_smul r)
  have hp (i : Component) : ContDiff ℝ ∞ (p t r i) := by
    obtain ⟨g,hg⟩ := (hu.2 i).2.trace (u.regular i).2 Q t
    change ContDiff ℝ ∞ (fun z => alongCarrier Q t (u.p i) (r • z))
    rw [← hg]
    exact g.smooth'.comp (contDiff_id.const_smul r)
  have hP (i : Component) : ContDiff ℝ ∞ (P i) := (hp i).const_smul r
  have bQ (i : Component) (w : List Axis) (hw : w.length ≤ n+1) :
      r^m * ‖spatialDifferentialWord (q t r i) w x‖ ≤ K := by
    let j : Fin (n+2) := ⟨w.length, by omega⟩
    refine (mul_le_mul_of_nonneg_left (norm_spatialDifferentialWord_le w ((hq i).of_le (by simp)) x)
      (pow_nonneg hr.le _)).trans ?_
    exact ((by simpa only [j, add_zero] using bq i j t r x hr hx :
      r^m * ‖iteratedFDeriv ℝ w.length (q t r i) x‖ ≤ Aq i j).trans (bound_sum Aq hAq i j)).trans
      (le_add_of_nonneg_right hKp)
  have bP (i : Component) (w : List Axis) (hw : w.length ≤ n) :
      r^m * ‖spatialDifferentialWord (P i) w x‖ ≤ K := by
    let j : Fin (n+1) := ⟨w.length, by omega⟩
    rw [spatialDifferentialWord_const_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg hr.le,
      ← mul_assoc, ← pow_succ]
    refine (mul_le_mul_of_nonneg_left (norm_spatialDifferentialWord_le w ((hp i).of_le (by simp)) x)
      (pow_nonneg hr.le _)).trans ?_
    exact ((bp i j t r x hr hx).trans (bound_sum Ap hAp i j)).trans (le_add_of_nonneg_left hKq)
  have hZeq : Z₀ = fun z => (c.kappa • freeMetricValue) (v z) := by
    funext z
    change densityValuePerturbation (baseDensityValues c (E.amplitude t) 0 (r • z)) =
      c.kappa • freeMetricValue (v z)
    rw [densityValuePerturbation_free]
    exact congrArg (fun w => c.kappa • freeMetricValue w)
      (funext fun i => congrFun (E.data t i).1 (r • z))
  have hv : ContDiff ℝ ∞ v := contDiff_pi.mpr hq
  have hQ₁ (i k : Axis) : (fun z => (baseDensityValues c (E.amplitude t) 0 z).metric i k) =
      fun z => kr i k + c.kappa * position (E.amplitude t) (tt i k) z := by
    funext z
    change (Energy.data (E.amplitude t)).metric c (Energy.potentials 0) z i k = _
    rw [Energy.metric_data]
    simp [spatialMetric]
  have hdq (k : Component) (i : Axis) (z : Space3) :
      r * partialD (position (E.amplitude t) k) i (r • z) = partialD (q t r k) i z := by
    rw [show q t r k = fun z => position (E.amplitude t) k (r • z) from
      (congrArg (fun f : Function3 => fun z => f (r • z)) (E.data t k).1).symm,
      partialD_spatialDilate ((Energy.position_smooth (E.slice t).smooth k).of_le (by simp))]
    rfl
  have e₁ (i j k : Axis) : (fun z => (D₀ z).entry (.inl (i,j,k))) =
      fun z => c.kappa * partialD (q t r (tt j k)) i z := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD (fun y => (baseDensityValues c (E.amplitude t) 0 y).metric j k) i (r • z) = _
    rw [hQ₁, ← hdq, show partialD (fun y => kr j k + c.kappa * position (E.amplitude t) (tt j k) y) i =
      partialD (fun y => c.kappa * position (E.amplitude t) (tt j k) y) i from
        funext fun y => by simp only [partialD, fderiv_const_add],
      partialD_scale]
    ring
  have e₂ (i k : Axis) : (fun z => (D₀ z).entry (.inr (.inl (i,k)))) =
      fun z => c.kappa⁻¹ * P (tt i k) z := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * (Energy.data (E.amplitude t)).momentum c (Energy.potentials 0) (r • z) i k = _
    rw [Energy.momentum_data]
    simp only [spatialMomentum, Matrix.of_apply, P, p, (E.data t (tt i k)).2,
      show (0 : Aux).1.2 = 0 from rfl, Pi.zero_apply, partialD_zero,
      Finset.sum_const_zero, add_zero, mul_zero, sub_zero, Pi.smul_apply, smul_eq_mul]
    ring
  have e₃ : (fun z => (D₀ z).entry (.inr (.inr (.inl ())))) = P sc := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * velocity (E.amplitude t) sc (r • z) = _
    rw [(E.data t sc).2]
    rfl
  have e₄ (i : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inl i))))) =
      partialD (q t r sc) i := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    exact hdq sc i z
  have e₅ (i : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inr (.inl i)))))) = 0 := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD 0 i (r • z) = 0
    rw [partialD_zero, Pi.zero_apply, mul_zero]
  have e₆ (i k : Axis) : (fun z => (D₀ z).entry (.inr (.inr (.inr (.inr (.inr (i,k))))))) = 0 := by
    funext z
    dsimp only [D₀]
    rw [entry_scaleRates]
    change r * partialD 0 i (r • z) = 0
    rw [partialD_zero, Pi.zero_apply, mul_zero]
  have hqD (i : Component) (k : Axis) : ContDiff ℝ ∞ (partialD (q t r i) k) :=
    contDiff_infty.mpr fun j => partialD_smooth (m := j) ((hq i).of_le (by simp)) k
  change ContDiff ℝ ∞ Z₀ ∧ (∀ i, ContDiff ℝ ∞ (fun y => (D₀ y).entry i)) ∧ _
  refine ⟨?_,?_,?_⟩
  · rw [hZeq]
    exact (c.kappa • freeMetricValue).contDiff.comp hv
  · rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩)
    · rw [e₁]
      exact contDiff_const.mul (hqD _ _)
    · rw [e₂]
      exact contDiff_const.mul (hP _)
    · rw [e₃]
      exact hP _
    · rw [e₄]
      exact hqD _ _
    · rw [e₅]
      exact contDiff_const
    · rw [e₆]
      exact contDiff_const
  intro w hw
  have hPow : 0 ≤ r ^ m := pow_nonneg hr.le _
  have bZ :
      r ^ m * ‖spatialDifferentialWord Z₀ w x‖ ≤ L * K := by
    rw [hZeq, show (fun z => (c.kappa • freeMetricValue) (v z)) =
      (c.kappa • freeMetricValue) ∘ v from rfl,
      spatialDifferentialWord_clm _ (fun j => hv.of_le (by simp))]
    change r^m * ‖c.kappa • freeMetricValue (spatialDifferentialWord v w x)‖ ≤ L * K
    rw [norm_smul, show v = fun y i => q t r i y from rfl,
      spatialDifferentialWord_pi (fun i j => (hq i).of_le (by simp))]
    refine (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (freeMetricValue.le_opNorm _) (norm_nonneg _)) hPow).trans ?_
    rw [← mul_assoc ‖c.kappa‖, mul_left_comm (r^m)]
    have hpi : r ^ m * ‖fun i => spatialDifferentialWord (q t r i) w x‖ ≤ K := by
      rw [← Real.norm_of_nonneg hPow, ← norm_smul]
      exact (pi_norm_le_iff_of_nonneg hK).mpr fun i => by
        rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hPow]
        exact bQ i w (by omega)
    exact mul_le_mul hL₃ hpi (by positivity) hL
  change r^m * ‖spatialDifferentialWord Z₀ w x‖ ≤ L*K ∧
    ∀ i, r^m * ‖spatialDifferentialWord (fun y => (D₀ y).entry i) w x‖ ≤ L*K
  refine ⟨bZ,?_⟩
  have bScale {f : Function3} {e : ℝ} (he : ‖e‖ ≤ L)
      (hf : r^m * ‖spatialDifferentialWord f w x‖ ≤ K) :
      r ^ m * ‖spatialDifferentialWord (fun y => e * f y) w x‖ ≤ L * K := by
    change r ^ m * ‖spatialDifferentialWord (e • f) w x‖ ≤ L * K
    rw [spatialDifferentialWord_const_smul, Pi.smul_apply, norm_smul, mul_left_comm (r^m)]
    exact mul_le_mul he hf (by positivity) hL
  have bQd (i : Component) (k : Axis) :
      r ^ m * ‖spatialDifferentialWord (partialD (q t r i) k) w x‖ ≤ K := by
    rw [spatialDifferentialWord_partialD]
    exact bQ i _ (by simpa using Nat.succ_le_succ hw)
  rintro (⟨i,j,k⟩ | ⟨i,k⟩ | ⟨⟩ | i | i | ⟨i,k⟩)
  · rw [e₁]
    exact bScale hL₁ (bQd _ _)
  · rw [e₂]
    exact bScale hL₂ (bP _ _ hw)
  · rw [e₃]
    exact (bP _ _ hw).trans (le_mul_of_one_le_left hK hL₀)
  · rw [e₄]
    exact (bQd _ _).trans (le_mul_of_one_le_left hK hL₀)
  · rw [e₅]
    simpa only [spatialDifferentialWord_zero, Pi.zero_apply, norm_zero, mul_zero] using mul_nonneg hL hK
  · rw [e₆]
    simpa only [spatialDifferentialWord_zero, Pi.zero_apply, norm_zero, mul_zero] using mul_nonneg hL hK

end QG.Scalar.Geometry.AuxiliaryPrice
