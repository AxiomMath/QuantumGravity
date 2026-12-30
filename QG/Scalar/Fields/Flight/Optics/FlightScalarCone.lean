import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceCone
import QG.Scalar.Fields.Peierls.WaitAuxiliaryLegendreSlice

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Geometry.ADM Geometry.Gauge

open private admWaveSystem_energy_on_compact_finite
  from QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceCone
open private signedCone_energy_zero
  from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryUniqueness

set_option autoImplicit false

/-- Zero scalar Cauchy data propagate to the vertex of either signed
cone when the ADM velocities on the comparison cylinder are bounded. -/
theorem flight_scalar_cone
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {φ : Function4}
    {O : Set Four} (hO : IsOpen O)
    (hh : ∀ p ∈ O, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) O)
    (hN : ContDiffOn ℝ 1 N O) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) O)
    (hNp : ∀ p ∈ O, 0 < N p) (hφ : ContDiffOn ℝ 2 φ O)
    {t L : ℝ} {y : Space3} (hL : 0 < L) :
    let K := uIcc 0 t ×ˢ Metric.closedBall y (L * (1 + |t|))
    K ⊆ O →
    (∀ p ∈ K, ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ L) →
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) O) →
    (∀ p ∈ O, IsUnit (g p).det) →
    (∀ p ∈ O, box g φ p = 0) →
    let π := scalarLegendreRate h N (fun k p => V p k) φ
    (∀ x ∈ Metric.closedBall y (L * (1 + |t|)), φ (0,x) = 0 ∧ π (0,x) = 0) →
    φ (t,y) = 0 ∧ π (t,y) = 0 := by
  intro K hKO hSpeed g hg hDet hBox π hInitial
  have hK : IsCompact K := isCompact_uIcc.prod (isCompact_closedBall _ _)
  obtain ⟨E, F, C, _, hE, hF, hEn, hEq, hFq, hBulk⟩ :=
    admWaveSystem_energy_on_compact_finite (u := fun _ : Unit => φ)
      hO hK hKO hh hB hN hV hNp (fun _ => hφ) hg hDet
      ⟨0, le_rfl, fun p hp _ => by rw [hBox p (hKO hp), abs_zero, zero_mul]⟩
  let σ : ℝ := if 0 ≤ t then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]
    split <;> simp
  have hTime : σ * |t| + 0 = t := by
    dsimp only [σ]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, one_mul, add_zero, abs_of_nonneg ht]
    · rw [ite_eq_right ht, neg_one_mul, add_zero, abs_of_nonpos (le_of_not_ge ht), neg_neg]
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) |t|) (x : Space3)
      (hx : x ∈ closedBall y (L * (1 + |t|))) : (σ * s + 0, x) ∈ K := by
    refine ⟨?_, hx⟩
    change σ * s + 0 ∈ uIcc 0 t
    dsimp only [σ]
    by_cases ht : 0 ≤ t
    · rw [ite_eq_left ht, one_mul, add_zero, uIcc_of_le ht]
      exact ⟨hs.1, (abs_of_nonneg ht) ▸ hs.2⟩
    · have ht' := le_of_not_ge ht
      rw [ite_eq_right ht, neg_one_mul, add_zero, uIcc_of_ge ht']
      exact ⟨by linarith [hs.2, abs_of_nonpos ht'], neg_nonpos.mpr hs.1⟩
  have hπ (p : Four) : π p = Real.sqrt (h p).det * admUnitNormalD N V φ p := by
    simp only [π, scalarLegendreRate, admUnitNormalD,
      show normalD (fun k p => V p k) φ p = admNormalD V φ p from rfl, div_eq_mul_inv]
    ring
  have hInit (x : Space3) (hx : x ∈ ball y (L * (1 + |t|))) : E (0,x) = 0 := by
    have hx' := ball_subset_closedBall hx
    have hp : (0,x) ∈ K := ⟨left_mem_uIcc, hx'⟩
    obtain ⟨hValue, hMomentum⟩ := hInitial x hx'
    have hPositive := hh _ (hKO hp)
    have hNormal : admUnitNormalD N V φ (0,x) = 0 := by
      rw [hπ] at hMomentum
      exact (mul_eq_zero.mp hMomentum).resolve_left (Real.sqrt_pos.mpr hPositive.det_pos).ne'
    have hSpace (k : Axis) : d4 φ k.succ (0,x) = 0 := by
      have hd := ((hφ.contDiffAt (hO.mem_nhds (hKO hp))).differentiableAt (by simp))
      rw [d4_space hd]
      have hZero : (fun z => φ (0,z)) =ᶠ[𝓝 x] (0 : Function3) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun z hz =>
          (hInitial z (ball_subset_closedBall hz)).1
      simp [partialD, hZero.fderiv_eq (𝕜 := ℝ)]
    rw [hEq _ hp]
    apply (admWaveSystemEnergy_eq_zero hPositive).mpr
    funext i
    change admScalarWaveState N V φ (0,x) = 0
    simp [admScalarWaveState, hNormal, hSpace, hValue, Pi.zero_def]
  have hz := signedCone_energy_zero (abs_nonneg t) hL hσ hE hF hEn hInit
    (fun s hs x hx => hBulk _ (hmem s hs x hx)) (fun s hs x hx n => by
      have hp := hmem s hs x hx
      simp only [hFq _ hp, hEq _ hp]
      exact ADMCompactExtension.abs_admWaveSystemFlux_le_speed (hh _ (hKO hp))
        (hNp _ (hKO hp)).le hL (V _) (hSpeed _ hp) n)
  rw [hTime] at hz
  have hFinal : (t,y) ∈ K :=
    ⟨right_mem_uIcc, mem_closedBall_self (mul_nonneg hL.le (by positivity))⟩
  rw [hEq _ hFinal] at hz
  have hState : admScalarWaveState N V φ (t,y) = 0 :=
    congrFun ((admWaveSystemEnergy_eq_zero (hh _ (hKO hFinal))).mp hz) ()
  have hValue : φ (t,y) = 0 := congrArg (fun u : ADMFirstOrderState => u.2.2) hState
  have hNormal : admUnitNormalD N V φ (t,y) = 0 := congrArg Prod.fst hState
  exact ⟨hValue, by rw [hπ, hNormal, mul_zero]⟩

end QG.Scalar.Fields
