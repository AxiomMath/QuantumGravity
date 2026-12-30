import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteEnergy
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryUniqueness

/-! Signed-cone gauge propagation for a classical reduced Einstein–scalar solution. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private signedCone_energy_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryUniqueness

/-- Zero harmonic Cauchy data propagate to the vertex of either signed cone
of a classical reduced solution. All speeds refer to the actual ADM metric. -/
theorem ReducedEinsteinScalar.waveGauge_at_signedCone_of_contDiffOn_three
    {c : Constants} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {φ : Function4} {S : Set Four} (hS : IsOpen S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ 1 N S) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hφ : ContDiffOn ℝ 2 φ S)
    {τ T L σ : ℝ} {y : Space3} (hT : 0 ≤ T) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) :
    let K : Set Four := Icc (min τ (σ * T + τ)) (max τ (σ * T + τ)) ×ˢ
      closedBall y (L * (1 + T))
    K ⊆ S →
    (∀ p ∈ K, ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ L) →
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S) →
    (∀ p ∈ S, (g p).IsSymm) → (∀ p ∈ S, IsUnit (g p).det) →
    (∀ p ∈ S, ReducedEinsteinScalar c g φ p) →
    (∀ x ∈ closedBall y (L * (1 + T)), waveGauge g (τ,x)) →
    (∀ x ∈ closedBall y (L * (1 + T)), ∀ i, d4 (harmonicSource g i) 0 (τ,x) = 0) →
    waveGauge g (σ * T + τ, y) := by
  intro K hKS hSpeed g hg hs hu hReduced hGauge hTime
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let U (p : Four) (i : Index) := admScalarWaveState N V (harmonicSource g i) p
  obtain ⟨E, F, C, _, hE, hF, hEn, hEq, hFq, hBulk⟩ :=
    ReducedEinsteinScalar.subsidiary_energy_on_compact_finite hS hK hKS hh hB hN hV hNp hφ hg hs hu hReduced
  have hmem (s : ℝ) (hs : s ∈ Icc (0 : ℝ) T) (x : Space3)
      (hx : x ∈ closedBall y (L * (1 + T))) : (σ * s + τ, x) ∈ K := by
    refine ⟨?_, hx⟩
    rcases hσ with hσ | hσ
    · rw [hσ, one_mul, one_mul, min_eq_left (by linarith), max_eq_right (by linarith)]
      exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    · rw [hσ, neg_one_mul, neg_one_mul, min_eq_right (by linarith), max_eq_left (by linarith)]
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have hmem₀ (x : Space3) (hx : x ∈ closedBall y (L * (1 + T))) : (τ,x) ∈ K := by
    simpa only [mul_zero, zero_add] using hmem 0 ⟨le_rfl,hT⟩ x hx
  have hRadius : 0 < L * (1 + T) := mul_pos hL (by linarith)
  have hFinal := hmem T ⟨hT,le_rfl⟩ y (mem_closedBall_self hRadius.le)
  have hval (x : Space3) (hx : x ∈ closedBall y (L * (1 + T))) (i : Index) :
      harmonicSource g i (τ,x) = 0 := by
    have h' : ∀ j, contractedConnection g j (τ,x) = 0 := hGauge x hx
    rw [harmonicSource_eq_lowered (hu _ (hKS (hmem₀ x hx)))
      (Filter.mem_of_superset (hS.mem_nhds (hKS (hmem₀ x hx))) fun p hp => hs p hp)]
    simp only [h', mul_zero, Finset.sum_const_zero]
  have hInit (x : Space3) (hx : x ∈ ball y (L * (1 + T))) : E (τ,x) = 0 := by
    have hx' := ball_subset_closedBall hx
    rw [hEq _ (hmem₀ x hx')]
    apply (admWaveSystemEnergy_eq_zero (hh _ (hKS (hmem₀ x hx')))).mpr
    have hsp (i : Index) (k : Axis) : d4 (harmonicSource g i) k.succ (τ,x) = 0 := by
      have hd := ((harmonicSource_contDiffOn_two hS hg hu i).contDiffAt
        (hS.mem_nhds (hKS (hmem₀ x hx')))).differentiableAt (by norm_num)
      rw [ADM.d4_space hd]
      have hzero : (fun z => harmonicSource g i (τ,z)) =ᶠ[𝓝 x] (0 : Function3) :=
        Filter.mem_of_superset (isOpen_ball.mem_nhds hx) fun z hz => hval z (ball_subset_closedBall hz) i
      simp [partialD, hzero.fderiv_eq (𝕜 := ℝ)]
    funext i
    change U (τ,x) i = 0
    simp [U, admScalarWaveState, admUnitNormalD, admNormalD, hsp, hval x hx' i,
      hTime x hx' i, Pi.zero_def]
  have hz := signedCone_energy_zero hT hL hσ hE hF hEn hInit
    (fun s hs x hx => hBulk _ (hmem s hs x hx)) (fun s hs x hx n => by
      have hp := hmem s hs x hx
      simp only [hFq _ hp, hEq _ hp]
      exact ADMCompactExtension.abs_admWaveSystemFlux_le_speed (hh _ (hKS hp)) (hNp _ (hKS hp)).le hL
        (V _) (hSpeed _ hp) n)
  rw [hEq _ hFinal] at hz
  have hZ := (admWaveSystemEnergy_eq_zero (hh _ (hKS hFinal))).mp hz
  let p : Four := (σ * T + τ,y)
  have hZ' (i : Index) : harmonicSource g i p = 0 :=
    congrArg (fun W : Index → ADMFirstOrderState => (W i).2.2) hZ
  have hl : g p *ᵥ (fun i => contractedConnection g i p) = 0 := by
    funext i
    exact (harmonicSource_eq_lowered (hu _ (hKS hFinal))
      (Filter.mem_of_superset (hS.mem_nhds (hKS hFinal)) fun q hq => hs q hq) i).symm.trans (hZ' i)
  have he := congrArg (fun v : Form4 => (g p)⁻¹ *ᵥ v) hl
  rw [mulVec_mulVec, nonsing_inv_mul _ (hu _ (hKS hFinal)), one_mulVec, mulVec_zero] at he
  exact fun i => congrFun he i

end QG.Scalar.Geometry.Gauge
