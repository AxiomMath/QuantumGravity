import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxReducedDifferenceForce
import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteUniqueness

/-! Uniqueness of two classical reduced solutions on a common signed physical cone. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private state_contDiffOn_one lower_norm_on_compact_finite contDiff_cutoff_mul equation_lower_on_compact from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteEnergy
open private stateDeriv_eq_fderiv from QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness
open private d4_eventuallyEq_of_germ from QG.Scalar.Geometry.Spacetime.HarmonicScalarCauchy
open private signedCone_energy_zero from QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryUniqueness

private theorem admWaveSystem_energy_on_compact_finite {ι : Type*} [Fintype ι]
    {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {u : ι → Function4}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ 1 N S) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hu : ∀ i, ContDiffOn ℝ 2 (u i) S) :
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S) →
    (∀ p ∈ S, IsUnit (g p).det) →
    let U (p : Four) (i : ι) := admScalarWaveState N V (u i) p
    (∃ J ≥ 0, ∀ p ∈ K, ∀ i, |box g (u i) p| ≤ J * ‖U p‖) →
    ∃ E : Function4, ∃ F : Axis → Function4, ∃ C ≥ 0,
      ContDiff ℝ 1 E ∧ (∀ k, ContDiff ℝ 1 (F k)) ∧ (∀ p, 0 ≤ E p) ∧
      (∀ p ∈ K, E p = admWaveSystemEnergy (h p) (U p)) ∧
      (∀ p ∈ K, ∀ k, F k p = admWaveSystemFlux (h p) (N p) (V p) (U p) k) ∧
      (∀ p ∈ K, |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p) := by
  intro g hg hd U hBox
  obtain ⟨J,hJ,hBox⟩ := hBox
  have hNz p hp := (hNp p hp).ne'
  have hZ (i : ι) : ContDiffOn ℝ 1 (fun p => U p i) S := state_contDiffOn_one hS hN hV hNz (hu i)
  obtain ⟨B,hB₀,hLower⟩ := lower_norm_on_compact_finite hS hK hKS hg
    (fun p hp => (hd p hp).ne_zero) hN hNz hV
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hN.continuousOn.mono hKS)
  let L := B + |M| * J
  have hL : 0 ≤ L := add_nonneg hB₀ (mul_nonneg (abs_nonneg _) hJ)
  have hP (p : Four) (hp : p ∈ K) (i : ι) :
      ‖fderiv ℝ (fun q => U q i) p (unit4 0) + ∑ k : Axis, admWaveSymbol (h p)
        (N p) (V p) (fun j => axis k j) (fderiv ℝ (fun q => U q i) p (unit4 k.succ))‖ ≤ L * ‖U p‖ := by
    have hi := ((hZ i).contDiffAt (hS.mem_nhds (hKS hp))).differentiableAt one_ne_zero
    simp_rw [← stateDeriv_eq_fderiv hi]
    rw [equation_lower_on_compact hS hK hKS hh hN hV hNp (hu i) hp]
    change ‖admScalarLower g N V p (U p i) + admScalarForcing (N p) (box g (u i) p)‖ ≤ _
    have hBnd : ‖admScalarLower g N V p (U p i)‖ ≤ B * ‖U p‖ :=
      (hLower p hp _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (U p) i) hB₀)
    have hForce : ‖admScalarForcing (N p) (box g (u i) p)‖ ≤ |M| * J * ‖U p‖ := by
      simp only [admScalarForcing, Prod.norm_def, norm_zero, max_self]
      rw [max_eq_left (norm_nonneg _), norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc]
      have hMp : |N p| ≤ |M| := by simpa only [← Real.norm_eq_abs] using ((hM p hp).trans (le_abs_self M))
      exact mul_le_mul hMp (hBox p hp i) (abs_nonneg _) (abs_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hBnd hForce).trans_eq (by dsimp [L]; ring))
  obtain ⟨C,hC,hbulk⟩ := admWaveSystem_bulk_on_compact hS hK hKS hh hB hN hV
    (fun i => (hZ i).differentiableOn one_ne_zero) hL hP
  obtain ⟨hE,hF⟩ := admWaveSystem_energy_flux_smooth (U := U) hB hN hV hZ
  obtain ⟨χ,hχ,_,hχS,hχRange,hχOne⟩ := exists_admNeighborhoodCutoff hS hK hKS
  let e (p : Four) := admWaveSystemEnergy (h p) (U p)
  let f (k : Axis) (p : Four) := admWaveSystemFlux (h p) (N p) (V p) (U p) k
  let E (p : Four) := χ p * e p
  let F (k : Axis) (p : Four) := χ p * f k p
  have hEg (p : Four) (hp : p ∈ K) : E =ᶠ[𝓝 p] e := (hχOne p hp).mono fun q hq => by simp [E,hq]
  have hFg (p : Four) (hp : p ∈ K) (k : Axis) : F k =ᶠ[𝓝 p] f k :=
    (hχOne p hp).mono fun q hq => by simp [F,hq]
  refine ⟨E,F,C,hC,contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS hE,
    fun k => contDiff_cutoff_mul hS (hχ.of_le (by simp)) hχS (hF k), ?_,
    fun p hp => (hEg p hp).eq_of_nhds, fun p hp k => (hFg p hp k).eq_of_nhds, ?_⟩
  · intro p
    by_cases hp : p ∈ S
    · exact mul_nonneg (hχRange (mem_range_self p)).1 (admWaveSystemEnergy_nonneg (hh p hp) _)
    · have he := image_eq_zero_of_notMem_tsupport (show p ∉ tsupport χ from fun hp' => hp (hχS hp'))
      simp [E,he]
  · intro p hp
    rw [(hEg p hp).eq_of_nhds, (d4_eventuallyEq_of_germ (hEg p hp) 0).eq_of_nhds]
    simp_rw [(d4_eventuallyEq_of_germ (hFg p hp _) _).eq_of_nhds]
    exact hbulk p hp

/-- Two reduced developments with identical Cauchy first jets agree at
the vertex of either signed cone. The first metric's actual ADM speeds
bound propagation of the difference; both metrics are nonsingular. -/
theorem ReducedEinsteinScalar.eq_at_signedCone_of_firstJet
    {c : Constants} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {k : Metric4} {φ ψ : Function4} {S : Set Four} (hS : IsOpen S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ 1 (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ 1 N S) (hV : ∀ j, ContDiffOn ℝ 1 (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hφ : ContDiffOn ℝ 3 φ S) (hψ : ContDiffOn ℝ 3 ψ S)
    {τ T L σ : ℝ} {y : Space3} (hT : 0 ≤ T) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) :
    let K : Set Four := Icc (min τ (σ * T + τ)) (max τ (σ * T + τ)) ×ˢ closedBall y (L * (1 + T))
    K ⊆ S →
    (∀ p ∈ K, ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ L) →
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) S) →
    (∀ i j, ContDiffOn ℝ 3 (fun p => k p i j) S) →
    (∀ p ∈ S, IsUnit (g p).det) → (∀ p ∈ S, IsUnit (k p).det) →
    (∀ p ∈ S, ReducedEinsteinScalar c g φ p) → (∀ p ∈ S, ReducedEinsteinScalar c k ψ p) →
    (∀ x ∈ closedBall y (L * (1 + T)), g (τ,x) = k (τ,x) ∧ φ (τ,x) = ψ (τ,x) ∧
      (∀ a, matrixD g a (τ,x) = matrixD k a (τ,x)) ∧ (∀ a, d4 φ a (τ,x) = d4 ψ a (τ,x))) →
    g (σ * T + τ,y) = k (σ * T + τ,y) ∧ φ (σ * T + τ,y) = ψ (σ * T + τ,y) := by
  intro K hKS hSpeed g hg hk hgu hku hReduced hReduced' hInitial
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let u := harmonicDifferenceField g k φ ψ
  let U := harmonicDifferenceState N V g k φ ψ
  have hu (i : HarmonicFieldIndex) : ContDiffOn ℝ 2 (u i) S := by
    cases i with
    | none => exact (hφ.sub hψ).of_le (by norm_num)
    | some ij => exact ((hg ij.1 ij.2).sub (hk ij.1 ij.2)).of_le (by norm_num)
  obtain ⟨E,F,C,_,hE,hF,hEn,hEq,hFq,hBulk⟩ :=
    admWaveSystem_energy_on_compact_finite hS hK hKS hh hB hN hV hNp hu hg hgu
      (ReducedEinsteinScalar.difference_box_bound_on_compact hS hK hKS hg hk hφ hψ hgu hku
        hReduced hReduced' hN.continuousOn (fun j => (hV j).continuousOn) hNp)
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
  have hInit (x : Space3) (hx : x ∈ ball y (L * (1 + T))) : E (τ,x) = 0 := by
    have hx' := ball_subset_closedBall hx
    have hp := hKS (hmem₀ x hx')
    have hn := hS.mem_nhds hp
    obtain ⟨hg₀,hφ₀,hg₁,hφ₁⟩ := hInitial x hx'
    rw [hEq _ (hmem₀ x hx')]
    apply (admWaveSystemEnergy_eq_zero (hh _ hp)).mpr
    have hval (i : HarmonicFieldIndex) : u i (τ,x) = 0 := by
      cases i with
      | none => exact sub_eq_zero.mpr hφ₀
      | some ij => exact sub_eq_zero.mpr (congrArg (fun M : Tensor => M ij.1 ij.2) hg₀)
    have hd (i : HarmonicFieldIndex) (a : Index) : d4 (u i) a (τ,x) = 0 := by
      cases i with
      | none =>
        simpa only [u,harmonicDifferenceField,d4,fderiv_sub ((hφ.contDiffAt hn).differentiableAt (by norm_num))
          ((hψ.contDiffAt hn).differentiableAt (by norm_num)),_root_.sub_apply,sub_eq_zero] using hφ₁ a
      | some ij =>
        have he := congrArg (fun M : Tensor => M ij.1 ij.2) (hg₁ a)
        simpa only [u,harmonicDifferenceField,matrixD_apply,d4,fderiv_sub
          (((hg ij.1 ij.2).contDiffAt hn).differentiableAt (by norm_num))
          (((hk ij.1 ij.2).contDiffAt hn).differentiableAt (by norm_num)),_root_.sub_apply,sub_eq_zero] using he
    funext i
    change admScalarWaveState N V (u i) (τ,x) = 0
    simp [admScalarWaveState,admUnitNormalD,admNormalD,hd,hval,Pi.zero_def]
  have hz := signedCone_energy_zero hT hL hσ hE hF hEn hInit
    (fun s hs x hx => hBulk _ (hmem s hs x hx)) (fun s hs x hx n => by
      have hp := hmem s hs x hx
      simp only [hFq _ hp,hEq _ hp]
      exact ADMCompactExtension.abs_admWaveSystemFlux_le_speed (hh _ (hKS hp)) (hNp _ (hKS hp)).le hL
        (V _) (hSpeed _ hp) n)
  rw [hEq _ hFinal] at hz
  have hZ := (admWaveSystemEnergy_eq_zero (hh _ (hKS hFinal))).mp hz
  have hval (i : HarmonicFieldIndex) : u i (σ * T + τ,y) = 0 :=
    congrArg (fun W : HarmonicFieldIndex → ADMFirstOrderState => (W i).2.2) hZ
  refine ⟨?_,sub_eq_zero.mp (hval none)⟩
  ext i j
  exact sub_eq_zero.mp (hval (some (i,j)))

end QG.Scalar.Geometry.Gauge
