import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryForce
import QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness
import QG.Scalar.Geometry.Spacetime.HarmonicStateNorm
import QG.Scalar.Fields.Peierls.WaitGaugeFramedCoupling

/-! Compact energy bounds for the subsidiary equation on physical ADM coefficients. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private harmonicSource_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave
open private linearMap_apply_sum_coordinates from QG.Scalar.Fields.Peierls.WaitGaugeFramedCoupling
open private stateDeriv_eq_fderiv state_smooth state_germ lower_norm_on_compact from
  QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness

private theorem subsidiaryForce_bound_on_compact {c : Constants} {g : Metric4} {φ : Function4}
    {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun q => g q i j) S)
    (hu : ∀ q ∈ S, IsUnit (g q).det) (hφ : ContDiffOn ℝ ∞ φ S) :
    ∃ M ≥ 0, ∀ p ∈ K, ∀ k z, |subsidiaryForce c g φ p k z| ≤ M * ‖z‖ := by
  classical
  let W (p : Four) (k : Index) (j : Index × Option Index) :=
    subsidiaryForce c g φ p k (Pi.single j 1)
  have hW : ContinuousOn W S := continuousOn_pi.mpr fun k => continuousOn_pi.mpr fun j =>
    (subsidiaryForce_smooth hS hg hu hφ c (z := fun _ => Pi.single j 1)
      (fun _ => contDiffOn_const) k).continuousOn
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn (hW.mono hKS)
  let m := max 0 M
  have hm : 0 ≤ m := le_max_left ..
  have hw (p : Four) (hp : p ∈ K) (k : Index) (j : Index × Option Index) :
      |W p k j| ≤ m := by
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm (W p k) j |>.trans (norm_le_pi_norm (W p) k)).trans
      ((hM p hp).trans (le_max_right ..))
  refine ⟨Fintype.card (Index × Option Index) * m, by positivity, fun p hp k z => ?_⟩
  rw [linearMap_apply_sum_coordinates]
  calc
    _ ≤ ∑ j, |W p k j * z j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Index × Option Index, m * ‖z‖ := Finset.sum_le_sum fun j _ => by
      rw [abs_mul, ← Real.norm_eq_abs (z j)]
      exact mul_le_mul (hw p hp k j) (norm_le_pi_norm z j) (norm_nonneg _) hm
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private theorem coordinateJet_bound {N : Function4} {V : Four → Axis → ℝ}
    (u : Index → Function4) {p : Four} (hN : N p ≠ 0) :
    ‖gaugeCoordinateJet u p‖ ≤ admJetFactor (N p) (V p) *
      ‖fun i => admScalarWaveState N V (u i) p‖ := by
  have hA := admJetFactor_ge_one (N p) (V p)
  apply (pi_norm_le_iff_of_nonneg (mul_nonneg (by linarith) (norm_nonneg _))).mpr
  rintro ⟨i, _ | j⟩
  · change ‖(admScalarWaveState N V (u i) p).2.2‖ ≤ _
    exact (((norm_snd_le _).trans (norm_snd_le _)).trans
      (norm_le_pi_norm (fun i => admScalarWaveState N V (u i) p) i)).trans
      (le_mul_of_one_le_left (norm_nonneg _) hA)
  · rw [Real.norm_eq_abs]
    exact (adm_wave_state_first_jet (V := V) (u i) hN j).trans
      (mul_le_mul_of_nonneg_left (norm_le_pi_norm (fun i => admScalarWaveState N V (u i) p) i)
        (by linarith))

/-- On every compact part of the solved ADM region, the subsidiary energy has
a homogeneous bulk bound. The smooth global representatives agree with the
actual energy and flux on the compact set. -/
theorem ReducedEinsteinScalar.subsidiary_energy_on_compact
    {c : Constants} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {φ : Function4} {S K : Set Four} (hS : IsOpen S) (hK : IsCompact K) (hKS : K ⊆ S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p)
    (hφ : ContDiffOn ℝ ∞ φ S) :
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S) →
    (∀ p ∈ S, (g p).IsSymm) → (∀ p ∈ S, IsUnit (g p).det) →
    (∀ p ∈ S, ReducedEinsteinScalar c g φ p) →
    let U (p : Four) (i : Index) := admScalarWaveState N V (harmonicSource g i) p
    ∃ E : Function4, ∃ F : Axis → Function4, ∃ C ≥ 0,
      ContDiff ℝ 1 E ∧ (∀ k, ContDiff ℝ 1 (F k)) ∧ (∀ p, 0 ≤ E p) ∧
      (∀ p ∈ K, E p = admWaveSystemEnergy (h p) (U p)) ∧
      (∀ p ∈ K, ∀ k, F k p = admWaveSystemFlux (h p) (N p) (V p) (U p) k) ∧
      (∀ p ∈ K, |d4 E 0 p + ∑ k, d4 (F k) k.succ p| ≤ C * E p) := by
  intro g hg hs hu hReduced U
  let u := harmonicSource g
  have hUs := harmonicSource_smooth hS hg hu
  obtain ⟨A, _⟩ := exists_admCompactExtension hS hK hKS hB hN hV
    (fun p hp => (hh p hp).inv) hNp
  have hex (k : Index) := exists_admCompactScalarSource hS hK hKS (hUs k)
  choose f hf _ _ hfu using hex
  let H : Four → Mat3 := fun p => (A.inverseSpatial p)⁻¹
  let Z (p : Four) (k : Index) := admScalarWaveState A.lapse A.shift (f k) p
  have hH (p : Four) : (H p).PosDef := (A.inverseSpatial_pos p).inv
  have hHi (i j : Axis) : ContDiff ℝ 1 (fun p => (H p)⁻¹ i j) := by
    have hEq (p : Four) : (H p)⁻¹ = A.inverseSpatial p := Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (A.inverseSpatial_pos p).isUnit)
    simp_rw [hEq]
    exact (A.inverseSpatial_smooth i j).of_le (by simp)
  have hZ (k : Index) : ContDiff ℝ 1 (fun p => Z p k) :=
    (state_smooth A.lapse_smooth A.shift_smooth (fun p => (A.lapse_pos p).ne') (hf k)).of_le (by simp)
  obtain ⟨B, hB₀, hBn⟩ := lower_norm_on_compact hK A
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn A.lapse_smooth.continuous.continuousOn
  obtain ⟨J, hJ, hFn⟩ := subsidiaryForce_bound_on_compact hS hK hKS hg hu hφ (c := c)
  have hD : ContinuousOn (fun p => admJetFactor (N p) (V p)) S := by
    unfold admJetFactor
    exact continuousOn_const.add (hN.continuousOn.abs.add
      (continuousOn_finsetSum _ fun j _ => (hV j).continuousOn.abs))
  obtain ⟨D, hDn⟩ := hK.exists_bound_of_continuousOn (hD.mono hKS)
  have hNear (p : Four) (hp : p ∈ K) : H =ᶠ[𝓝 p] h := by
    filter_upwards [(A.near p hp).1, hS.mem_nhds (hKS hp)] with q hq hqS
    change (A.inverseSpatial q)⁻¹ = h q
    rw [hq, Matrix.nonsing_inv_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp (hh q hqS).isUnit)]
  have hZeq (p : Four) (hp : p ∈ K) : Z p = U p := funext fun k =>
    (state_germ (A.near p hp).2.1 (A.near p hp).2.2 (hfu k p hp)).eq_of_nhds
  have hbox (p : Four) (hp : p ∈ K) (k : Index) :
      |box A.metric (f k) p| ≤ J * |D| * ‖Z p‖ := by
    have hGerm : A.metric =ᶠ[𝓝 p] g := by
      filter_upwards [hNear p hp, (A.near p hp).2.1, (A.near p hp).2.2] with q hHq hNq hVq
      change assemble (H q) (A.lapse q) (A.shift q) = _
      rw [hHq, hNq, hVq]
    have hd : admJetFactor (N p) (V p) ≤ |D| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hDn p hp).trans (le_abs_self D))
    rw [box_eq_of_germ hGerm (hfu k p hp), hZeq p hp,
      ReducedEinsteinScalar.subsidiaryWave_firstJet hS hg hs hu hφ hReduced (hKS hp) k]
    refine (hFn p hp k _).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ((coordinateJet_bound u ((hNp p (hKS hp)).ne')).trans
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))) hJ
  let L := B + |M| * (J * |D|)
  have hL : 0 ≤ L := add_nonneg hB₀ (mul_nonneg (abs_nonneg _) (mul_nonneg hJ (abs_nonneg _)))
  have hP (p : Four) (hp : p ∈ K) (k : Index) :
      ‖fderiv ℝ (fun q => Z q k) p (unit4 0) + ∑ i : Axis, admWaveSymbol (H p)
        (A.lapse p) (A.shift p) (fun j => axis i j) (fderiv ℝ (fun q => Z q k) p (unit4 i.succ))‖ ≤
        L * ‖Z p‖ := by
    simp_rw [← stateDeriv_eq_fderiv ((hZ k).differentiable one_ne_zero p)]
    rw [admScalarWaveState_equation_lower hH
      (fun j => (A.shift_smooth j).of_le (by simp)) (A.lapse_smooth.of_le (by simp))
      A.lapse_pos ((hf k).of_le (by simp))]
    change ‖admScalarLower A.metric A.lapse A.shift p (Z p k) +
      admScalarForcing (A.lapse p) (box A.metric (f k) p)‖ ≤ _
    have hLower : ‖admScalarLower A.metric A.lapse A.shift p (Z p k)‖ ≤ B * ‖Z p‖ :=
      (hBn p hp _).trans (mul_le_mul_of_nonneg_left (norm_le_pi_norm (Z p) k) hB₀)
    have hForce : ‖admScalarForcing (A.lapse p) (box A.metric (f k) p)‖ ≤
        |M| * (J * |D|) * ‖Z p‖ := by
      simp only [admScalarForcing, Prod.norm_def, norm_zero, max_self]
      rw [max_eq_left (norm_nonneg _), norm_mul, norm_neg, Real.norm_eq_abs, Real.norm_eq_abs]
      rw [mul_assoc]
      have hMp : |A.lapse p| ≤ |M| := by
        simpa only [← Real.norm_eq_abs] using ((hM p hp).trans (le_abs_self M))
      exact mul_le_mul hMp (hbox p hp k) (abs_nonneg _) (abs_nonneg _)
    exact (norm_add_le _ _).trans ((add_le_add hLower hForce).trans_eq (by dsimp [L]; ring))
  obtain ⟨C, hC, hbulk⟩ := admWaveSystem_bulk_on_compact isOpen_univ hK (subset_univ _)
    (fun p _ => hH p) (fun i j => (hHi i j).contDiffOn) (A.lapse_smooth.of_le (by simp)).contDiffOn
    (fun j => ((A.shift_smooth j).of_le (by simp)).contDiffOn)
    (fun i => ((hZ i).differentiable one_ne_zero).differentiableOn) hL hP
  obtain ⟨hE,hF⟩ := admWaveSystem_energy_flux_smooth (U := Z) (O := univ)
    (fun i j => (hHi i j).contDiffOn) (A.lapse_smooth.of_le (by simp)).contDiffOn
    (fun j => ((A.shift_smooth j).of_le (by simp)).contDiffOn) (fun i => (hZ i).contDiffOn)
  refine ⟨_, _, C, hC, contDiffOn_univ.mp hE, fun k => contDiffOn_univ.mp (hF k),
    fun p => admWaveSystemEnergy_nonneg (hH p) _, ?_, ?_, hbulk⟩
  · intro p hp
    rw [(hNear p hp).eq_of_nhds, hZeq p hp]
  · intro p hp k
    rw [(hNear p hp).eq_of_nhds, (A.near p hp).2.1.eq_of_nhds,
      (A.near p hp).2.2.eq_of_nhds, hZeq p hp]

end QG.Scalar.Geometry.Gauge
