import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryEnergy
import QG.Scalar.Fields.Slices.ADMFramedPropagation

/-! Vanishing of the subsidiary gauge field in either signed physical cone. -/

noncomputable section
open Filter Matrix Metric Set QG.ScalarModel
open scoped ContDiff InnerProductSpace Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private harmonicSource_smooth from
  QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryWave

private theorem signedCone_energy_zero {E : Function4} {F : Axis → Function4}
    {τ T L C σ : ℝ} {y : Space3} (hT : 0 ≤ T) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1)
    (hE : ContDiff ℝ 1 E) (hF : ∀ j, ContDiff ℝ 1 (F j)) (hn : ∀ p, 0 ≤ E p)
    (hinit : ∀ x ∈ ball y (L * (1 + T)), E (τ, x) = 0)
    (hbulk : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall y (L * (1 + T)),
      |d4 E 0 (σ * s + τ, x) + ∑ k, d4 (F k) k.succ (σ * s + τ, x)| ≤ C * E (σ * s + τ, x))
    (hflux : ∀ s ∈ Icc (0 : ℝ) T, ∀ x ∈ closedBall y (L * (1 + T)), ∀ n : Space3,
      |∑ k, ⟪n, axis k⟫_ℝ * F k (σ * s + τ, x)| ≤ L * ‖n‖ * E (σ * s + τ, x)) :
    E (σ * T + τ, y) = 0 := by
  let A : Four →L[ℝ] Four :=
    (σ • ContinuousLinearMap.fst ℝ ℝ Space3).prod (ContinuousLinearMap.snd ℝ ℝ Space3)
  let P (q : Four) : Four := A q + (τ, 0)
  have hP (q : Four) : P q = (σ * q.1 + τ,q.2) := by simp [P, A]
  have hPD (q : Four) : HasFDerivAt P A q := A.hasFDerivAt.add_const (τ, 0)
  have hPc : ContDiff ℝ 1 P := A.contDiff.add contDiff_const
  have hA₀ : A (unit4 0) = σ • unit4 0 := by simp [A, unit4]
  have hAx (k : Axis) : A (unit4 k.succ) = unit4 k.succ := by simp [A, unit4]
  let e := E ∘ P
  let f (k : Axis) (q : Four) := σ * F k (P q)
  have he := hE.comp hPc
  have hf (k : Axis) : ContDiff ℝ 1 (f k) := contDiff_const.mul ((hF k).comp hPc)
  have heD (q : Four) : d4 e 0 q = σ * d4 E 0 (P q) := by
    have h := ((hE.differentiable one_ne_zero (P q)).hasFDerivAt.comp q (hPD q)).fderiv
    change (fderiv ℝ (E ∘ P) q) (unit4 0) = _
    rw [h, ContinuousLinearMap.comp_apply, hA₀, map_smul]
    rfl
  have hfD (k : Axis) (q : Four) : d4 (f k) k.succ q = σ * d4 (F k) k.succ (P q) := by
    have hc := ((hF k).differentiable one_ne_zero (P q)).hasFDerivAt.comp q (hPD q)
    have hd := (hc.const_mul σ).fderiv
    change (fderiv ℝ (f k) q) (unit4 k.succ) = _
    rw [show f k = fun q => σ * (F k ∘ P) q from rfl, hd, _root_.smul_apply,
      ContinuousLinearMap.comp_apply, hAx]
    rfl
  let R : Space3 →L[ℝ] Space3 := L⁻¹ • ContinuousLinearMap.id ℝ Space3
  have hR (v : Space3) : ‖R v‖ = L⁻¹ * ‖v‖ := by
    simp only [R, _root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL)]
  have hm {t : ℝ} (ht : 0 ≤ t) {x : Space3}
      (hx : ‖waveEllipsoidOffset R 0 y T (t,x)‖ < 1 + (T - t)) :
      x ∈ closedBall y (L * (1 + T)) := by
    simp only [waveEllipsoidOffset, smul_zero, add_zero, hR] at hx
    rw [mem_closedBall, dist_eq_norm]
    exact ((inv_mul_lt_iff₀ hL).mp hx).le.trans (mul_le_mul_of_nonneg_left (by linarith) hL.le)
  have hsign (a : ℝ) : σ * a ≤ |a| := by
    rcases hσ with hσ | hσ
    · simpa [hσ] using le_abs_self a
    · simpa [hσ] using neg_le_abs a
  have hz := wave_energy_vanishes_in_ellipsoid R (0 : Space3) y
    (C := C) (δ := 1) (κ := L⁻¹) hT (by norm_num) (inv_pos.mpr hL)
    (fun v => (hR v).ge) he hf (fun _ _ _ => hn _) (fun x hx => by
      have hx' : x ∈ ball y (L * (1 + T)) := by
        simp only [waveEllipsoidOffset, smul_zero, add_zero, hR, sub_zero] at hx
        rw [mem_ball, dist_eq_norm]
        exact (inv_mul_lt_iff₀ hL).mp hx
      have h0 := hinit x hx'
      simpa [e, hP] using h0)
    (fun s hs x hx => by
      have hx' := hm hs.1 hx
      have hEq (k : Axis) :
          partialD (fun z => f k (s,z)) k x = d4 (f k) k.succ (s,x) :=
        (ADM.d4_space ((hf k).differentiable one_ne_zero (s,x)) k).symm
      simp only [hEq, heD, hfD, ← Finset.mul_sum, ← mul_add, e, Function.comp_apply, hP]
      exact (hsign _).trans (hbulk s (Ico_subset_Icc_self hs) x hx'))
    (fun s hs x hx => by
      let z := waveEllipsoidOffset R 0 y T (s,x)
      have hx' := hm hs.1 hx
      have hFlux := hflux s (Ico_subset_Icc_self hs) x hx' z
      simp only [map_zero, inner_zero_right, zero_mul, zero_sub]
      have hsum : (∑ k, ⟪z, R (axis k)⟫_ℝ * f k (s,x)) =
          L⁻¹ * (σ * ∑ k, ⟪z, axis k⟫_ℝ * F k (σ * s + τ,x)) := by
        simp only [R, _root_.smul_apply, ContinuousLinearMap.id_apply, real_inner_smul_right, f, hP,
          Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [show waveEllipsoidOffset R 0 y T (s,x) = z from rfl, hsum, ← mul_neg]
      apply (inv_mul_le_iff₀ hL).mpr
      rw [← neg_mul, ← mul_assoc]
      have hFsign (a : ℝ) : -σ * a ≤ |a| := by
        rcases hσ with hσ | hσ
        · simpa [hσ] using neg_le_abs a
        · simpa [hσ] using le_abs_self a
      exact (hFsign _).trans (by simpa [e, hP, mul_assoc] using hFlux))
    T ⟨hT, le_rfl⟩ y (by simp [waveEllipsoidOffset])
  simpa [e, hP] using hz

/-- Zero harmonic Cauchy data propagate to the vertex of either signed cone
of a smooth reduced solution. All speeds refer to the actual ADM metric. -/
theorem ReducedEinsteinScalar.waveGauge_at_signedCone
    {c : Constants} {h : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ}
    {φ : Function4} {S : Set Four} (hS : IsOpen S)
    (hh : ∀ p ∈ S, (h p).PosDef)
    (hB : ∀ i j, ContDiffOn ℝ ∞ (fun p => (h p)⁻¹ i j) S)
    (hN : ContDiffOn ℝ ∞ N S) (hV : ∀ j, ContDiffOn ℝ ∞ (fun p => V p j) S)
    (hNp : ∀ p ∈ S, 0 < N p) (hφ : ContDiffOn ℝ ∞ φ S)
    {τ T L σ : ℝ} {y : Space3} (hT : 0 ≤ T) (hL : 0 < L) (hσ : σ = 1 ∨ σ = -1) :
    let K : Set Four := Icc (min τ (σ * T + τ)) (max τ (σ * T + τ)) ×ˢ
      closedBall y (L * (1 + T))
    K ⊆ S →
    (∀ p ∈ K, ∀ v : Space3, (fun j => v j) ∈ admVelocities (h p) (N p) (V p) → ‖v‖ ≤ L) →
    let g : Metric4 := fun p => assemble (h p) (N p) (V p)
    (∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) S) →
    (∀ p ∈ S, (g p).IsSymm) → (∀ p ∈ S, IsUnit (g p).det) →
    (∀ p ∈ S, ReducedEinsteinScalar c g φ p) →
    (∀ x ∈ closedBall y (L * (1 + T)), waveGauge g (τ,x)) →
    (∀ x ∈ closedBall y (L * (1 + T)), ∀ i, d4 (harmonicSource g i) 0 (τ,x) = 0) →
    waveGauge g (σ * T + τ, y) := by
  intro K hKS hSpeed g hg hs hu hReduced hGauge hTime
  have hK : IsCompact K := isCompact_Icc.prod (isCompact_closedBall _ _)
  let U (p : Four) (i : Index) := admScalarWaveState N V (harmonicSource g i) p
  obtain ⟨E, F, C, _, hE, hF, hEn, hEq, hFq, hBulk⟩ :=
    ReducedEinsteinScalar.subsidiary_energy_on_compact hS hK hKS hh hB hN hV hNp hφ hg hs hu hReduced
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
      have hd := ((harmonicSource_smooth hS hg hu i).contDiffAt
        (hS.mem_nhds (hKS (hmem₀ x hx')))).differentiableAt (by simp)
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
