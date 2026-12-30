import QG.Scalar.Geometry.Spacetime.HarmonicADM
import QG.Scalar.Geometry.Spacetime.HarmonicStateNorm
import QG.Scalar.Geometry.Spacetime.ADMScalarLocalUniqueness

/-! Local Cauchy uniqueness for the harmonic Einstein–scalar equations. -/

noncomputable section

open Filter Matrix Metric Set
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry
open ScalarModel Fields Gauge

/-- Smooth fields and the reduced equations on one common chart. -/
structure HarmonicSolutionOn (c : Constants) (g : Metric4) (φ : Function4) (O : Set Four) : Prop where
  metric_smooth : ContDiffOn ℝ ∞ g O
  scalar_smooth : ContDiffOn ℝ ∞ φ O
  symmetric : ∀ p ∈ O, (g p).IsSymm
  invertible : ∀ p ∈ O, IsUnit (g p).det
  harmonic : ∀ p ∈ O, ∀ a, contractedConnection g a p = 0
  metric_equation : ∀ p ∈ O, ∀ i j, metricWaveTerm g i j p = harmonicMetricSource c g φ i j p
  scalar_equation : ∀ p ∈ O, wavePrincipalPart (g p)⁻¹ φ p = 0

private theorem box_eq_principal_at {g : Metric4} {p : Four}
    (hg : ∀ a, contractedConnection g a p = 0) (u : Function4) :
    box g u p = wavePrincipalPart (g p)⁻¹ u p := by
  unfold box wavePrincipalPart contract secondDerivative
  simp only [Matrix.of_apply, mul_sub, Finset.sum_sub_distrib]
  have he : (∑ i, ∑ j, (g p)⁻¹ i j * (∑ a, connection g p a i j * d4 u a p)) =
      ∑ a, contractedConnection g a p * d4 u a p := by
    simp only [contractedConnection, Finset.mul_sum, Finset.sum_mul, mul_assoc]
    calc
      _ = ∑ i : Index, ∑ a : Index, ∑ j : Index,
          (g p)⁻¹ i j * (connection g p a i j * d4 u a p) :=
        Finset.sum_congr rfl fun i _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  rw [he]
  simp [hg]

private theorem metric_entries_on {g : Metric4} {O : Set Four} {n : WithTop ℕ∞}
    (hO : IsOpen O) (hg : ContDiffOn ℝ n g O) (i j : Index) :
    ContDiffOn ℝ n (fun p => g p i j) O := by
  intro p hp
  exact ((ADM.contDiffAt_metric_iff.mp (hg.contDiffAt (hO.mem_nhds hp))) i j).contDiffWithinAt

private theorem continuousOn_tensor_entries {g : Metric4} {O : Set Four} (hO : IsOpen O)
    (hg : ∀ i j, ContinuousOn (fun p => g p i j) O) : ContinuousOn g O := by
  intro p hp
  exact (ADM.contDiffAt_metric_iff.mpr fun i j =>
    ((contDiffOn_zero.mpr (hg i j)).contDiffAt (hO.mem_nhds hp))).continuousAt.continuousWithinAt

private theorem contDiffOn_d4 {f : Function4} {O : Set Four} (hO : IsOpen O)
    (hf : ContDiffOn ℝ ∞ f O) (a : Index) : ContDiffOn ℝ ∞ (d4 f a) O :=
  (hf.fderiv_of_isOpen hO (by simp)).clm_apply contDiffOn_const

private theorem compact_harmonic_bounds {c : Constants} {O K : Set Four}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {g k : Metric4} {φ ψ : Function4}
    (hg : HarmonicSolutionOn c g φ O) (hk : HarmonicSolutionOn c k ψ O) :
    ∃ R ≥ 0, ∀ p ∈ K,
      ‖((g p)⁻¹, fun a => matrixD g a p)‖ ≤ R ∧
      ‖((k p)⁻¹, fun a => matrixD k a p)‖ ≤ R ∧
      (∀ a, |d4 φ a p| ≤ R) ∧ (∀ a, |d4 ψ a p| ≤ R) ∧
      (∀ i j, ‖secondDerivative (fun z => k z i j) p‖ ≤ R) ∧
      ‖secondDerivative ψ p‖ ≤ R := by
  have hi (g : Metric4) (φ : Function4) (hs : HarmonicSolutionOn c g φ O) :
      ContinuousOn (fun p => ((g p)⁻¹, fun a => matrixD g a p)) O := by
    apply ContinuousOn.prodMk
    · exact continuousOn_tensor_entries hO (fun i j => (inv_contDiffOn_entries
        (metric_entries_on hO hs.metric_smooth) (fun p hp => (isUnit_iff_ne_zero.mp (hs.invertible p hp)))
        i j).continuousOn)
    · apply continuousOn_pi.mpr
      intro a
      exact continuousOn_tensor_entries hO (fun i j => by
        simp only [matrixD_apply]
        exact (contDiffOn_d4 hO (metric_entries_on hO hs.metric_smooth i j) a).continuousOn)
  have hfirst {f : Function4} (hf : ContDiffOn ℝ ∞ f O) :
      ContinuousOn (fun p => fun a : Index => d4 f a p) O :=
    continuousOn_pi.mpr fun a => (contDiffOn_d4 hO hf a).continuousOn
  have hsecond {f : Function4} (hf : ContDiffOn ℝ ∞ f O) : ContinuousOn (secondDerivative f) O :=
    continuousOn_tensor_entries hO fun i j => (contDiffOn_d4 hO (contDiffOn_d4 hO hf j) i).continuousOn
  let J (p : Four) := (((g p)⁻¹, fun a => matrixD g a p), (((k p)⁻¹, fun a => matrixD k a p),
    ((fun a => d4 φ a p), ((fun a => d4 ψ a p), ((fun ij : Index × Index =>
      secondDerivative (fun z => k z ij.1 ij.2) p), secondDerivative ψ p)))))
  have hJ : ContinuousOn J O := (hi g φ hg).prodMk ((hi k ψ hk).prodMk
    ((hfirst hg.scalar_smooth).prodMk ((hfirst hk.scalar_smooth).prodMk
      ((continuousOn_pi.mpr fun ij : Index × Index =>
        hsecond (metric_entries_on hO hk.metric_smooth ij.1 ij.2)).prodMk (hsecond hk.scalar_smooth)))))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hJ.mono hKO)
  refine ⟨max 0 M,le_max_left ..,fun p hp => ?_⟩
  have h : ‖J p‖ ≤ max 0 M := (hM p hp).trans (le_max_right 0 M)
  let w := J p
  have h1 := (norm_fst_le w).trans h
  have h2 := (norm_snd_le w).trans h
  have h3 := (norm_snd_le w.2).trans h2
  have h4 := (norm_snd_le w.2.2).trans h3
  have h5 := (norm_snd_le w.2.2.2).trans h4
  exact ⟨h1,(norm_fst_le w.2).trans h2,
    fun a => (Real.norm_eq_abs _ ▸ norm_le_pi_norm w.2.2.1 a).trans ((norm_fst_le w.2.2).trans h3),
    fun a => (Real.norm_eq_abs _ ▸ norm_le_pi_norm w.2.2.2.1 a).trans ((norm_fst_le w.2.2.2).trans h4),
    fun i j => (norm_le_pi_norm w.2.2.2.2.1 (i,j)).trans ((norm_fst_le w.2.2.2.2).trans h5),
    (norm_snd_le w.2.2.2.2).trans h5⟩

/-- Equality of the metric and scalar first jets on the marked slice
determines both harmonic developments in an open neighborhood. -/
theorem harmonic_local_unique {c : Constants} {O : Set Four} {T : Set Space3}
    (hO : IsOpen O) (hT : IsOpen T) {y : Space3} (hy : y ∈ T) (hyO : (0,y) ∈ O)
    {g k : Metric4} {φ ψ : Function4} (hg : HarmonicSolutionOn c g φ O)
    (hk : HarmonicSolutionOn c k ψ O) {H : Mat3} (hH : H.PosDef)
    (h0 : g (0,y) = assemble H 1 0)
    (hinit : ∀ x ∈ T, (0,x) ∈ O ∧ g (0,x) = k (0,x) ∧ φ (0,x) = ψ (0,x) ∧
      fderiv ℝ φ (0,x) = fderiv ℝ ψ (0,x) ∧
      ∀ a, matrixD g a (0,x) = matrixD k a (0,x)) :
    ∃ D : Set Four, IsOpen D ∧ (0,y) ∈ D ∧ D ⊆ O ∧ EqOn g k D ∧ EqOn φ ψ D := by
  let h (q : Four) := spatialBlock (g q)
  let N (q : Four) := ADM.blockLapse (g q)
  let V (q : Four) := shiftOf (g q)
  obtain ⟨P,hP,hyP,hPO,hADM⟩ := ADM.exists_harmonicADM_patch hO hyO hg.metric_smooth hg.symmetric hH h0
  obtain ⟨hGeom,hB,hN,hV⟩ := hADM h N V rfl rfl rfl
  obtain ⟨ε,hε,hb⟩ := Metric.isOpen_iff.mp hP (0,y) hyP
  let B := ball ((0,y) : Four) (ε/2)
  let K := closedBall ((0,y) : Four) (ε/2)
  have hKP : K ⊆ P := (closedBall_subset_ball (half_lt_self hε)).trans hb
  have hKO : K ⊆ O := hKP.trans hPO
  have hBP : B ⊆ P := ball_subset_closedBall.trans hKP
  have hBO : B ⊆ O := hBP.trans hPO
  have hK : IsCompact K := isCompact_closedBall _ _
  obtain ⟨R,hR,hJet⟩ := compact_harmonic_bounds hO hK hKO hg hk
  obtain ⟨C,hC,hForce⟩ := harmonic_forcing_bound c hR
  have hFactor : ContinuousOn (fun q => admJetFactor (N q) (V q)) P := by
    unfold admJetFactor
    exact continuousOn_const.add ((hN.continuousOn.abs).add
      (continuousOn_finsetSum _ fun j _ => (hV j).continuousOn.abs))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hFactor.mono hKP)
  let L := C * (4 + 5 * |M|)
  have hL : 0 ≤ L := by dsimp [L]; positivity
  let u := harmonicDifferenceField g k φ ψ
  have hu (i : HarmonicFieldIndex) : ContDiffOn ℝ ∞ (u i) B := by
    cases i with
    | none => exact (hg.scalar_smooth.sub hk.scalar_smooth).mono hBO
    | some ij => exact ((metric_entries_on hO hg.metric_smooth ij.1 ij.2).sub
        (metric_entries_on hO hk.metric_smooth ij.1 ij.2)).mono hBO
  have hI (x : Space3) (hx : x ∈ T) (i : HarmonicFieldIndex) :
      u i (0,x) = 0 ∧ fderiv ℝ (u i) (0,x) = 0 := by
    obtain ⟨hxO,he,hvalue,hderiv,hmat⟩ := hinit x hx
    have hn := hO.mem_nhds hxO
    cases i with
    | none =>
      exact ⟨sub_eq_zero.mpr hvalue, by
        simp only [u, harmonicDifferenceField, fderiv_sub
          ((hg.scalar_smooth.contDiffAt hn).differentiableAt (by simp))
          ((hk.scalar_smooth.contDiffAt hn).differentiableAt (by simp)), hderiv, sub_self]⟩
    | some ij =>
      obtain ⟨i,j⟩ := ij
      have hi (f : Metric4) (hs : ContDiffOn ℝ ∞ f O) :=
        ((metric_entries_on hO hs i j).contDiffAt hn).differentiableAt (by simp)
      refine ⟨sub_eq_zero.mpr (congrArg (fun A : Tensor => A i j) he),?_⟩
      simp only [u, harmonicDifferenceField, fderiv_sub (hi g hg.metric_smooth) (hi k hk.metric_smooth)]
      rw [sub_eq_zero]
      apply ContinuousLinearMap.ext
      intro v
      rw [linear_expansion _ v, linear_expansion _ v]
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      exact congrArg (fun A : Tensor => A i j) (hmat a)
  have hwave (p : Four) (hp : p ∈ B) (i : HarmonicFieldIndex) :
      |box (fun q => assemble (h q) (N q) (V q)) (u i) p| ≤
        L * ‖fun j => admScalarWaveState N V (u j) p‖ := by
    have hpK : p ∈ K := ball_subset_closedBall hp
    have hpP := hBP hp
    have hpO := hBO hp
    have hGerm : (fun q => assemble (h q) (N q) (V q)) =ᶠ[𝓝 p] g :=
      (show ∀ᶠ q in 𝓝 p, q ∈ P from hP.mem_nhds hpP).mono fun q hq => (hGeom q hq).2.2.symm
    rw [box_eq_of_germ hGerm (Filter.EventuallyEq.refl _ _), box_eq_principal_at (hg.harmonic p hpO)]
    have hn := hO.mem_nhds hpO
    obtain ⟨hgR,hkR,hφR,hψR,hk2,hψ2⟩ := hJet p hpK
    obtain ⟨hgm,hsp⟩ := harmonicEinstein_difference ((hg.metric_smooth.contDiffAt hn).of_le (by simp))
      ((hk.metric_smooth.contDiffAt hn).of_le (by simp))
      ((hg.scalar_smooth.contDiffAt hn).of_le (by simp))
      ((hk.scalar_smooth.contDiffAt hn).of_le (by simp))
      (hg.metric_equation p hpO) (hk.metric_equation p hpO)
      (hg.scalar_equation p hpO) (hk.scalar_equation p hpO)
    obtain ⟨hm₁,hs₁⟩ := hForce g k φ ψ p (hg.invertible p hpO) (hk.invertible p hpO)
      hgR hkR hφR hψR hk2 hψ2
    have hforce : |wavePrincipalPart (g p)⁻¹ (u i) p| ≤ C * metricScalarDifference g k φ ψ p := by
      cases i with
      | none => exact (congrArg abs hsp).le.trans hs₁
      | some ij => exact (congrArg abs (hgm ij.1 ij.2)).le.trans (hm₁ _ _)
    have hcontrols := harmonicDifferenceState_controls (V := V) (g := g) (k := k) (φ := φ) (ψ := ψ)
      (hGeom p hpP).2.1.ne'
      (fun i j => ((metric_entries_on hO hg.metric_smooth i j).contDiffAt hn).differentiableAt (by simp))
      (fun i j => ((metric_entries_on hO hk.metric_smooth i j).contDiffAt hn).differentiableAt (by simp))
      ((hg.scalar_smooth.contDiffAt hn).differentiableAt (by simp))
      ((hk.scalar_smooth.contDiffAt hn).differentiableAt (by simp))
    have hD : admJetFactor (N p) (V p) ≤ |M| :=
      (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM p hpK).trans (le_abs_self M))
    refine hforce.trans ((mul_le_mul_of_nonneg_left hcontrols hC).trans ?_)
    change C * ((4 + 5 * admJetFactor (N p) (V p)) * ‖harmonicDifferenceState N V g k φ ψ p‖) ≤ _
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) (norm_nonneg _)
  obtain ⟨D,hD,hyD,hDB,hzero⟩ := local_adm_wave_system_unique isOpen_ball hT hy
    (mem_ball_self (half_pos hε)) (fun p hp => (hGeom p (hBP hp)).1)
    (fun i j => (hB i j).mono hBP) (hN.mono hBP) (fun j => (hV j).mono hBP)
    (fun p hp => (hGeom p (hBP hp)).2.1) hu hI L hL hwave
  refine ⟨D,hD,hyD,hDB.trans hBO,fun p hp => ?_,fun p hp => sub_eq_zero.mp (hzero p hp none)⟩
  ext i j
  exact sub_eq_zero.mp (hzero p hp (some (i,j)))

end QG.Scalar.Geometry
