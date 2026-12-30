import QG.Scalar.Geometry.AuxiliaryEstimates.Entrance.AuxHarmonicSubsidiaryFiniteWave
import QG.Scalar.Geometry.Spacetime.HarmonicLocalUniqueness

/-! The homogeneous difference forcing for two classical reduced solutions. -/

noncomputable section
open Filter Matrix Set QG.ScalarModel
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.Gauge
open QG.Scalar.Fields

open private continuousOn_tensor_entries from QG.Scalar.Geometry.Spacetime.HarmonicLocalUniqueness

private theorem box_eq_principal_sub_contracted {g : Metric4} {p : Four}
    (u : Function4) :
    box g u p = wavePrincipalPart (g p)⁻¹ u p - ∑ a, contractedConnection g a p * d4 u a p := by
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

private theorem compact_difference_jet_bounds {O K : Set Four}
    (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    {g k : Metric4} {φ ψ : Function4}
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) O)
    (hk : ∀ i j, ContDiffOn ℝ 3 (fun p => k p i j) O)
    (hφ : ContDiffOn ℝ 3 φ O) (hψ : ContDiffOn ℝ 3 ψ O)
    (hgu : ∀ p ∈ O, IsUnit (g p).det) (hku : ∀ p ∈ O, IsUnit (k p).det) :
    ∃ R ≥ 0, ∀ p ∈ K,
      ‖((g p)⁻¹, fun a => matrixD g a p)‖ ≤ R ∧
      ‖((k p)⁻¹, fun a => matrixD k a p)‖ ≤ R ∧
      (∀ a, |d4 φ a p| ≤ R) ∧ (∀ a, |d4 ψ a p| ≤ R) ∧
      (∀ i j, ‖secondDerivative (fun z => k z i j) p‖ ≤ R) ∧
      ‖secondDerivative ψ p‖ ≤ R := by
  have hi (g : Metric4) (hs : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) O)
      (hu : ∀ p ∈ O, IsUnit (g p).det) :
      ContinuousOn (fun p => ((g p)⁻¹, fun a => matrixD g a p)) O := by
    apply ContinuousOn.prodMk
    · exact continuousOn_tensor_entries hO (fun i j => (inv_contDiffOn_entries
        hs (fun p hp => (isUnit_iff_ne_zero.mp (hu p hp)))
        i j).continuousOn)
    · apply continuousOn_pi.mpr
      intro a
      exact continuousOn_tensor_entries hO (fun i j => by
        simp only [matrixD_apply]
        exact (contDiffOn_d4_of_succ (n := 2) hO (hs i j) a).continuousOn)
  have hfirst {f : Function4} (hf : ContDiffOn ℝ 3 f O) :
      ContinuousOn (fun p => fun a : Index => d4 f a p) O :=
    continuousOn_pi.mpr fun a => (contDiffOn_d4_of_succ (n := 2) hO hf a).continuousOn
  have hsecond {f : Function4} (hf : ContDiffOn ℝ 3 f O) : ContinuousOn (secondDerivative f) O :=
    continuousOn_tensor_entries hO fun i j => (contDiffOn_d4_of_succ (n := 1) hO (contDiffOn_d4_of_succ (n := 2) hO hf j) i).continuousOn
  let J (p : Four) := (((g p)⁻¹, fun a => matrixD g a p), (((k p)⁻¹, fun a => matrixD k a p),
    ((fun a => d4 φ a p), ((fun a => d4 ψ a p), ((fun ij : Index × Index =>
      secondDerivative (fun z => k z ij.1 ij.2) p), secondDerivative ψ p)))))
  have hJ : ContinuousOn J O := (hi g hg hgu).prodMk ((hi k hk hku).prodMk
    ((hfirst hφ).prodMk ((hfirst hψ).prodMk
      ((continuousOn_pi.mpr fun ij : Index × Index =>
        hsecond (hk ij.1 ij.2)).prodMk (hsecond hψ)))))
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

/-- On a compact subset of the common domain, the covariant wave of each
metric/scalar difference is bounded by the actual first-order ADM difference state.
The operator and the state use the first metric's ADM coefficients. -/
theorem ReducedEinsteinScalar.difference_box_bound_on_compact
    {c : Constants} {g k : Metric4} {φ ψ N : Function4} {V : Four → Axis → ℝ}
    {O K : Set Four} (hO : IsOpen O) (hK : IsCompact K) (hKO : K ⊆ O)
    (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) O)
    (hk : ∀ i j, ContDiffOn ℝ 3 (fun p => k p i j) O)
    (hφ : ContDiffOn ℝ 3 φ O) (hψ : ContDiffOn ℝ 3 ψ O)
    (hgu : ∀ p ∈ O, IsUnit (g p).det) (hku : ∀ p ∈ O, IsUnit (k p).det)
    (hgEq : ∀ p ∈ O, ReducedEinsteinScalar c g φ p)
    (hkEq : ∀ p ∈ O, ReducedEinsteinScalar c k ψ p)
    (hN : ContinuousOn N O) (hV : ∀ i, ContinuousOn (fun p => V p i) O)
    (hNp : ∀ p ∈ O, 0 < N p) :
    ∃ C ≥ 0, ∀ p ∈ K, ∀ i : HarmonicFieldIndex,
      |box g (harmonicDifferenceField g k φ ψ i) p| ≤ C * ‖harmonicDifferenceState N V g k φ ψ p‖ := by
  obtain ⟨R,hR,hJet⟩ := compact_difference_jet_bounds hO hK hKO hg hk hφ hψ hgu hku
  obtain ⟨C,hC,hForce⟩ := harmonic_forcing_bound c hR
  have hFactor : ContinuousOn (fun p => admJetFactor (N p) (V p)) O := by
    unfold admJetFactor
    exact continuousOn_const.add (hN.abs.add (continuousOn_finsetSum _ fun j _ => (hV j).abs))
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (hFactor.mono hKO)
  have hConn (a : Index) : ContinuousOn (contractedConnection g a) O := by
    unfold contractedConnection
    exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
      (inv_contDiffOn_entries hg (fun p hp => (hgu p hp).ne_zero) i j).continuousOn.mul
        (contDiffOn_connection_entries_two hO hg (fun p hp => (hgu p hp).ne_zero) a i j).continuousOn
  have hConnSum : ContinuousOn (fun p => ∑ a, |contractedConnection g a p|) O :=
    continuousOn_finsetSum _ fun a _ => (hConn a).abs
  obtain ⟨A,hA⟩ := hK.exists_bound_of_continuousOn (hConnSum.mono hKO)
  let L := C * (4 + 5 * |M|) + |A| * |M|
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L,hL,fun p hp i => ?_⟩
  have hpo := hKO hp
  have hn := hO.mem_nhds hpo
  let Z := harmonicDifferenceState N V g k φ ψ p
  let u := harmonicDifferenceField g k φ ψ
  have hU (g : Metric4) (hg : ∀ i j, ContDiffOn ℝ 3 (fun p => g p i j) O) : ContDiffAt ℝ 2 g p :=
    ADM.contDiffAt_metric_iff.mpr fun a b => ((hg a b).contDiffAt hn).of_le (by norm_num)
  have hφ₂ : ContDiffAt ℝ 2 φ p := (hφ.contDiffAt hn).of_le (by norm_num)
  have hψ₂ : ContDiffAt ℝ 2 ψ p := (hψ.contDiffAt hn).of_le (by norm_num)
  have hDp : admJetFactor (N p) (V p) ≤ |M| :=
    (le_abs_self _).trans ((Real.norm_eq_abs _ ▸ hM p hp).trans (le_abs_self M))
  obtain ⟨hgR,hkR,hφR,hψR,hk₂,hψ₂b⟩ := hJet p hp
  obtain ⟨hm,hs⟩ := harmonicEinstein_difference (hU g hg) (hU k hk) hφ₂ hψ₂
    (hgEq p hpo).1 (hkEq p hpo).1 (hgEq p hpo).2 (hkEq p hpo).2
  obtain ⟨hm₁,hs₁⟩ := hForce g k φ ψ p (hgu p hpo) (hku p hpo) hgR hkR hφR hψR hk₂ hψ₂b
  have hPrincipal : |wavePrincipalPart (g p)⁻¹ (u i) p| ≤ C * metricScalarDifference g k φ ψ p := by
    cases i with
    | none => exact (congrArg abs hs).le.trans hs₁
    | some ij => exact (congrArg abs (hm ij.1 ij.2)).le.trans (hm₁ _ _)
  have hControls := harmonicDifferenceState_controls (V := V) (g := g) (k := k) (φ := φ) (ψ := ψ)
    (hNp p hpo).ne'
    (fun a b => ((hg a b).contDiffAt hn).differentiableAt (by norm_num))
    (fun a b => ((hk a b).contDiffAt hn).differentiableAt (by norm_num))
    (hφ₂.differentiableAt (by norm_num)) (hψ₂.differentiableAt (by norm_num))
  have hP : |wavePrincipalPart (g p)⁻¹ (u i) p| ≤ C * (4 + 5 * |M|) * ‖Z‖ := by
    refine hPrincipal.trans ((mul_le_mul_of_nonneg_left hControls hC).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC) (norm_nonneg _)
  have hFirst (a : Index) : |d4 (u i) a p| ≤ |M| * ‖Z‖ :=
    (adm_wave_state_first_jet (u i) (hNp p hpo).ne' a).trans
      (mul_le_mul hDp (norm_le_pi_norm Z i) (norm_nonneg _) (abs_nonneg _))
  have hLower : |∑ a, contractedConnection g a p * d4 (u i) a p| ≤ |A| * |M| * ‖Z‖ := by
    calc
      _ ≤ ∑ a, |contractedConnection g a p * d4 (u i) a p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, |contractedConnection g a p| * (|M| * ‖Z‖) := Finset.sum_le_sum fun a _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hFirst a) (abs_nonneg _)
      _ ≤ _ := by
        rw [← Finset.sum_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
          ((Real.norm_eq_abs _ ▸ hA p hp).trans (le_abs_self A))) (mul_nonneg (abs_nonneg _) (norm_nonneg _))
  rw [box_eq_principal_sub_contracted]
  exact (abs_sub _ _).trans ((add_le_add hP hLower).trans_eq (by dsimp [L]; ring))

end QG.Scalar.Geometry.Gauge
