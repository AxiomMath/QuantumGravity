import QG.Scalar.Fields.Peierls.WaitBoundaryFourier
import QG.Scalar.Fields.Peierls.WaitAngularFourierLinear
import QG.Scalar.Fields.Peierls.WaitAngularFourierOrder
import QG.Geometry.Hamiltonian.GaugePairing

/-! The exact Fourier trace decomposition of a restored configuration. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Geometry (traceFree kappa_pos)
open private traceFree_zero from QG.Geometry.Hamiltonian.GaugePairing
open private boundaryConfig_memLp boundaryConfig from QG.Scalar.Fields.Peierls.WaitBoundaryFourier

private def configurationTrace (U : Space3 → Direction) (x : Space3) : ℝ :=
  (∑ i, (U x).metric i i) / 3

private theorem configurationTrace_jets {U : Space3 → Direction} {n : ℕ}
    (hM : ∀ i j, SpatialLpJets 2 n (fun x => (U x).metric i j)) :
    SpatialLpJets 2 n (configurationTrace U) :=
  (SpatialLpJets.sum _ fun i _ => hM i i).divConst 3

private theorem configurationTraceFree_jets {U : Space3 → Direction} {n : ℕ}
    (hM : ∀ i j, SpatialLpJets 2 n (fun x => (U x).metric i j)) (i j : Axis) :
    SpatialLpJets 2 n (fun x => traceFree (U x).metric i j) := by
  have he (x : Space3) : traceFree (U x).metric i j =
      (U x).metric i j - kr i j * configurationTrace U x := by
    simp only [traceFree, Matrix.of_apply, configurationTrace]
    ring
  simpa only [he] using (hM i j).sub ((configurationTrace_jets hM).scale (kr i j))

private theorem kr_symmetric (i j : Axis) : kr i j = kr j i := by
  by_cases h : i = j <;> simp [kr, h, Ne.symm]

private theorem configurationTraceFree_symmetric {U : Space3 → Direction}
    (hS : ∀ x, (U x).metric.IsSymm) (i j : Axis) (x : Space3) :
    traceFree (U x).metric i j = traceFree (U x).metric j i := by
  simp only [traceFree, Matrix.of_apply]
  rw [(hS x).apply j i,kr_symmetric]

/-- The a.e. angular spectrum of the restored configuration splits into
one scalar trace and the screened tensor, with the unmodified matter scalar.
The screened configuration carries both positive frequency weights. -/
theorem canonicalConfigFourier_decomposition (c : Constants) {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U)
    (hM : ∀ i j, SpatialLpJets 2 1 (fun x => (U x).metric i j))
    (hφ : SpatialLpJets 2 1 (fun x => (U x).phi))
    (hS : ∀ x, (U x).metric.IsSymm)
    (hDiv : ∀ j x, ∑ i, partialD (fun x => traceFree (U x).metric j i) i x = 0) :
    ∃ (q : Amp) (a : Space3 → ℂ),
      (∀ᵐ k ∂volume, Screen k (q k)) ∧ realMate q =ᵐ[volume] q ∧
      (∀ b, MemLp (fun k => ‖k‖ • q k b) 2 volume) ∧
      (∀ b, MemLp (fun k => Real.sqrt ‖k‖ • q k b) 2 volume) ∧
      canonicalConfigFourier hL =ᵐ[volume] boundaryMetricSpectrum c q a ∧
      ∀ n, (∀ i j, SpatialLpJets 2 (n + 1) (fun x => (U x).metric i j)) →
        SpatialLpJets 2 (n + 1) (fun x => (U x).phi) →
        ∀ b, MemLp (fun k => bracket k ^ n • (‖k‖ • q k b)) 2 volume := by
  let T (i j : Axis) (x : Space3) := traceFree (U x).metric i j
  let hT : ∀ i j, SpatialLpJets 2 1 (T i j) := configurationTraceFree_jets hM
  let F (i j : Axis) := slotFourier (T i j) (hT i j).value
  let A := slotFourier (configurationTrace U) (configurationTrace_jets hM).value
  let S := slotFourier (fun x => (U x).phi) hφ.value
  let q : Amp := fun k => Sum.elim (fun ij => (c.kappa : ℂ)⁻¹ * F ij.1 ij.2 k) (fun _ => S k)
  have hTs (i j : Axis) : T i j = T j i := funext (configurationTraceFree_symmetric hS i j)
  have hFs (i j : Axis) : F i j = F j i := slotFourier_congr _ _ (hTs i j)
  have hFt : ∀ᵐ k ∂volume, (∑ i, F i i k) = 0 := by
    have h₀ : ∑ i : Axis, T i i = 0 := by
      funext x
      simpa only [Finset.sum_apply, Pi.zero_apply, T, Matrix.trace, Matrix.diag_apply] using traceFree_zero ((U x).metric)
    have hsum := slotFourier_sum Finset.univ (fun i : Axis => (hT i i).value)
      (f := fun i : Axis => T i i) MemLp.zero h₀.symm
    exact hsum.symm.trans (slotFourier_zero MemLp.zero)
  have hFd (j : Axis) : ∀ᵐ k ∂volume, (∑ i, (k i : ℂ) * F i j k) = 0 := by
    let D (i : Axis) := partialD (T i j) i
    have h₀ : ∑ i : Axis, D i = 0 := by
      funext x
      simp only [Finset.sum_apply, Pi.zero_apply, D, hTs _ j]
      exact hDiv j x
    have hs := slotFourier_sum Finset.univ (f := D) (fun i => ((hT i j).diff i).value) MemLp.zero h₀.symm
    filter_upwards [hs,(slotFourier_zero MemLp.zero),ae_all_iff.mpr (fun i : Axis =>
      angularFourierL2_partialD (hT i j) i)] with k hsum hz hd
    have he : Complex.I * (∑ i, (k i : ℂ) * F i j k) = 0 := by
      rw [Finset.mul_sum]
      calc
        (∑ i, Complex.I * ((k i : ℂ) * F i j k)) =
            ∑ i, slotFourier (D i) ((hT i j).diff i).value k :=
          Finset.sum_congr rfl fun i _ => by simpa only [mul_assoc] using (hd i).symm
        _ = slotFourier 0 MemLp.zero k := hsum.symm
        _ = 0 := hz
    exact (mul_eq_zero.mp he).resolve_left Complex.I_ne_zero
  refine ⟨q,A,?_,?_,?_,?_,?_,?_⟩
  · filter_upwards [hFt,ae_all_iff.mpr hFd] with k htrace hdiv
    refine ⟨fun i j => ?_,?_,fun j => ?_⟩
    · simp only [q, tt, Sum.elim_inl]
      rw [hFs i j]
    · simp only [q, tt, Sum.elim_inl, ← Finset.mul_sum, htrace, mul_zero]
    · simp only [q, tt, Sum.elim_inl]
      simp_rw [mul_left_comm ((k _ : ℝ) : ℂ) ((c.kappa : ℂ)⁻¹), ← Finset.mul_sum, hdiv, mul_zero]
  · filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (fun j => angularFourierL2_reality (hT i j))),
      angularFourierL2_reality hφ] with k hT hS
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · simp only [realMate,q,Sum.elim_inl,map_mul,map_inv₀,Complex.conj_ofReal]
      rw [show conj (F i j (-k)) = F i j k from hT i j]
    · exact hS
  · intro b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · simpa only [q, tt, Sum.elim_inl, ← mul_smul_comm] using
        (angularFourierL2_norm_memLp (hT i j)).const_mul ((c.kappa : ℂ)⁻¹)
    · exact angularFourierL2_norm_memLp hφ
  · intro b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · simpa only [q, tt, Sum.elim_inl, ← mul_smul_comm] using
        (angularFourierL2_sqrtNorm_memLp (hT i j)).const_mul ((c.kappa : ℂ)⁻¹)
    · exact angularFourierL2_sqrtNorm_memLp hφ
  · have hAdd (i j : Axis) :
        (fun k => canonicalConfigFourier hL k (tt i j)) =ᵐ[volume]
          fun k => F i j k + (kr i j : ℂ) * A k := by
      apply slotFourier_add_scaled (hL.metric i j) (hT i j).value (configurationTrace_jets hM).value
      intro x
      simp only [T, traceFree, Matrix.of_apply, configurationTrace]
      ring
    have hκ : (c.kappa : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (kappa_pos c).ne'
    filter_upwards [ae_all_iff.mpr (fun i => ae_all_iff.mpr (hAdd i))] with k hAdd
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · change canonicalConfigFourier hL k (tt i j) = boundaryMetricSpectrum c q A k (tt i j)
      rw [hAdd i j]
      change F i j k + (kr i j : ℂ) * A k =
        (c.kappa : ℂ) * ((c.kappa : ℂ)⁻¹ * F i j k) + A k * kr i j
      rw [← mul_assoc,mul_inv_cancel₀ hκ,one_mul,mul_comm (A k)]
    · rfl

  · intro n hMn hφn b
    apply memLp_bracket_pow_smul
    · rcases b with ⟨i,j⟩ | ⟨⟩
      · simpa only [q, tt, Sum.elim_inl, ← mul_smul_comm] using
          (angularFourierL2_norm_memLp (hT i j)).const_mul ((c.kappa : ℂ)⁻¹)
      · exact angularFourierL2_norm_memLp hφ
    · simp only [smul_smul, ← pow_succ]
      rcases b with ⟨i,j⟩ | ⟨⟩
      · simpa only [q, tt, Sum.elim_inl, ← mul_smul_comm] using
          (angularFourierL2_norm_pow_memLp (configurationTraceFree_jets hMn i j)).const_mul ((c.kappa : ℂ)⁻¹)
      · exact angularFourierL2_norm_pow_memLp hφn

end QG.Scalar.Fields
