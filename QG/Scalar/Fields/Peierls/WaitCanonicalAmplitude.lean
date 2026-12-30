import QG.Scalar.Fields.Peierls.WaitGaugeConfigFourier
import QG.Scalar.Fields.Peierls.WaitAngularMomentumProjection
import QG.Scalar.Fields.Peierls.WaitFreeAmplitude

/-! Screened physical amplitudes from the exact spatial canonical data. -/

noncomputable section

open Filter Matrix MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry
open QG.Geometry (traceFree kappa_pos)
open private boundaryMomentum_memLp boundaryMomentum from QG.Scalar.Fields.Peierls.WaitBoundaryFourier

/-- The strong spatial canonical slots in Euclidean L² at adjacent orders. -/
structure CanonicalDirectionJets (U : Space3 → Direction) (n : ℕ) : Prop where
  metric (i j : Axis) : SpatialLpJets 2 (n + 1) (fun x => (U x).metric i j)
  momentum (i j : Axis) : SpatialLpJets 2 n (fun x => (U x).momentum i j)
  scalar : SpatialLpJets 2 (n + 1) (fun x => (U x).phi)
  scalarMomentum : SpatialLpJets 2 n (fun x => (U x).pi)

/-- The complete real spatial direction with the two restored flat gauge
conditions gives a screened energy and physical amplitude. Its angular
boundary spectra reproduce the original metric, tensor momentum and
both scalar slots with their exact conformal and longitudinal additions. -/
theorem canonicalDirection_amplitude (c : Constants) {U : Space3 → Direction}
    (hL : CanonicalDirectionL2 U)
    (hM : ∀ i j, SpatialLpJets 2 1 (fun x => (U x).metric i j))
    (hφ : SpatialLpJets 2 1 (fun x => (U x).phi))
    (hP : ∀ i j, SpatialLpJets 2 1 (fun x => (U x).momentum i j))
    (hπ : SpatialLpJets 2 1 (fun x => (U x).pi))
    (hMs : ∀ x, (U x).metric.IsSymm) (hPs : ∀ x, (U x).momentum.IsSymm)
    (hDiv : ∀ j x, ∑ i, partialD (fun x => traceFree (U x).metric j i) i x = 0)
    (hTr : ∀ x, (U x).momentum.trace = 0)
    (hInv : ∀ b, MemLp (fun k => (Real.sqrt ‖k‖)⁻¹ • canonicalMomentumFourier hL k b) 2 volume) :
    ∃ (v : Amp) (a : Space3 → ℂ) (Y : Axis → Space3 → ℂ),
      Amplitude v ∧ Amplitude (toAmp c v) ∧
      canonicalConfigFourier hL =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) a ∧
      canonicalMomentumFourier hL =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Y ∧
      ((∀ n, CanonicalDirectionJets U n) → SmoothEnergy v) := by
  obtain ⟨q,a,hqs,hqR,hq₁,hqHalf,hq,hqOrder⟩ := canonicalConfigFourier_decomposition c hL hM hφ hMs hDiv
  let B := canonicalMomentumFourier hL
  let p : Amp := fun k => Sum.elim (fun ij => (c.kappa : ℂ) * transverseMomentum B k (tt ij.1 ij.2))
    (fun _ => B k sc)
  have hBt : ∀ᵐ k ∂volume, (∑ i, B k (tt i i)) = 0 := by
    have ht : (∑ i : Axis, fun x => (U x).momentum i i) = 0 := by
      funext x
      simpa only [Finset.sum_apply, Pi.zero_apply, Matrix.trace, Matrix.diag_apply] using hTr x
    have hs := slotFourier_sum Finset.univ (fun i : Axis => hL.momentum i i) MemLp.zero ht.symm
    exact hs.symm.trans (slotFourier_zero MemLp.zero)
  have hBs (i j : Axis) (k : Space3) : B k (tt i j) = B k (tt j i) := by
    have he : (fun x => (U x).momentum i j) = fun x => (U x).momentum j i :=
      funext fun x => (hPs x).apply j i
    exact congrFun (slotFourier_congr (hL.momentum i j) (hL.momentum j i) he) k
  have hBR : ∀ᵐ k ∂volume, ∀ b, conj (B (-k) b) = B k b := by
    refine ae_all_iff.mpr fun b => ?_
    rcases b with ⟨i,j⟩ | ⟨⟩
    · exact angularFourierL2_reality (hP i j)
    · exact angularFourierL2_reality hπ
  have hps : ∀ᵐ k ∂volume, Screen k (p k) := by
    filter_upwards [hBt,Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k ht hk
    obtain ⟨hs,htrace,hdiv⟩ := transverseMomentum_screen hk (fun i j => hBs i j k) ht
    refine ⟨?_,?_,?_⟩
    · intro i j
      simpa only [p, tt, Sum.elim_inl] using congrArg ((c.kappa : ℂ) * ·) (hs i j)
    · change (∑ i, (c.kappa : ℂ) * transverseMomentum B k (tt i i)) = 0
      rw [← Finset.mul_sum, htrace, mul_zero]
    · intro j
      change (∑ i, (k i : ℂ) * ((c.kappa : ℂ) * transverseMomentum B k (tt i j))) = 0
      simp_rw [mul_left_comm _ (c.kappa : ℂ)]
      rw [← Finset.mul_sum, hdiv, mul_zero]
  have hpR : realMate p =ᵐ[volume] p := by
    filter_upwards [hBR] with k hk
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · simp only [realMate,p,Sum.elim_inl,map_mul,Complex.conj_ofReal,
        transverseMomentum_reality hk]
    · exact hk sc
  have hpMem {w : Space3 → ℝ} (hw : ∀ b, MemLp (fun k => w k • B k b) 2 volume)
      (b : Component) : MemLp (fun k => w k • p k b) 2 volume := by
    rcases b with ⟨i,j⟩ | ⟨⟩
    · simpa only [p, tt, Sum.elim_inl, ← mul_smul_comm] using
        (transverseMomentum_weight_memLp hw (tt i j)).const_mul (c.kappa : ℂ)
    · exact hw sc
  have hp₀ : ∀ b, MemLp (fun k => p k b) 2 volume := by
    intro b
    simpa only [one_smul] using (hpMem (w := fun _ => 1) (fun b => by
      simp only [one_smul]
      exact Lp.memLp (angularFourierL2 ((boundaryMomentum_memLp hL b).toLp _))) b)
  have hpHalf : ∀ b, MemLp (fun k => (Real.sqrt ‖k‖)⁻¹ • p k b) 2 volume := hpMem hInv
  obtain ⟨hv,hvA⟩ := canonicalEnergyAmplitude_valid c hqs hps hq₁ hqHalf hp₀ hpHalf
  obtain ⟨hvq,hvp⟩ := canonicalEnergyAmplitude_boundary hqR hpR
  refine ⟨canonicalEnergyAmplitude q p,a,angularMomentumPotential B,hv,hvA,?_,?_,?_⟩
  · filter_upwards [hq,hvq] with k hq hvq
    rw [hq]
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · exact congrArg (fun s => (c.kappa : ℂ) * s + a k * kr i j) (congrFun hvq (tt i j)).symm
    · exact (congrFun hvq sc).symm
  · filter_upwards [hvp] with k hvp
    change B k = _
    rw [show B k = boundaryADMMomentumSpectrum c p (angularMomentumPotential B) k from
      transverseMomentum_decomposition c]
    funext b
    rcases b with ⟨i,j⟩ | ⟨⟩
    · exact congrArg (fun s => (c.kappa : ℂ)⁻¹ * s + boundaryLongitudinalSpectrum
        (angularMomentumPotential B) k i j) (congrFun hvp (tt i j)).symm
    · exact (congrFun hvp sc).symm

  · intro hAll n
    have hpOrder (b : Component) : MemLp (fun k => bracket k ^ n • p k b) 2 volume := by
      apply hpMem
      intro j
      apply memLp_bracket_pow_smul
      · exact Lp.memLp (angularFourierL2 ((boundaryMomentum_memLp hL j).toLp _))
      · rcases j with ⟨i,j⟩ | ⟨⟩
        · exact angularFourierL2_norm_pow_memLp ((hAll n).momentum i j)
        · exact angularFourierL2_norm_pow_memLp (hAll n).scalarMomentum
    refine ⟨fun b => ?_,?_⟩
    · have h := ((hqOrder n (hAll n).metric (hAll n).scalar b).add
          ((hpOrder b).const_mul Complex.I)).const_mul ((Real.sqrt 2 : ℂ)⁻¹)
      apply h.ae_eq
      refine Eventually.of_forall fun k => ?_
      simp only [xWeight, weightedAmp, canonicalEnergyAmplitude, Pi.add_apply, Pi.smul_apply,
        Complex.real_smul, smul_eq_mul]
      ring
    · filter_upwards [hv.2] with k hk
      change Screen k ((bracket k ^ n : ℝ) • canonicalEnergyAmplitude q p k)
      convert screen_smul ((bracket k ^ n : ℝ) : ℂ) hk using 1

end QG.Scalar.Fields
