import QG.Scalar.Scattering.Radial.RadialShiftMotionSpin
import QG.Scalar.Scattering.PhaseSpace.Conservation

/-! The hard-shift integral and its symmetric embedding under an orthogonal map. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Scattering.RadialMotion
open ScalarModel QG.Scalar.Binding Canonical.HardShift
open BindingSourceRotation (spinMix spinWeight)

variable (R : Space3 ≃ₗᵢ[ℝ] Space3)

def rotateSector {n : ℕ} (u : Sector n) : Sector n :=
  fun k => spinMix R (u (vacancyShellIsometry R.symm n k))

private theorem rotateSector_apply {n : ℕ} (u : Sector n) (k : Shell n) :
    rotateSector R u (R ∘ k) = spinMix R (u k) := by
  have he : vacancyShellIsometry R.symm n (R ∘ k) = k :=
    funext fun a => R.symm_apply_apply (k a)
  simp only [rotateSector, he]

private theorem spinMix_const_mul {n : ℕ} (f : Spins n → ℂ) (z : ℂ) (a : Spins n) :
    spinMix R (fun b => z * f b) a = z * spinMix R f a := by
  simp only [spinMix, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => mul_left_comm _ _ _

private theorem spinMix_sum {I : Type*} [Fintype I] {n : ℕ}
    (f : I → Spins n → ℂ) (a : Spins n) :
    spinMix R (fun b => ∑ i, f i b) a = ∑ i, spinMix R (f i) a := by
  simp only [spinMix, Finset.mul_sum]
  exact Finset.sum_comm

private theorem spinMix_perm {n : ℕ} (v : Spins n → ℂ) (π : Equiv.Perm (Fin n)) (a : Spins n) :
    spinMix R v (a ∘ π) = spinMix R (fun b => v (b ∘ π)) a := by
  unfold spinMix
  rw [← Equiv.sum_comp (Equiv.arrowCongr π.symm (Equiv.refl Component))]
  refine Finset.sum_congr rfl fun b _ => ?_
  change spinWeight R (a ∘ π) (b ∘ π) * v (b ∘ π) = spinWeight R a b * v (b ∘ π)
  rw [show spinWeight R (a ∘ π) (b ∘ π) = spinWeight R a b from
    Equiv.prod_comp π (fun i => BindingSourceRotation.spinEntry R (a i) (b i))]

private theorem spinMix_snoc {n : ℕ} (U : Spins n → ℂ) (V : Component → ℂ) (a : Spins (n+1)) :
    spinMix R (fun b => U (fun j => b j.castSucc) * V (b (Fin.last n))) a =
      spinMix R U (fun j => a j.castSucc) *
        ∑ b, BindingSourceRotation.spinEntry R (a (Fin.last n)) b * V b := by
  unfold spinMix
  rw [← (Fin.snocEquiv (fun _ : Fin (n+1) => Component)).sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc, Fin.snoc_last, spinWeight,
    Fin.prod_univ_castSucc]
  rw [Finset.sum_comm]
  let C (b : Spins n) := ∏ j : Fin n, BindingSourceRotation.spinEntry R (a j.castSucc) (b j)
  let D (l : Component) := BindingSourceRotation.spinEntry R (a (Fin.last n)) l
  change (∑ b : Spins n, ∑ l : Component, (C b * D l) * (U b * V l)) =
    (∑ b : Spins n, ∑ l : Component, (C b * U b) * (D l * V l))
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem sample_spin (c : Constants) (k : Shell 3) (i : Fin 2)
    (u : Sector 2) (z : Sample) (a : Spins 2) :
    sample c k i a u z =
      if activeSample k z ∧ future (Canonical.HardShift.shifted c k i z.1) then
        (jitter z.1 * angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) *
          spinProduct (shiftSpinColumn c k i z) (u (incoming c k i z.1 z.2)) a
      else 0 := by
  simp only [sample, spinProduct, shiftSpinColumn_apply, Complex.ofReal_prod]

private theorem sample_rotate (c : Constants) (k : Shell 3) (i : Fin 2)
    (u : Sector 2) (z : Sample) (a : Spins 2) :
    sample c (R ∘ k) i a (rotateSector R u) (shiftSampleEquiv R z) =
      spinMix R (fun b => sample c k i b u z) a := by
  have hguard : (activeSample (R ∘ k) (shiftSampleEquiv R z) ∧
      future (Canonical.HardShift.shifted c (R ∘ k) i (shiftSampleEquiv R z).1))
        ↔ (activeSample k z ∧ future (Canonical.HardShift.shifted c k i z.1)) := by
    exact shiftSampleGuard_rotate R c k i z
  have hj : (shiftSampleEquiv R z).1 = z.1 := rfl
  have ha : (shiftSampleEquiv R z).2 = angleIsometry R z.2 := rfl
  simp only [sample_spin, hguard]
  split_ifs
  · simp only [hj, ha, shiftAngular_rotate, shiftIncoming_rotate, rotateSector_apply,
      spinMix_const_mul]
    exact congrArg (fun v : Spins 2 → ℂ => (jitter z.1 *
      angular (Canonical.HardShift.ratio k) (direction k) z.2 : ℝ) * v a)
      (shiftSpinProduct_rotate R c k i z _)
  · simp [spinMix]

private theorem sampleIntegral_rotate (c : Constants) (k : Shell 3) (i : Fin 2)
    (u : Sector 2) (hu : ∀ b, Integrable (sample c k i b u) sampleMeasure) (a : Spins 2) :
    (∫ z, sample c (R ∘ k) i a (rotateSector R u) z ∂sampleMeasure) =
      spinMix R (fun b => ∫ z, sample c k i b u z ∂sampleMeasure) a := by
  rw [← (shiftSampleEquiv_preserving R).integral_comp (shiftSampleEquiv R).measurableEmbedding]
  simp only [sample_rotate]
  unfold spinMix
  rw [integral_finsetSum _ (fun b _ => (hu b).const_mul _)]
  simp only [integral_const_mul]

private theorem marked_rotate (d : Data c B) (u : Sector 2) (k : Shell 3)
    (hu : massShell k → d.mask (arguments k) ≠ 0 →
      ∀ i b, Integrable (sample c k i b u) sampleMeasure) :
    Canonical.HardShift.marked d (rotateSector R u) (R ∘ k) = spinMix R (Canonical.HardShift.marked d u k) := by
  funext a
  unfold Canonical.HardShift.marked
  simp only [shiftMarkGuard_rotate]
  by_cases hk : massShell k ∧ d.mask (arguments k) ≠ 0
  · simp only [ite_eq_left hk, shiftArguments_rotate, spinMix_const_mul, spinMix_sum]
    have hr : radius (R ∘ k) = radius k := R.norm_map _
    rw [hr]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [sampleIntegral_rotate R c k i u (hu hk.1 hk.2 i)]
    simp_rw [mul_comm (soft k i (_) : ℂ)]
    have hs := spinMix_snoc R (fun b => ∫ z, sample c k i b u z ∂sampleMeasure)
      (fun b => (soft k i b : ℂ)) a
    rw [← shiftSoft_spinAction] at hs
    exact (mul_comm _ _).trans hs.symm
  · simp [hk, spinMix]

private theorem sample_integrable_volume (d : Data c B) {u : Sector 2}
    (h : ∀ᵐ k ∂sectorMeasure 3, massShell k → d.mask (arguments k) ≠ 0 →
      ∀ i a, Integrable (sample c k i a u) sampleMeasure) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), massShell k → d.mask (arguments k) ≠ 0 →
      ∀ i a, Integrable (sample c k i a u) sampleMeasure := by
  have hm : Measurable (fun k : Shell 3 => ENNReal.ofReal (onShell k)) := by
    unfold onShell legMeasure
    fun_prop
  unfold sectorMeasure at h
  filter_upwards [(ae_withDensity_iff hm).mp h] with k hk hs hm
  exact hk (ENNReal.ofReal_pos.mpr (onShell_pos hs)).ne' hs hm

theorem raise_rotate_ae (d : Data c B) {u : Sector 2}
    (h : ∀ᵐ k ∂sectorMeasure 3, massShell k → d.mask (arguments k) ≠ 0 →
      ∀ i a, Integrable (sample c k i a u) sampleMeasure) :
    Canonical.HardShift.raise d (rotateSector R u) =ᵐ[volume] rotateSector R (Canonical.HardShift.raise d u) := by
  have hm : ∀ᵐ k ∂(volume : Measure (Shell 3)),
      Canonical.HardShift.marked d (rotateSector R u) (R ∘ k) = spinMix R (Canonical.HardShift.marked d u k) :=
    (sample_integrable_volume d h).mono fun k hk => marked_rotate R d u k hk
  have hπ : ∀ᵐ k ∂(volume : Measure (Shell 3)), ∀ σ : Equiv.Perm (Fin 3),
      Canonical.HardShift.marked d (rotateSector R u) (R ∘ (k ∘ σ)) = spinMix R (Canonical.HardShift.marked d u (k ∘ σ)) :=
    ae_all_iff.mpr fun σ => (QG.Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae hm
  have hbase : ∀ᵐ k ∂(volume : Measure (Shell 3)),
      Canonical.HardShift.raise d (rotateSector R u) (R ∘ k) = spinMix R (Canonical.HardShift.raise d u k) := by
    filter_upwards [hπ] with k hk
    funext a
    change Canonical.HardShift.raise d (rotateSector R u) (R ∘ k) a =
      spinMix R (fun b => (Real.sqrt 3 : ℂ) * symmetrize (Canonical.HardShift.marked d u) k b) a
    rw [spinMix_const_mul]
    have hk' (σ : Equiv.Perm (Fin 3)) :
        Canonical.HardShift.marked d (rotateSector R u) ((R ∘ k) ∘ σ) (a ∘ σ) =
          spinMix R (Canonical.HardShift.marked d u (k ∘ σ)) (a ∘ σ) :=
      congrFun (hk σ) (a ∘ σ)
    simp only [Canonical.HardShift.raise, symmetrize, hk', div_eq_mul_inv]
    have hsym : symmetrize (Canonical.HardShift.marked d u) k =
        (fun b => (↑(Nat.factorial 3) : ℂ)⁻¹ *
          ∑ σ : Equiv.Perm (Fin 3), Canonical.HardShift.marked d u (k ∘ σ) (b ∘ σ)) := by
      funext b
      simp only [symmetrize, div_eq_mul_inv, mul_comm]
    rw [hsym, spinMix_const_mul, spinMix_sum, mul_comm (↑(Nat.factorial 3) : ℂ)⁻¹]
    simp only [spinMix_perm]
  filter_upwards [(vacancyShellIsometry_measurePreserving R.symm 3).quasiMeasurePreserving.ae hbase]
    with k hk
  have he : R ∘ vacancyShellIsometry R.symm 3 k = k :=
    funext fun a => R.apply_symm_apply (k a)
  simpa only [he, rotateSector] using hk

end QG.Scalar.Scattering.RadialMotion
