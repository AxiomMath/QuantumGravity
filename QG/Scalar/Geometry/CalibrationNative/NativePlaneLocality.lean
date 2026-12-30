import QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
import QG.Scalar.Fields.Slices.SliceProbeEnergy

/-! The actual finite annular perturbation plane satisfies the scalar
L² neighbourhood hypothesis for native-stage localization. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped Topology
namespace QG.Scalar.Geometry.NativePlaneLocality
open ScalarModel ScalarModel.BH Boson QG.Canonical.BH

private theorem amplitude_real_smul (c : ℝ) {f : Amp} (hf : Amplitude f) :
    Amplitude (c • f) := by
  convert amplitude_smul (c : ℂ) hf using 1

private theorem amplitude_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Amp)
    (hf : ∀ i ∈ s, Amplitude (f i)) : Amplitude (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero_amplitude
  | insert i s hi ih =>
      rw [Finset.sum_insert hi]
      exact amplitude_add (hf i (Finset.mem_insert_self _ _))
        (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

private theorem amplitude_of_ae {f g : Amp} (hf : Amplitude f) (h : f =ᵐ[volume] g) :
    Amplitude g :=
  by
    refine ⟨fun i => (memLp_congr_ae (h.fun_comp fun a => a i)).mp (hf.1 i), ?_⟩
    filter_upwards [hf.2, h] with k hk he using he ▸ hk

theorem amplitude_native {R : ℝ} (hR : 0 < R) (j : ℕ) {y : Amp}
    (hy : Amplitude (toAmp units y)) : Amplitude (native R j y) := by
  have hr : 0 < r j := by unfold r; positivity
  exact amplitude_real_smul _ (dilate_valid (div_pos hR hr) hy)

theorem amplitude_native_direction {R : ℝ} (hR : 0 < R) (j : ℕ) {v : Amp}
    (hv : Amplitude v) : Amplitude (native R j (toEnergy units v)) :=
  amplitude_native hR j (amplitude_of_ae hv (QG.Scalar.Fields.toAmp_toEnergy units v).symm)

def nativePlane (R : ℝ) (j : ℕ) (y : Amp) {n : ℕ} (v : Fin n → Amp)
    (p : Fin n → ℝ) : Amp :=
  native R j (y + ∑ i, p i • toEnergy units (v i))

theorem nativePlane_eq_affine (R : ℝ) (j : ℕ) (y : Amp) {n : ℕ} (v : Fin n → Amp)
    (p : Fin n → ℝ) :
    nativePlane R j y v p = native R j y + ∑ i, p i • native R j (toEnergy units (v i)) := by
  funext k b
  simp only [nativePlane, native, dilate, toAmp, weightedAmp, Pi.smul_apply, Pi.add_apply,
    Finset.sum_apply, Complex.real_smul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by ring

theorem nativePlane_amplitude {R : ℝ} (hR : 0 < R) (j : ℕ) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp}
    (hv : ∀ i, Amplitude (v i)) (p : Fin n → ℝ) : Amplitude (nativePlane R j y v p) := by
  rw [nativePlane_eq_affine]
  exact amplitude_add (amplitude_native hR j hy)
    (amplitude_finset_sum _ _ fun i _ => amplitude_real_smul _
      (amplitude_native_direction hR j (hv i)))

/-- The sum of the native directional scalar L² norms is a Lipschitz
constant on the whole finite real plane with the sup norm. -/
theorem nativePlane_scalar_L2_bound {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp)
    {n : ℕ} {v : Fin n → Amp} (hv : ∀ i, Amplitude (v i)) (p : Fin n → ℝ) :
    lpNorm (fun k => nativePlane R j y v p k sc - nativePlane R j y v 0 k sc) 2 volume
      ≤ ‖p‖ * ∑ i, lpNorm (fun k => native R j (toEnergy units (v i)) k sc) 2 volume := by
  let a (i : Fin n) (k : Space3) : ℂ := native R j (toEnergy units (v i)) k sc
  have hA (i : Fin n) : MemLp (a i) 2 volume :=
    (amplitude_native_direction hR j (hv i)).1 sc
  have hSub : (fun k => nativePlane R j y v p k sc - nativePlane R j y v 0 k sc) =
      ∑ i, p i • a i := by
    funext k
    rw [nativePlane_eq_affine, nativePlane_eq_affine]
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero, Pi.add_apply,
      Finset.sum_apply, Pi.smul_apply, add_sub_cancel_left, a]
  rw [hSub, Finset.mul_sum]
  refine (lpNorm_sum_le (fun i _ => (hA i).const_smul (p i)) one_le_two).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    rw [lpNorm_const_smul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm p i) lpNorm_nonneg

theorem nativePlane_scalar_L2_germ {R : ℝ} (hR : 0 < R) (j : ℕ) {y : Amp}
    (hy : Amplitude (toAmp units y)) {n : ℕ} {v : Fin n → Amp}
    (hv : ∀ i, Annular (v i)) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ p in 𝓝 (0 : Fin n → ℝ), Amplitude (nativePlane R j y v p) ∧
      lpNorm (fun k => nativePlane R j y v p k sc - nativePlane R j y v 0 k sc) 2 volume < δ := by
  let D := ∑ i, lpNorm (fun k => native R j (toEnergy units (v i)) k sc) 2 volume
  have hC : Continuous (fun p : Fin n → ℝ => ‖p‖ * D) := continuous_norm.mul continuous_const
  have hSmall := hC.continuousAt (x := (0 : Fin n → ℝ)) (Iio_mem_nhds
    (show ‖(0 : Fin n → ℝ)‖ * D < δ by simpa using hδ))
  filter_upwards [hSmall] with p hp
  exact ⟨nativePlane_amplitude hR j hy (fun i => (hv i).1) p,
    lt_of_le_of_lt (nativePlane_scalar_L2_bound hR j y (fun i => (hv i).1) p) hp⟩

end QG.Scalar.Geometry.NativePlaneLocality
