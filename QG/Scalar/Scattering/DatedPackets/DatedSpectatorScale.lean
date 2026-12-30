import QG.Scalar.Scattering.DatedPackets.DatedSpectatorCut
import QG.Scalar.Scattering.Clustering.FastConversionTimed
import QG.Scalar.Scattering.Clustering.FastShiftTrial

/-! Dilation of the spectator annulus and the tensor trial support. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Canonical
open private spinTensorCount from QG.Scalar.Scattering.PairComparison.PairShiftProject
open private conversion_scaling_wave from QG.Scalar.Scattering.Clustering.FastConversionTimed
open private fockSectorCoordinates from QG.Scalar.Scattering.Radial.FockRadialAssembly
open private datedSpectatorCut_spec from QG.Scalar.Scattering.DatedPackets.DatedSpectatorCut
open private fastShift_trial_waves from QG.Scalar.Scattering.Clustering.FastShiftTrial
open private dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

variable {c : Constants} {x : Realized c}

private theorem datedSpectatorScale_mem {a r R : ℝ} (ha : 0 < a) (p : Space3) :
    ‖a⁻¹ • p‖ ∈ Set.Icc r R ↔ ‖p‖ ∈ Set.Icc (a*r) (a*R) := by
  have h : ‖a • (a⁻¹ • p)‖ ∈ Set.Icc (a*r) (a*R) ↔ ‖a⁻¹ • p‖ ∈ Set.Icc r R := by
    simp only [Set.mem_Icc, norm_smul a (a⁻¹ • p), Real.norm_of_nonneg ha.le,
      mul_le_mul_iff_right₀ ha]
  simpa only [smul_inv_smul₀ ha.ne'] using h.symm

private theorem datedSpectatorScale_wave (x : Realized c) {a : ℝ} (ha : 0 < a)
    (n : ℕ) (U : x.H.E) :
    ∀ᵐ k ∂volume, ∀ s, x.F.wave n ((a : ℂ) • x.F.scaling a⁻¹ U) k s =
      (a : ℂ) * dilatedSector a⁻¹ (x.F.wave n U) k s := by
  have hMul := (fockSectorCoordinates x.F).wave_smul n (a : ℂ) (x.F.scaling a⁻¹ U)
  filter_upwards [hMul, conversion_scaling_wave ha n U] with k hScalar hScale s
  change x.F.wave n ((a : ℂ) • x.F.scaling a⁻¹ U) k =
    ((a : ℂ) • x.F.wave n (x.F.scaling a⁻¹ U)) k at hScalar
  simp only [hScalar, hScale, Pi.smul_apply, smul_eq_mul]

/-- Dilation transports the spectator cut to the physical annulus and
preserves the one-tensor support of the uncut column. -/
theorem datedSpectatorCut_physical (x : Realized c) {a : ℝ} (ha : 0 < a)
    (r R : ℝ) (U : x.H.E)
    (hs : ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 U k s ≠ 0 → spinTensorCount s = 1) :
    let u := (a : ℂ) • x.F.scaling a⁻¹ U
    datedSpectatorCut x (a*r) (a*R) u = (a : ℂ) • x.F.scaling a⁻¹ (datedSpectatorCut x r R U) ∧
      (∀ᵐ k ∂volume, ∀ s, x.F.wave 3 u k s ≠ 0 → spinTensorCount s = 1) := by
  intro u
  have hPull (n : ℕ) := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero ha.ne')
  constructor
  · apply wave_extensionality x.F
    intro n
    by_cases hn : n = 3
    · subst n
      filter_upwards [datedSpectatorCut_wave x (a*r) (a*R) u,
        datedSpectatorScale_wave x ha 3 U, datedSpectatorScale_wave x ha 3 (datedSpectatorCut x r R U),
        (hPull 3).ae (datedSpectatorCut_wave x r R U)] with k hCut hU hScaled hBase
      funext s
      have hBand : (∀ i, s i ≠ sc → ‖(a⁻¹ • k) i‖ ∈ Set.Icc r R) ↔
          (∀ i, s i ≠ sc → ‖k i‖ ∈ Set.Icc (a*r) (a*R)) := by
        simp only [Pi.smul_apply, datedSpectatorScale_mem ha]
      rw [hCut s, hScaled s]
      by_cases hb : ∀ i, s i ≠ sc → ‖(a⁻¹ • k) i‖ ∈ Set.Icc r R
      · rw [ite_eq_left (hBand.mp hb), hU s]
        simp only [dilatedSector, hBase s, ite_eq_left hb]
      · simp only [dilatedSector, hBase s, ite_eq_right hb, ite_eq_right (mt hBand.mpr hb), mul_zero]
    · filter_upwards [(datedSpectatorCut_spec x (a*r) (a*R) u).2 n hn,
        datedSpectatorScale_wave x ha n (datedSpectatorCut x r R U),
        (hPull n).ae ((datedSpectatorCut_spec x r R U).2 n hn)] with k hCut hScaled hBase
      have hZero : x.F.wave n (datedSpectatorCut x r R U) (a⁻¹ • k) = 0 := hBase
      funext s
      simp only [hCut, hScaled s, dilatedSector, hZero, Pi.zero_apply, mul_zero]
  · filter_upwards [datedSpectatorScale_wave x ha 3 U, (hPull 3).ae hs] with k hw hk s hne
    change x.F.wave 3 ((a : ℂ) • x.F.scaling a⁻¹ U) k s ≠ 0 at hne
    exact hk s fun hZero => hne (by simp only [hw s, dilatedSector, hZero, mul_zero])

/-- Every occupied leg of the dilated tensor trial lies in the physical
annulus corresponding to its initial Cartesian support. -/
theorem datedTensorTrial_support (p : Packets x) {a r R : ℝ} (ha : 0 < a)
    {v : Sector 3} (hv : Ordered (cartesian c v)) (ht : TensorTriple v)
    (hb : ∀ᵐ k ∂volume, cartesian c v k ≠ 0 → ∀ i, ‖k i‖ ∈ Set.Icc r R) :
    x.F.number.P {3} (p.trial a v) = p.trial a v ∧
      ∀ᵐ k ∂volume, ∀ s, x.F.wave 3 (p.trial a v) k s ≠ 0 →
        ∀ i, s i ≠ sc ∧ ‖k i‖ ∈ Set.Icc (a*r) (a*R) := by
  refine ⟨(fastShift_trial_waves p ha hv).1, ?_⟩
  rw [fastConversion_trial_dilate p ha v hv]
  have hPull := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 3))
    (inv_ne_zero ha.ne')
  have hBand (σ : Equiv.Perm (Fin 3)) : ∀ᵐ k ∂volume,
      cartesian c v ((a⁻¹ • k) ∘ σ) ≠ 0 → ∀ i, ‖((a⁻¹ • k) ∘ σ) i‖ ∈ Set.Icc r R :=
    hPull.ae ((shell_perm_preserving σ).quasiMeasurePreserving.ae hb)
  filter_upwards [conversion_scaling_wave ha 3 (p.inject 3 v), hPull.ae (p.same 3 v hv),
    ae_all_iff.mpr hBand] with k hk hRead hBands s hne i
  have hAt : x.F.wave 3 (p.inject 3 v) (a⁻¹ • k) = symmetrize (cartesian c v) (a⁻¹ • k) := hRead
  have hSum : (∑ σ : Equiv.Perm (Fin 3), cartesian c v ((a⁻¹ • k) ∘ σ) (s ∘ σ)) ≠ 0 := by
    intro hZero
    apply hne
    simp only [hk, dilatedSector, hAt, symmetrize, hZero, zero_div, mul_zero]
  obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hSum
  have hSlot : cartesian c v ((a⁻¹ • k) ∘ σ) ≠ 0 := fun hZero => hσ (congrFun hZero _)
  refine ⟨?_, (datedSpectatorScale_mem ha (k i)).mp ?_⟩
  · intro hScalar
    apply hσ
    have hZero := ht (c.hbar • ((a⁻¹ • k) ∘ σ)) (s ∘ σ) ⟨σ.symm i, by
      simpa only [Function.comp_apply, Equiv.apply_symm_apply] using hScalar⟩
    simp only [cartesian, hZero, zero_div]
  · simpa only [Function.comp_apply, Equiv.apply_symm_apply, Pi.smul_apply] using
      hBands σ hSlot (σ.symm i)

end QG.Scalar.Scattering
