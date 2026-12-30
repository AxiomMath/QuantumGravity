import QG.Boson.Diagonal
import QG.Boson.FreeFlight
import QG.Boson.LegActions
import QG.Witness.SpectralStock
import QG.Scalar.Geometry.Normalization.PriorGaussianProduct

/-! The spectral energy law under the actual Fock dilation. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace Classical ENNReal

namespace QG.Scalar.Geometry.PriorGaussian
open ScalarModel Boson Recognition

variable {H : Hilbert} {ħ : ℝ}

private def fockCoordinates {hbar : ℝ} (F : Fock H hbar) : Boson.Sectors H :=
  ⟨F.wave, F.valid, F.inner, F.full⟩

/-- Bounded functions of the realized Fock energy multiply each Cartesian wave. -/
private theorem energy_bounded_wave {hbar : ℝ} (F : Fock H hbar) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (n : ℕ) (v : H.E) :
    ∀ᵐ k ∂volume, F.wave n (F.energy.bounded f v) k = f (freeTotal hbar k).1 • F.wave n v k := by
  let S := fockCoordinates F
  let q (i : Boson.WaveIndex) (k : Shell i.1) := (freeTotal hbar k).1
  have hq (i : Boson.WaveIndex) : Measurable (q i) :=
    measurable_fst.comp ((Boson.ShellObservable.charge hbar).measurable i.1)
  have hp (B : Set ℝ) (hB : MeasurableSet B) (w : H.E) (i : Boson.WaveIndex) :
      ∀ᵐ k ∂Boson.waveMeasure i,
        S.coordinate i (F.energy.P B w) k = if q i k ∈ B then S.coordinate i w k else 0 := by
    rw [F.totalEnergy B hB]
    filter_upwards [F.particles (Prod.fst ⁻¹' B) (measurable_fst hB) i.1 w,
      S.coordinate_ae i (F.charge.P (Prod.fst ⁻¹' B) w), S.coordinate_ae i w] with k hk hu hv
    rw [hu]
    by_cases h : q i k ∈ B
    · rw [ite_eq_left h, hv]
      rw [ite_eq_left (show freeTotal hbar k ∈ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right h]
      rw [ite_eq_right (show freeTotal hbar k ∉ Prod.fst ⁻¹' B from h)] at hk
      exact congrFun hk i.2
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun k hk => funext hk
  filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hp hf v ⟨n, i⟩,
    S.coordinate_ae ⟨n, i⟩ (F.energy.bounded f v), S.coordinate_ae ⟨n, i⟩ v] with k hk hu hv
  exact hu.symm.trans (hk.trans (congrArg (f (freeTotal hbar k).1 * ·) hv))

private theorem fock_energy_wave_coherent (F : Fock H ħ) (t : ℝ)
    {f : Amp} (hf : Amplitude f) :
    F.energy.bounded (wave t) (F.expVec f) = F.expVec (freeFlight (-t * ħ) f) := by
  let S : Sectors H := ⟨F.wave, F.valid, F.inner, F.full⟩
  apply S.ext
  intro n
  change F.wave n (F.energy.bounded (wave t) (F.expVec f)) =ᵐ[volume]
    F.wave n (F.expVec (freeFlight (-t * ħ) f))
  filter_upwards [energy_bounded_wave F (waveBB t) n (F.expVec f),
    F.exponential f hf n, F.exponential _ (freeFlight_valid (-t * ħ) hf) n]
    with k h hk hFlight
  rw [h, hk, hFlight]
  funext i
  have hPhase : wave t (freeTotal ħ k).1 =
      ∏ j, Complex.exp (-Complex.I * (((-t * ħ) * ‖k j‖ : ℝ) : ℂ)) := by
    rw [wave, freeTotal_time, Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum,
      Complex.exp_sum]
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    congr 1
    ring
  simp only [Pi.smul_apply, smul_eq_mul, exponentialSector, freeFlight,
    Finset.prod_mul_distrib, hPhase, mul_div_assoc]

/-- The bounded positive-frequency phase transforms with inverse dilation. -/
theorem fock_energy_phase_scaling (F : Fock H ħ) {L : ℝ} (hL : 0 < L) (t : ℝ)
    (v : H.E) :
    F.energy.bounded (wave t) (F.scaling L v) =
      F.scaling L (F.energy.bounded (wave (L⁻¹ * t)) v) := by
  let U := (F.scaling L).toContinuousLinearEquiv.toContinuousLinearMap
  let T := (F.energy.bounded (wave t)).comp U -
    U.comp (F.energy.bounded (wave (L⁻¹ * t)))
  have hGen : Submodule.span ℂ (F.expVec '' {f | Amplitude f}) ≤ T.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, rfl⟩
    change F.energy.bounded (wave t) (F.scaling L (F.expVec f)) -
      F.scaling L (F.energy.bounded (wave (L⁻¹ * t)) (F.expVec f)) = 0
    rw [sub_eq_zero, F.scalingLaw L hL f hf,
      fock_energy_wave_coherent F t (dilate_valid hL hf), fock_energy_wave_coherent F _ hf,
      F.scalingLaw L hL _ (freeFlight_valid _ hf)]
    congr 1
    funext k i
    have hm : (-(L⁻¹ * t) * ħ) * ‖L • k‖ = (-t * ħ) * ‖k‖ := by
      rw [norm_smul, Real.norm_of_nonneg hL.le]
      field_simp [hL.ne']
    simp only [freeFlight, dilate, hm]
    ring
  have hK := Submodule.topologicalClosure_minimal _ hGen T.isClosed_ker
  have hv : v ∈ (Submodule.span ℂ (F.expVec '' {f | Amplitude f})).topologicalClosure := by
    rw [← SetLike.mem_coe, Submodule.topologicalClosure_coe, F.total.closure_eq]
    exact mem_univ _
  exact sub_eq_zero.mp (hK hv)

/-- The complete free-energy law is pushed forward by multiplication by `L⁻¹`. -/
theorem fock_energy_law_scaling (F : Fock H ħ) {L : ℝ} (hL : 0 < L) (v : H.E) :
    F.energy.law (F.scaling L v) = (F.energy.law v).map (L⁻¹ * ·) := by
  let := F.energy.finite v
  let := F.energy.finite (F.scaling L v)
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_map_mul, ← waveChar, ← waveChar, ← boundedDiag _ (waveBB _),
    ← boundedDiag _ (waveBB _), fock_energy_phase_scaling F hL, (F.scaling L).inner_map_map]

/-- The same exact law holds for every normal density under physical dilation. -/
theorem fock_state_energy_law_scaling (F : Fock H ħ) {L : ℝ} (hL : 0 < L)
    (ρ : State H) :
    (Measure.sum fun i => F.energy.law (F.scaling L (ρ.vec i))) =
      (Witness.stateLaw ρ F.energy).map (L⁻¹ * ·) := by
  ext s hs
  have hm : Measurable (L⁻¹ * · : ℝ → ℝ) := by fun_prop
  rw [Measure.sum_apply _ hs, Measure.map_apply hm hs, Witness.stateLaw,
    Measure.sum_apply _ (hm hs)]
  apply tsum_congr
  intro i
  rw [fock_energy_law_scaling F hL, Measure.map_apply hm hs]


/-- Absolute free-energy moments have the exact dilation factor, including when
the moment is infinite. -/
theorem fock_energy_absMoment_scaling (F : Fock H ħ) (C : Submodule ℂ RealFrameAmbient)
    (ρ : Density (fockCarrier F C)) {L : ℝ} (hL : 0 < L) (j : ℕ) :
    (∫⁻ e : ℝ, ENNReal.ofReal (|e| ^ j)
      ∂Witness.stateLaw (installCarrierDensity F C ρ L) F.energy) =
      ENNReal.ofReal (L⁻¹ ^ j) * ∫⁻ e : ℝ, ENNReal.ofReal (|e| ^ j)
        ∂Witness.stateLaw (installCarrierDensity F C ρ 1) F.energy := by
  let σ : State H := installCarrierDensity F C ρ 1
  have hOne (v : H.E) : F.scaling 1 v = v := by
    have hD : F.scaling 1 = LinearIsometryEquiv.refl ℂ H.E := by
      let family (f : {f : Amp // Amplitude f}) := F.expVec f
      have hFam : Set.range family = F.expVec '' {f | Amplitude f} := by
        ext y
        exact ⟨fun ⟨f, h⟩ => ⟨f, f.property, h⟩,
          fun ⟨f, hf, h⟩ => ⟨⟨f, hf⟩, h⟩⟩
      have hTotal : Total family := (totalSpan family).mpr (hFam.symm ▸ F.total)
      apply unitaryOnTotal hTotal
      rintro ⟨f, hf⟩
      change F.scaling 1 (F.expVec f) = F.expVec f
      rw [F.scalingLaw 1 zero_lt_one f hf]
      congr 1
      funext k i
      simp [dilate]
    rw [hD]
    rfl
  have hρ (i : ℕ) : σ.vec i = (ρ.vec i : H.E) := hOne _
  have hLaw : Witness.stateLaw (installCarrierDensity F C ρ L) F.energy =
      (Witness.stateLaw σ F.energy).map (L⁻¹ * ·) := by
    have h := fock_state_energy_law_scaling F hL σ
    simpa only [hρ, Witness.stateLaw, installCarrierDensity] using h
  have hm : Measurable (fun e : ℝ => ENNReal.ofReal (|e| ^ j)) := by fun_prop
  rw [hLaw, lintegral_map hm (by fun_prop)]
  simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hL.le), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hL.le) _)]
  exact lintegral_const_mul _ hm


end QG.Scalar.Geometry.PriorGaussian
