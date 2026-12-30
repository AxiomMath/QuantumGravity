import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingCutGraph

/-! Recover the occupied-sector position test from the original Cartesian graph. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical FourierTransform ENNReal Topology InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalHighBodyPositionGraph

set_option maxHeartbeats 1200000

open QG.Canonical.RadialDelay (Position)
open PhysicalFillingExterior (positionCoefficient exteriorMass exteriorShell test_exteriorMass
  fillingPositionWave)
open QG.Canonical.BodyPlacement (Supported)
open PhysicalFillingRestored (integrable_of_energy)
open PhysicalFillingWindowTransfer (wave_off_of_supported)
open PhysicalHardShellTranslation (positionWave_zero_of_ae)
open PhysicalFourierRepresentative (physicalPosition physicalPosition_integral physicalPosition_exterior
  physicalPosition_memLp radiusScale)
open PhysicalMaskedFillingCutGraph (length_pos)
open QG.Scalar.Scattering (fourierInv_Lp_ae)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open private inverseFourier_measurable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingExterior
open private toShell toShell_preserving from QG.Canonical.RadialDelay

variable {c : Constants} {n : ℕ}

private def positionRepresentative (c : Constants) (f : Shell n → ℂ) : Shell n → ℂ :=
  physicalPosition c (𝓕⁻ (f ∘ toShell))

private theorem shell_integral_memLp {f : Shell n → ℂ} (h₁ : Integrable f)
    (h₂ : MemLp f 2 volume) : MemLp (𝓕⁻ (f ∘ toShell)) 2 volume := by
  let hFlat := h₂.comp_measurePreserving (toShell_preserving n)
  exact (Lp.memLp (𝓕⁻ (hFlat.toLp (f ∘ toShell)))).ae_eq
    (fourierInv_Lp_ae ((toShell_preserving n).integrable_comp_of_integrable h₁) hFlat)

private theorem square_enorm_eq_integral {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {f : E → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 2 μ ^ (2 : ℝ) = ∫⁻ y, ENNReal.ofReal (‖f y‖^2) ∂μ := by
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _) 2, ofReal_norm]
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal
      (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by simp : (2 : ℝ≥0∞) ≠ ∞) hf,
      ← ENNReal.rpow_mul]
  norm_num

private theorem positionRepresentative_enorm (hn : 0 < n) {f : Shell n → ℂ}
    (h₁ : Integrable f) (h₂ : MemLp f 2 volume) :
    eLpNorm (positionRepresentative c f) 2 volume = eLpNorm f 2 volume := by
  let w : Position n → ℂ := 𝓕⁻ (f ∘ toShell)
  have hw := shell_integral_memLp h₁ h₂
  have hMeas : Measurable w := inverseFourier_measurable
    ((toShell_preserving n).integrable_comp_of_integrable h₁)
  have hPhysical := physicalPosition_exterior c hMeas 0
  have hShell : {y : Shell n | ∃ j, (0 : ℝ) ≤ ‖y j‖} = univ := by
    ext y
    exact ⟨fun _ => mem_univ _, fun _ => ⟨⟨0, hn⟩, norm_nonneg _⟩⟩
  have hFlat : {y : Position n | ∃ j, radiusScale c * 0 ≤ ‖toShell y j‖} = univ := by
    ext y
    exact ⟨fun _ => mem_univ _, fun _ => ⟨⟨0, hn⟩, by simp⟩⟩
  rw [hShell, hFlat, Measure.restrict_univ, Measure.restrict_univ] at hPhysical
  have hE : eLpNorm (positionRepresentative c f) 2 volume = eLpNorm w 2 volume := by
    apply ENNReal.rpow_left_injective (by norm_num : (2 : ℝ) ≠ 0)
    change eLpNorm (physicalPosition c w) 2 volume ^ (2 : ℝ) = eLpNorm w 2 volume ^ (2 : ℝ)
    rw [square_enorm_eq_integral (physicalPosition_memLp c hw).aestronglyMeasurable,
      square_enorm_eq_integral hw.aestronglyMeasurable]
    exact hPhysical
  let h₂' := h₂.comp_measurePreserving (toShell_preserving n)
  let u := h₂'.toLp (f ∘ toShell)
  let v : Lp ℂ 2 (volume : Measure (Position n)) := 𝓕⁻ u
  have hv : ⇑v =ᵐ[volume] w := fourierInv_Lp_ae
    ((toShell_preserving n).integrable_comp_of_integrable h₁) h₂'
  calc
    _ = eLpNorm w 2 volume := hE
    _ = eLpNorm (⇑v) 2 volume := eLpNorm_congr_ae hv.symm
    _ = ‖v‖ₑ := (Lp.enorm_def v).symm
    _ = ‖u‖ₑ := by
      change ‖(Lp.fourierTransformₗᵢ (Position n) ℂ).symm u‖ₑ = _
      rw [← ofReal_norm, ← ofReal_norm, LinearIsometryEquiv.norm_map]
    _ = eLpNorm (f ∘ toShell) 2 volume := Lp.enorm_toLp _
    _ = _ := eLpNorm_comp_measurePreserving h₂.aestronglyMeasurable (toShell_preserving n)

private theorem positionRepresentative_sub {f g : Shell n → ℂ}
    (hf : Integrable f) (hg : Integrable g) :
    positionRepresentative c (f - g) = positionRepresentative c f - positionRepresentative c g := by
  funext y
  simp only [positionRepresentative, physicalPosition_integral, Pi.sub_apply, mul_sub]
  let A (k : Shell n) := cis (c.length * ∑ j, ⟪k j,y j⟫_ℝ)
  have hA (k : Shell n) : ‖A k‖ = 1 := by
    dsimp [A, cis]
    exact Complex.norm_exp_I_mul_ofReal _
  have hMul (u : Shell n → ℂ) (hu : Integrable u) : Integrable (fun k => A k * u k) := by
    apply hu.norm.mono'
    · exact (show Continuous A by dsimp [A, cis]; fun_prop).aestronglyMeasurable.mul hu.aestronglyMeasurable
    · exact ae_of_all _ fun k => by rw [norm_mul, hA, one_mul]
  rw [integral_sub (hMul f hf) (hMul g hg), mul_sub]

/-- On a positive occupied degree, the graph witness agrees with the
absolutely normalized Fourier integral whenever the momentum wave is integrable. -/
theorem positionWave_ae {f z : Shell n → ℂ} (hn : 0 < n) (hf : Integrable f)
    (h₂ : MemLp f 2 volume) (hz : positionWave c f z) :
    z =ᵐ[volume] positionRepresentative c f := by
  obtain ⟨g, hg, _, hG, hZ⟩ := hz
  let F := positionRepresentative (n := n) c
  have hRep (i : ℕ) : F (g i) = fun y => (((c.length/(2*Real.pi))^(3*n/2:ℝ) : ℝ) : ℂ) *
      ∫ k, cis (c.length*∑ j, ⟪k j,y j⟫_ℝ) * g i k :=
    funext (physicalPosition_integral c (g i))
  have hZ' : Tendsto (fun i => eLpNorm (F (g i) - z) 2 volume) atTop (𝓝 0) := by
    simpa only [hRep] using hZ
  have hMajor (i : ℕ) : eLpNorm (z - F f) 2 volume ≤
      eLpNorm (F (g i) - z) 2 volume + eLpNorm (g i - f) 2 volume := by
    rw [show z - F f = (z-F (g i))+(F (g i)-F f) by abel]
    refine (eLpNorm_add_le (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans_eq ?_
    rw [eLpNorm_sub_comm z, ← positionRepresentative_sub (hg i).1 hf,
      positionRepresentative_enorm hn ((hg i).1.sub hf) ((hg i).2.sub h₂)]
  have hlim : Tendsto (fun i => eLpNorm (F (g i) - z) 2 volume +
      eLpNorm (g i-f) 2 volume) atTop (𝓝 0) := by
    simpa only [zero_add] using hZ'.add hG
  have hzero := (le_of_tendsto_of_tendsto tendsto_const_nhds hlim
    (Eventually.of_forall hMajor)).antisymm bot_le
  exact ((eLpNorm_eq_zero_iff (by norm_num)).mp hzero).mono fun _ hk => sub_eq_zero.mp hk

/-- Extract the fixed-degree chart test from any order-zero number-graph witness. -/
theorem test_of_graph {x : Realized c} {v : x.H.E} (hn : 0 < n) (R : ℝ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hInt : ∀ σ : Spins n, Integrable (fun k => x.F.wave n v k σ))
    (h : ∃ z : ∀ m, Spins m → Shell m → ℂ,
      (∀ m σ, positionWave c (fun k => x.F.wave m v k σ) (z m σ)) ∧
      (∑' m, ∫⁻ y in exteriorShell m R, ∑ σ, ENNReal.ofReal (‖z m σ y‖^2)) ≤
        ENNReal.ofReal (δ^2)) : ‖test x (length_pos x) R n v‖ ≤ δ := by
  obtain ⟨z, hz, hMass⟩ := h
  have hAe (σ : Spins n) : z n σ =ᵐ[volume] positionCoefficient x n v σ :=
    positionWave_ae hn (hInt σ) ((x.F.valid n v).1 σ) (hz n σ)
  have hS : exteriorMass R (positionCoefficient x n v) ≤ ENNReal.ofReal (δ^2) := by
    unfold exteriorMass
    rw [← lintegral_finsetSum']
    · refine le_trans ?_ ((ENNReal.le_tsum n).trans hMass)
      apply le_of_eq
      apply lintegral_congr_ae
      filter_upwards [ae_restrict_of_ae (ae_all_iff.mpr hAe)] with y hy
      simp only [hy]
    · intro σ _
      obtain ⟨_, _, hMem, _, _⟩ := hz n σ
      exact (((hMem.aestronglyMeasurable.congr (hAe σ)).norm.aemeasurable.pow_const
        (2 : ℕ)).ennreal_ofReal).restrict
  rw [← show ENNReal.ofReal (‖test x (length_pos x) R n v‖^2) =
      exteriorMass R (positionCoefficient x n v) by
    have hT := test_exteriorMass x (length_pos x) n R v hInt
    rwa [mul_comm c.length, mul_div_cancel_right₀ _ (length_pos x).ne'] at hT] at hS
  exact (sq_le_sq₀ (norm_nonneg _) hδ).mp ((ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp hS)

/-- The sector chart test vanishes when the literal sector is absent. -/
theorem test_zero {x : Realized c} {v : x.H.E} (R : ℝ)
    (h : x.F.wave n v =ᵐ[volume] 0) : test x (length_pos x) R n v = 0 := by
  have hOff (σ : Spins n) : (fun k => x.F.wave n v k σ) =ᵐ[volume] 0 :=
    h.mono fun k hk => congrFun hk σ
  have hInt (σ : Spins n) : Integrable (fun k => x.F.wave n v k σ) :=
    (integrable_zero _ _ _).congr (hOff σ).symm
  have hPos (σ : Spins n) : positionCoefficient x n v σ = 0 := by
    funext y
    change positionRepresentative c (fun k => x.F.wave n v k σ) y = _
    rw [positionRepresentative, physicalPosition_integral, integral_eq_zero_of_ae]
    · simp
    · filter_upwards [hOff σ] with k hk
      simp only [hk, mul_zero, Pi.zero_apply]
  have hT := test_exteriorMass x (length_pos x) n R v hInt
  simp only [exteriorMass, hPos, Pi.zero_apply, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, ENNReal.ofReal_zero, lintegral_zero, Finset.sum_const_zero] at hT
  exact norm_eq_zero.mp (by simpa using (ENNReal.ofReal_eq_zero.mp hT))

/-- Assemble the graph exactly over the occupied finite set of degrees. -/
theorem graph_of_tests {x : Realized c} {v : x.H.E} {E R δ : ℝ} (D : Finset ℕ) (l : ℕ)
    (hSupport : Supported x v (fun m k _ => m ∈ D ∧ Body.energy c k ≤ E))
    (hTests : (∑ m ∈ D, ENNReal.ofReal
      (((1+(m:ℝ))^l * ‖test x (length_pos x) R m v‖)^2)) ≤ ENNReal.ofReal (δ^2)) :
    ∃ z : ∀ m, Spins m → Shell m → ℂ,
      (∀ m σ, positionWave c (fun k => x.F.wave m v k σ) (z m σ)) ∧
      (∑' m, ∫⁻ y in exteriorShell m R,
        ∑ σ, ENNReal.ofReal ((1+(m:ℝ))^(2*l)*‖z m σ y‖^2)) ≤ ENNReal.ofReal (δ^2) := by
  let z (m : ℕ) (σ : Spins m) : Shell m → ℂ :=
    if m ∈ D then positionCoefficient x m v σ else 0
  have hInt (m : ℕ) (σ : Spins m) : Integrable (fun k => x.F.wave m v k σ) :=
    integrable_of_energy x ((hSupport m).mono fun _ hk i hi => (hk i hi).2) σ
  have hOff (m : ℕ) (hm : m ∉ D) : x.F.wave m v =ᵐ[volume] 0 := by
    filter_upwards [hSupport m] with k hk
    exact funext fun σ => not_ne_iff.mp (fun hv => hm (hk σ hv).1)
  refine ⟨z, ?_, ?_⟩
  · intro m σ
    by_cases hm : m ∈ D
    · rw [show z m σ = positionCoefficient x m v σ from ite_eq_left hm]
      exact fillingPositionWave x m v σ (hInt m σ)
    · rw [show z m σ = 0 from ite_eq_right hm]
      exact positionWave_zero_of_ae ((hOff m hm).mono fun _ hk => congrFun hk σ)
  · rw [tsum_eq_sum (s := D) (fun m hm => by simp [z, hm])]
    refine le_trans (Finset.sum_le_sum fun m hm => le_of_eq ?_) hTests
    simp only [z, ite_eq_left hm, ENNReal.ofReal_mul (by positivity : 0 ≤ (1+(m:ℝ))^(2*l)),
      ← Finset.mul_sum, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hMass : (∫⁻ y in exteriorShell m R, ∑ σ,
        ENNReal.ofReal (‖positionCoefficient x m v σ y‖^2)) =
        ENNReal.ofReal (‖test x (length_pos x) R m v‖^2) := by
      have hT := test_exteriorMass x (length_pos x) m R v (hInt m)
      rw [mul_comm c.length, mul_div_cancel_right₀ _ (length_pos x).ne'] at hT
      rw [hT, exteriorMass, lintegral_finsetSum']
      intro σ _
      obtain ⟨_, _, hPos, _, _⟩ := fillingPositionWave x m v σ (hInt m σ)
      exact (hPos.aestronglyMeasurable.norm.aemeasurable.pow_const (2 : ℕ)).ennreal_ofReal.restrict
    rw [hMass, mul_pow, ← pow_mul, Nat.mul_comm l 2, ENNReal.ofReal_mul (by positivity)]

end QG.Scalar.Microscopic.PhysicalHighBodyPositionGraph
