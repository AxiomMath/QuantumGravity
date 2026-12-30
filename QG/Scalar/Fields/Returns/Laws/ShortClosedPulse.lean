import QG.Scalar.Fields.Returns.Laws.ReturnWaveDensity

/-! A forward two-kick closing pulse realizes its initial quadratic force
in the completed physical energy coordinates as the wait shrinks. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem vacuumGradientSecond_diagonal (G : Phase → Phase) (v : Phase) :
    vacuumGradientSecond G v = mixedVacuumGradient G v v := by
  unfold vacuumGradientSecond
  have h : (fun _ : Fin 2 => v) = ![v, v] := by
    funext i
    fin_cases i <;> rfl
  rw [h, iteratedFDeriv_two_apply]
  rfl

private theorem vacuumGradientSecond_smul' (G : Phase → Phase) (a : ℝ) (v : Phase) :
    vacuumGradientSecond G (a • v) = a ^ 2 • vacuumGradientSecond G v := by
  simp only [vacuumGradientSecond_diagonal, mixedVacuumGradient, map_smul,
    smul_apply, smul_smul, pow_two]

private theorem realTwo_nsmul (v : Phase) : (2 : ℕ) • v = (2 : ℝ) • v := by
  simp [two_smul]

private theorem quarter_twice (v : Phase) : (4 : ℝ)⁻¹ • ((2 : ℕ) • v) = (2 : ℝ)⁻¹ • v := by
  rw [realTwo_nsmul, smul_smul]
  norm_num

private theorem quarter_normalized_twice (T : ℝ) (F : ℝ → Phase) :
    (4 : ℝ)⁻¹ • (T⁻¹ • ∫ s in 0..T, (2 : ℕ) • F s) =
      (2 : ℝ)⁻¹ • (T⁻¹ • ∫ s in 0..T, F s) := by
  simp only [realTwo_nsmul, intervalIntegral.integral_smul, smul_smul]
  congr 1
  ring

private def normalizedForce {c : Constants} (G : Phase → Phase) (z : Label) (T : ℝ) : Phase :=
  (2 : ℝ)⁻¹ • (T⁻¹ • ∫ s in 0..T, flightSpeed (T-s) (vacuumGradientSecond G
    (coordinates 2 (freeFlight s (energyData c z)))))

private theorem normalizedForce_tendsto {c : Constants} (G : Phase → Phase) {z : Label}
    (hz : Annular (amplitude c.hbar z)) :
    Tendsto (normalizedForce (c := c) G z) (𝓝[≠] 0)
      (𝓝 ((2 : ℝ)⁻¹ • flightSpeed 0 (vacuumGradientSecond G (coordinates 2 (energyData c z))))) := by
  unfold normalizedForce
  simpa only [← vacuumGradientSecond_diagonal, quarter_normalized_twice, quarter_twice]
    using (mixedReturn_short_wait G hz hz).const_smul ((4 : ℝ)⁻¹)

private theorem annular_real_smul {c : Constants} (a : ℝ) {z : Label}
    (hz : Annular (amplitude c.hbar z)) : Annular (amplitude c.hbar (a • z)) := by
  rw [amplitude_smul_label]
  obtain ⟨hA, hC, l, u, hl, hlu, hsupport⟩ := hz
  refine ⟨amplitude_smul (a : ℂ) hA, fun i n => ?_, l, u, hl, hlu, fun k hk => ?_⟩
  · change ContDiff ℝ n (fun k => (a : ℂ) • amplitude c.hbar z k i)
    exact (contDiff_const (c := (a : ℂ))).smul (hC i n)
  · simp [hsupport k hk]

private theorem scalar_real_smul {c : Constants} (a : ℝ) {z : Label}
    (hz : ScalarOnly (amplitude c.hbar z)) : ScalarOnly (amplitude c.hbar (a • z)) := by
  rw [amplitude_smul_label]
  filter_upwards [hz] with k hk i j
  simp [hk i j]

private theorem freeFlight_real_smul (s a : ℝ) (v : Amp) :
    freeFlight s (a • v) = a • freeFlight s v := by
  funext k i
  simp only [freeFlight, Pi.smul_apply, Complex.real_smul]
  ring

private theorem coordinates_free_label_smul {c : Constants} (s a : ℝ) (z : Label) :
    coordinates 2 (freeFlight s (energyData c (a • z))) =
      a • coordinates 2 (freeFlight s (energyData c z)) := by
  rw [energyData_smul, freeFlight_real_smul,
    coordinates_smul _ (freeFlight_X s (Canonical.CarrierLabels.smoothLabels c z 2))]

/-- The initial quadratic Hamiltonian force, measured in the same order-zero
energy coordinates used by the canonical return-wave theorem. -/
def initialClosingForce {c : Constants} {x : Realized c}
    (B : Canonical.Background x) (z : Label) : Phase :=
  (2 : ℝ)⁻¹ • flightSpeed 0 (iteratedDeriv 2 (fun b : ℝ =>
    coordinates 2 (B.grad (b • energyData c z))) 0)

/-- At any prescribed small positive maximum duration, a single physical
closing pair can approximate the initial force to arbitrary accuracy. The
first label is scaled by the inverse square root of the chosen duration. -/
theorem closingPulse_approx_initial_force {c : Constants} {x : Realized c}
    (B : Canonical.Background x) {z : Label} (hz : Annular (amplitude c.hbar z))
    {τ ε : ℝ} (hτ : 0 < τ) (hε : 0 < ε) :
    ∃ d r, 0 < duration d ∧ duration d < τ ∧ Forward d ∧ closing c d ∧
      (ScalarOnly (amplitude c.hbar z) → scalarList c d) ∧ Canonical.ReturnWave B d r ∧
      ‖coordinates 0 (toEnergy c r) - initialClosingForce B z‖ < ε := by
  obtain ⟨G, hG, hGeq, hGid⟩ := vacuum_gradient_extension B
  have ht := normalizedForce_tendsto G hz
  rw [vacuumGradientSecond_eq_ray B hG hGeq (Canonical.CarrierLabels.smoothLabels c z 2)] at ht
  change Tendsto (normalizedForce (c := c) G z) (𝓝[≠] (0 : ℝ))
    (𝓝 (initialClosingForce B z)) at ht
  have hsub : 𝓝[Ioi (0 : ℝ)] 0 ≤ 𝓝[≠] (0 : ℝ) :=
    nhdsWithin_mono _ fun _ hy => ne_of_gt hy
  have hnear : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] 0,
      ‖normalizedForce (c := c) G z δ - initialClosingForce B z‖ < ε :=
    ((Metric.tendsto_nhds.mp ht) ε hε).filter_mono hsub |>.mono (by
      intro δ hδ
      simpa only [dist_eq_norm] using hδ)
  have hpos : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] 0, 0 < δ := self_mem_nhdsWithin
  have hsmall : ∀ᶠ δ in 𝓝[Ioi (0 : ℝ)] 0, δ < τ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hτ)
  obtain ⟨δ, hδ, hδτ, hδnorm⟩ := (hpos.and (hsmall.and hnear)).exists
  let a := (Real.sqrt δ)⁻¹
  let z' := a • z
  have hz' : Annular (amplitude c.hbar z') := annular_real_smul a hz
  let d := closingPulse c δ z' hz'
  have hd := closingPulse_closing c δ z' hz'
  obtain ⟨r, hr⟩ := returnWave_of_closing B d hd
  have hcoeff := closingPulse_returnWave_coefficient B hG hGeq hGid δ z' hz' hr
  have hscale : a ^ 2 = δ⁻¹ := by
    dsimp [a]
    rw [inv_pow, Real.sq_sqrt hδ.le]
  have hsource (s : ℝ) :
      flightSpeed (δ-s) (vacuumGradientSecond G (coordinates 2 (freeFlight s (energyData c z')))) =
        δ⁻¹ • flightSpeed (δ-s) (vacuumGradientSecond G
          (coordinates 2 (freeFlight s (energyData c z)))) := by
    dsimp only [z']
    rw [coordinates_free_label_smul, vacuumGradientSecond_smul', hscale, map_smul]
  simp only [hsource, intervalIntegral.integral_smul] at hcoeff
  refine ⟨d, r, ?_, ?_, closingPulse_forward c hδ.le z' hz', hd,
    fun hs => closingPulse_scalarList c δ z' hz' (scalar_real_smul a hs), hr, ?_⟩
  · simpa only [d, closingPulse_duration] using hδ
  · simpa only [d, closingPulse_duration] using hδτ
  · rwa [hcoeff]

end QG.Scalar.Fields
