import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyPositionGraph
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalMaskedFillingInterior
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredAngularFourierList
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.LargeBodyReads

/-! Feed the exact stored, hard and masked filling tails into the same Cartesian test. -/

noncomputable section
open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical FourierTransform ENNReal InnerProductSpace Topology ContDiff

namespace QG.Scalar.Microscopic.PhysicalHighBodyFactorTails

open QG.Canonical.BodyPlacement (Hard Partner Supported nearestScale)
open QG.Scalar.Binding.PressureFillingOccupationLocalization (test)
open PhysicalMaskedFillingCutGraph (length_pos)
open PhysicalHighBodyPositionGraph (test_of_graph)
open PhysicalFillingExterior (positionCoefficient exteriorMass exteriorShell test_exteriorMass)
open PhysicalFillingRestored (integrable_of_energy restored_exteriorMass_le)
open PhysicalFillingWindowTransfer (restore_supported)
open PhysicalFourierRepresentative (physicalPosition physicalPosition_integral physicalPosition_exterior
  radiusScale)
open StoredPartnerColumns (count)
open StoredAngularEnvelopeJets (envelope)
open StoredAngularProfiles (wave wave_smooth wave_compact)
open QG.Scalar.Binding (vacancyScalarSector vacancyScalarSpin vacancyFock_pairing)
open private pair_integrand from QG.Scalar.BlackHoles.Microscopic.AngularPacking.StoredPartnerColumns
open private toShell toShell_preserving from QG.Canonical.RadialDelay
open private common_displacement_small from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHardShellInterior
open private inverseFourier_measurable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingExterior
open private restore_integrable from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalFillingOrbit
open private shell_integral_memLp from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalHighBodyPositionGraph

variable {c : Constants} (x : Realized c)

private theorem test_mass (n : ℕ) (R : ℝ) (v : x.H.E)
    (hInt : ∀ σ : Spins n, Integrable (fun k => x.F.wave n v k σ)) :
    ENNReal.ofReal (‖test x (length_pos x) R n v‖^2) =
      exteriorMass R (positionCoefficient x n v) := by
  have hT := test_exteriorMass x (length_pos x) n R v hInt
  rwa [mul_comm c.length, mul_div_cancel_right₀ _ (length_pos x).ne'] at hT

theorem test_radius_mono {v : x.H.E} {n : ℕ} {R R' : ℝ} (hR : R ≤ R')
    (hInt : ∀ σ : Spins n, Integrable (fun k => x.F.wave n v k σ)) :
    ‖test x (length_pos x) R' n v‖ ≤ ‖test x (length_pos x) R n v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [test_mass x n R' v hInt, test_mass x n R v hInt]
  exact Finset.sum_le_sum fun _ _ => lintegral_mono_set fun _ ⟨i, hi⟩ => ⟨i, hR.trans hi⟩

/-- The sealed masked filling graph implies the literal translated chart test
at its original aperture. This uses the equality of the installed coherent
column with the normalized masked product and its bounded-energy support. -/
theorem masked_test_of_graph {v : x.H.E} {n : ℕ} (hn : 0 < n) {E R δ : ℝ}
    (hδ : 0 ≤ δ) (hSupport : Supported x v (fun _ k _ => Body.energy c k ≤ E))
    (hGraph : ∃ z : ∀ m, Spins m → Shell m → ℂ,
      (∀ m σ, positionWave c (fun k => x.F.wave m v k σ) (z m σ)) ∧
      (∑' m, ∫⁻ y in exteriorShell m R,
        ∑ σ, ENNReal.ofReal ((1+(m:ℝ))^(2*(0:ℕ))*‖z m σ y‖^2)) ≤ ENNReal.ofReal (δ^2)) :
    ‖test x (length_pos x) R n v‖ ≤ δ := by
  exact test_of_graph hn R hδ (integrable_of_energy x (hSupport n))
    (by simpa only [Nat.mul_zero, pow_zero, one_mul] using hGraph)

/-- The eight-leg reference shell is the one from the original hard
supplier, with its exact ordinary mean and its common translation. -/
theorem exists_hard_test_family (b : Radius) {τ C : ℝ}
    (hτ : 0 < τ) (hτ' : τ < 1) (hC : 0 < C) :
    ∃ v : ℝ → x.H.E, (∀ m > 0, Hard x b m τ C (v m)) ∧
      ∀ η N : ℝ, 0 < η → 0 < N → ∀ᶠ m : ℝ in atTop,
        ∀ s : IdleLaw.Setting, threshold s ≤ m →
        ∀ X : Space3, ‖X‖ ≤ (r s.1)^(1/4:ℝ) →
        ‖test x (length_pos x) ((b.b+η)*m) 8 (restore x 0 X (v m))‖ ≤ m^(-N) := by
  obtain ⟨v, hv, hGraph⟩ := PhysicalHardShellInterior.exists_hard_interior_family x b hτ hτ' hC
  refine ⟨v, hv, fun η N hη hN => ?_⟩
  filter_upwards [hGraph η N hη hN 0, eventually_gt_atTop (0 : ℝ)] with m hG hm
  intro s ht X hX
  have hs := restore_supported x (LargeBodyReads.hard_support (hv m hm)) X
  have hInt : ∀ σ : Spins 8, Integrable (fun k => x.F.wave 8 (restore x 0 X (v m)) k σ) :=
    integrable_of_energy x ((hs 8).mono fun _ hk σ hn =>
      show Body.energy c _ ≤ m+C*m^(-1+τ) from
        (sub_le_iff_le_add.mp ((le_abs_self _).trans ((le_add_of_nonneg_right
          (norm_nonneg _)).trans (hk σ hn).2.2))).trans_eq (add_comm _ _))
  have h := hG s ht X hX (fun _ => 1) (by simp)
  exact test_of_graph (by decide) _ (by positivity) hInt
    (by simpa only [Fin.sum_univ_one, one_smul, Nat.mul_zero, pow_zero, one_mul, exteriorShell] using h)

/-- A unit stored column with the exact normalized scalar coefficient is
the single-sector realization of that coefficient. -/
theorem stored_single_sector {s : IdleLaw.Setting} {e m τ C : ℝ} {odd : Bool}
    (G : StoredPartnerColumns.Profile c s e m τ C odd) {v : x.H.E}
    (hNorm : ‖v‖ = 1) (hWave : x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn) :
    ∀ n, n ≠ count odd → x.F.wave n v =ᵐ[volume] 0 := by
  obtain ⟨u, hu, hU, hOff⟩ := G.exists_column x
  have hPair : ⟪v, u⟫_ℂ = 1 := by
    rw [StoredPartnerColumns.same_sector_inner hWave hU hOff]
    simp_rw [← Complex.star_def, pair_integrand]
    rw [integral_complex_ofReal, G.unit, Complex.ofReal_one]
  have hvu : v = u := by
    have hSq := norm_sub_sq (𝕜 := ℂ) v u
    rw [hNorm, hu.1, hPair] at hSq
    norm_num at hSq
    exact sub_eq_zero.mp hSq
  simpa only [hvu] using hOff

theorem stored_position_test {s : IdleLaw.Setting} {e m τ C : ℝ} {odd : Bool}
    (G : StoredPartnerColumns.Profile c s e m τ C odd) {v : x.H.E}
    (hWave : x.F.wave (count odd) v =ᵐ[volume] vacancyScalarSector G.fn)
    (X : Space3) {R₀ R ε : ℝ} (hε : 0 ≤ ε) (hMargin : R₀ + ‖X‖ ≤ R)
    (hTail : (∫ p in StoredAngularFourierMoment.exterior (radiusScale c * R₀),
      ‖StoredAngularFourierMoment.positionWave G.fn p‖^2) ≤ ε^2) :
    ‖test x (length_pos x) R (count odd) (restore x 0 X v)‖ ≤ ε := by
  let d := count odd
  let u (σ : Spins d) (k : Shell d) := if σ = vacancyScalarSpin d then G.fn k else 0
  have hW (σ : Spins d) : (fun k => x.F.wave d v k σ) =ᵐ[volume] u σ :=
    hWave.mono fun _ hk => (congrFun hk σ).trans rfl
  have hG : Integrable G.fn := G.smooth.continuous.integrable_of_hasCompactSupport G.compact
  have hInt (σ : Spins d) : Integrable (fun k => x.F.wave d v k σ) := by
    refine Integrable.congr ?_ (hW σ).symm
    by_cases hσ : σ = vacancyScalarSpin d
    · simpa only [u, hσ, ite_true] using hG
    · simp [u, hσ]
  have hIntX (σ : Spins d) : Integrable (fun k => x.F.wave d (restore x 0 X v) k σ) :=
    restore_integrable x v X σ (hInt σ)
  have hId (σ : Spins d) :
      positionCoefficient x d v σ = if σ = vacancyScalarSpin d then
        physicalPosition c (StoredAngularFourierMoment.positionWave G.fn) else 0 := by
    funext y
    change physicalPosition c (𝓕⁻ ((fun k : Shell d => x.F.wave d v k σ) ∘ toShell)) y = _
    rw [physicalPosition_integral]
    by_cases hσ : σ = vacancyScalarSpin d
    · rw [ite_eq_left hσ, StoredAngularFourierMoment.positionWave, physicalPosition_integral]
      congr 1
      apply integral_congr_ae
      filter_upwards [hW σ] with k hk
      rw [hk]
      simp only [u, hσ, ite_true]
      rfl
    · rw [ite_eq_right hσ, Pi.zero_apply, integral_eq_zero_of_ae, mul_zero]
      filter_upwards [hW σ] with k hk
      rw [hk]
      simp only [u, hσ, ite_false, mul_zero, Pi.zero_apply]
  have hMeas : Measurable (StoredAngularFourierMoment.positionWave G.fn) :=
    inverseFourier_measurable ((toShell_preserving d).integrable_comp_of_integrable hG)
  have hw : MemLp (StoredAngularFourierMoment.positionWave G.fn) 2 volume :=
    shell_integral_memLp hG (G.smooth.continuous.memLp_of_hasCompactSupport (μ := volume) G.compact)
  have hM : exteriorMass R₀ (positionCoefficient x d v) ≤ ENNReal.ofReal (ε^2) := by
    unfold exteriorMass
    rw [Finset.sum_eq_single (vacancyScalarSpin d)]
    · rw [hId, ite_eq_left rfl]
      change (∫⁻ y : Shell d in {y | ∃ j, R₀ ≤ ‖y j‖}, ENNReal.ofReal
        (‖physicalPosition c (StoredAngularFourierMoment.positionWave G.fn) y‖^2)) ≤ _
      rw [physicalPosition_exterior c hMeas,
        ← ofReal_integral_eq_lintegral_ofReal
          (hw.integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).integrableOn
          (Eventually.of_forall fun _ => sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hTail
    · intro σ _ hσ
      simp [hId σ, hσ]
    · simp
  have hRestore := restored_exteriorMass_le x (length_pos x) d R₀ R v hInt X
    (by rwa [mul_comm c.length, mul_div_cancel_right₀ _ (length_pos x).ne'])
  apply (sq_le_sq₀ (norm_nonneg _) hε).mp
  apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp
  rw [test_mass x d R _ hIntX]
  have hT := test_mass x d R₀ v hInt
  exact hRestore.trans (hT.trans_le hM)

end QG.Scalar.Microscopic.PhysicalHighBodyFactorTails
