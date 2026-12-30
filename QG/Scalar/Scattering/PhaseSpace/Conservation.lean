import QG.Scalar.Scattering.PhaseSpace.Coarea
import QG.Scalar.Scattering.PhaseSpace.OpenRiesz
import QG.Scalar.Scattering.PhaseSpace.Submersion
import QG.Scalar.Scattering.Radial.Injections

/-! The physical conserving measures, with the normalization of the two on-shell
measures and the four-dimensional delta. These give actual packet witnesses. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Scattering
open ScalarModel

variable {n r s : ℕ}

theorem isOpen_massShell : IsOpen {p : Shell n | massShell p} := by
  simp only [massShell, ofPred_and, ofPred_forall]
  refine (isOpen_iInter_of_finite fun i => isOpen_ne_fun (continuous_apply i) continuous_const).inter
    (isOpen_lt continuous_const ?_)
  unfold invariantMass minkowski total nullVec
  fun_prop

theorem continuous_mismatch : Continuous (mismatch (r := r) (s := s)) := by
  unfold mismatch total nullVec
  fun_prop

theorem onShell_pos {p : Shell n} (hp : massShell p) : 0 < onShell p := by
  refine Finset.prod_pos fun i _ => ?_
  have hi := norm_pos_iff.mpr (hp.1 i)
  unfold legMeasure
  positivity

theorem onShell_nonneg (p : Shell n) : 0 ≤ onShell p := by
  refine Finset.prod_nonneg fun i _ => ?_
  unfold legMeasure
  positivity

theorem onShell_continuousAt {p : Shell n} (hp : massShell p) :
    ContinuousAt onShell p := by
  unfold ContinuousAt onShell
  refine tendsto_finsetProd Finset.univ (f := fun i (k : Shell n) => legMeasure (k i))
    (a := fun i => legMeasure (p i)) fun i _ => ?_
  have hi := norm_pos_iff.mpr (hp.1 i)
  have h : ContinuousAt (fun k : Shell n => (2 * Real.pi) ^ 3 * 2 * ‖k i‖) p :=
    continuousAt_const.mul (continuous_apply i).continuousAt.norm
  exact h.inv₀ (by positivity)

def shellDensity (z : Shell r × Shell s) : ℝ :=
  (2 * Real.pi) ^ 4 * onShell z.1 * onShell z.2

theorem shellDensity_nonneg (z : Shell r × Shell s) : 0 ≤ shellDensity z :=
  mul_nonneg (mul_nonneg (by positivity) (onShell_nonneg _)) (onShell_nonneg _)

theorem continuous_weighted {g : Shell r × Shell s → ℝ} (hg : Continuous g)
    (ht : ∀ z ∈ tsupport g, massShell z.1 ∧ massShell z.2) :
    Continuous (fun z => g z * shellDensity z) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  by_cases hz : z ∈ tsupport g
  · obtain ⟨hp, hq⟩ := ht z hz
    exact hg.continuousAt.mul ((continuousAt_const.mul
      ((onShell_continuousAt hp).comp continuousAt_fst)).mul
      ((onShell_continuousAt hq).comp continuousAt_snd))
  apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
  filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hz] with t ht'
  exact (congrArg (· * shellDensity t) ht').trans (zero_mul _)

def approximateConservation (r s : ℕ) (ε : ℝ) : Measure (Shell r × Shell s) :=
  volume.withDensity (fun z => ENNReal.ofReal (shellDensity z * deltaApprox ε (mismatch z)))

private theorem measurable_weight (ε : ℝ) : Measurable (fun z : Shell r × Shell s =>
    ENNReal.ofReal (shellDensity z * deltaApprox ε (mismatch z))) := by
  have h : Measurable (shellDensity (r := r) (s := s)) := by
    unfold shellDensity onShell legMeasure
    fun_prop
  exact (h.mul ((measurable_deltaApprox ε).comp continuous_mismatch.measurable)).ennreal_ofReal

theorem approximateConservation_integral (g : Shell r × Shell s → ℝ) (ε : ℝ) :
    (∫ z, g z ∂approximateConservation r s ε) =
      ∫ z, g z * shellDensity z * deltaApprox ε (mismatch z) := by
  rw [approximateConservation, integral_withDensity_eq_integral_toReal_smul
    (measurable_weight ε) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (mul_nonneg (shellDensity_nonneg z) (deltaApprox_nonneg _ _)),
    smul_eq_mul, mul_comm, mul_assoc]

private theorem volume_shell_pair_haar (r s : ℕ) :
    (volume : Measure (Shell r × Shell s)).IsAddHaarMeasure :=
  Measure.prod.instIsAddHaarMeasure (volume : Measure (Shell r)) (volume : Measure (Shell s))

theorem exists_conservation (r s : ℕ) : ∃ μ : Measure (Shell r × Shell s), Conservation μ := by
  let := volume_shell_pair_haar r s
  have : IsLocallyFiniteMeasure (volume : Measure (Shell r × Shell s)) :=
    Measure.prod.instIsLocallyFiniteMeasure (μ := (volume : Measure (Shell r)))
      (ν := (volume : Measure (Shell s)))
  let U : Set (Shell r × Shell s) := {z | massShell z.1 ∧ massShell z.2}
  let S : Set (Shell r × Shell s) := mismatch ⁻¹' {0}
  have hu : IsOpen U := (isOpen_massShell.preimage continuous_fst).inter
    (isOpen_massShell.preimage continuous_snd)
  have hs : IsClosed S := isClosed_singleton.preimage continuous_mismatch
  suffices ∃ ν : Measure (Shell r × Shell s), (∀ᵐ z ∂ν, z ∈ U ∩ S) ∧
      ∀ g : Shell r × Shell s → ℝ, Continuous g → HasCompactSupport g → tsupport g ⊆ U →
        Integrable g ν ∧ Tendsto (fun ε => ∫ z, g z ∂approximateConservation r s ε)
          (𝓝[>] 0) (𝓝 (∫ z, g z ∂ν)) by
    obtain ⟨ν, hν, hlim⟩ := this
    refine ⟨ν, ?_, ?_⟩
    · filter_upwards [hν] with z hz
      exact ⟨hz.1.1, hz.1.2, sub_eq_zero.mp hz.2⟩
    intro g hg hk ht
    obtain ⟨hi, hl⟩ := hlim g hg hk (fun z hz => ht z hz)
    refine ⟨hi, ?_⟩
    simpa only [approximateConservation_integral, shellDensity, mismatch, mul_assoc] using hl
  apply represent_limits_on_open _ hu hs
  · intro g hg hk ht
    have hc := continuous_weighted hg (fun z hz => ht hz)
    have hsub : tsupport (fun z => g z * shellDensity z) ⊆ U := tsupport_mul_subset_left.trans ht
    constructor
    · intro ε _
      rw [approximateConservation, integrable_withDensity_iff (measurable_weight ε)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      apply (delta_integrable (volume : Measure (Shell r × Shell s)) continuous_mismatch hc hk.mul_right ε).congr
      exact Eventually.of_forall fun z => by
        dsimp only
        rw [ENNReal.toReal_ofReal (mul_nonneg (shellDensity_nonneg z) (deltaApprox_nonneg _ _)),
          mul_assoc]
    simp_rw [approximateConservation_integral]
    apply delta_limit volume mismatch continuous_mismatch _ hc hk.mul_right
    exact fun z hz => mismatch_submersion z (hsub hz).1 (hsub hz).2
  · intro g _ hk _ hd
    simp_rw [approximateConservation_integral]
    exact delta_vanishes volume continuous_mismatch hk.mul_right
      (hd.mono_left tsupport_mul_subset_left)

def conservingMeasure (r s : ℕ) := (exists_conservation r s).choose

theorem conservingMeasure_spec (r s : ℕ) : Conservation (conservingMeasure r s) :=
  (exists_conservation r s).choose_spec

def packets {c : Constants} (x : Realized c) : Packets x :=
  packetsOfConservation x conservingMeasure (fun r s _ _ => conservingMeasure_spec r s)

theorem conservation_pos {μ : Measure (Shell r × Shell s)} (hμ : Conservation μ)
    (g : Shell r × Shell s → ℝ) (hg : Continuous g) (hk : HasCompactSupport g)
    (ht : ∀ z ∈ tsupport g, massShell z.1 ∧ massShell z.2)
    (hn : ∀ z, 0 ≤ g z) (x : Shell r × Shell s) (hx : total x.1 = total x.2)
    (hp : 0 < g x) : 0 < ∫ z, g z ∂μ := by
  let := volume_shell_pair_haar r s
  obtain ⟨h₁, h₂⟩ := ht x (subset_tsupport g hp.ne')
  obtain ⟨hc, hr⟩ := mismatch_submersion x h₁ h₂
  refine delta_limit_pos volume mismatch continuous_mismatch _ (continuous_weighted hg ht)
    hk.mul_right (fun z => mul_nonneg (hn z) (shellDensity_nonneg z)) x hc hr
    (sub_eq_zero.mpr hx) (mul_pos hp ?_) ?_
  · exact mul_pos (mul_pos (by positivity) (onShell_pos h₁)) (onShell_pos h₂)
  · simpa only [shellDensity, mismatch, mul_assoc] using (hμ.2 g hg hk ht).2

end QG.Scalar.Scattering
