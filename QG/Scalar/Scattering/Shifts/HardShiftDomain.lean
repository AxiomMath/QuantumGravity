import QG.Scalar.Scattering.Shifts.HardShiftCartesian
import QG.Scalar.Scattering.Radial.OccupationRadialValid

/-! Remove representative restrictions from the canonical raising domain
by the physical sample null-set transfer. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Scattering
open ScalarModel Canonical.HardShift

open private measurable_sector_representative measurable_invariant_component jac_pos_of_legs
  from QG.Scalar.Scattering.Radial.OccupationRestWaveLp
open private measurableSet_spinScreened from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private spectralNormalization from QG.Scalar.Scattering.Collision.Generators.OrdinaryCartesian

private theorem hardShift_cartesian_congr (c : Constants) {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) : cartesian c u =ᵐ[volume] cartesian c v := by
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) c.quantum.ne'
  filter_upwards [hScale.ae h] with k hk
  funext a
  simp only [cartesian, hk]

private theorem hardShift_invariant_congr (c : Constants) {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) : invariant c u =ᵐ[volume] invariant c v := by
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n))
    (inv_ne_zero c.quantum.ne')
  filter_upwards [hScale.ae h] with k hk
  funext a
  simp only [invariant, hk]

private theorem hardShift_ae_invariant_cartesian_volume (c : Constants) {n : ℕ} (u : Sector n) :
    invariant c (cartesian c u) =ᵐ[volume] u := by
  filter_upwards [ae_shell_leg_ne_zero n] with p hp
  funext i
  simp only [invariant, cartesian, smul_inv_smul₀ c.quantum.ne']
  exact mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp).ne')

private theorem hardShift_symmetricSector_congr {n : ℕ} {u v : Sector n}
    (h : u =ᵐ[volume] v) (hu : SymmetricSector u) : SymmetricSector v := by
  refine ⟨fun a => MemLp.ae_eq (h.mono fun _ hk => congrFun hk a) (hu.1 a), fun σ => ?_, ?_⟩
  · have hσ := (Boson.shell_perm_preserving σ).quasiMeasurePreserving.ae h
    filter_upwards [hσ, h, hu.2.1 σ] with k h₁ h₂ hsym a
    rw [← h₁, ← h₂]
    exact hsym a
  · filter_upwards [h, hu.2.2] with k hk hScreen a j
    rw [← hk]
    exact hScreen a j

theorem exists_hardShift_measurable_representative (c : Constants) {u : Sector 2}
    (hu : SymmetricSector (cartesian c u)) :
    ∃ v : Sector 2, u =ᵐ[volume] v ∧
      (∀ i, Measurable (fun p => v p i)) ∧ (∀ p, SpinScreened p (v p)) ∧
      (∫⁻ p, hardShiftSpinSquare v p ∂occupationSpectralMeasure 0) < ⊤ ∧
      SymmetricSector (cartesian c v) := by
  let f := cartesian c u
  obtain ⟨g, hg, hfg⟩ := measurable_sector_representative hu.1
  let E := {k : Shell 2 | SpinScreened k (g k)}
  let g' : Sector 2 := E.indicator g
  have hE : MeasurableSet E := measurableSet_spinScreened measurable_id hg
  have hgm (i : Spins 2) : Measurable (fun k => g' k i) := by
    have he : (fun k => g' k i) = E.indicator (fun k => g k i) := by
      funext k
      by_cases h : k ∈ E
      · simp only [g', indicator_of_mem h]
      · simp only [g', indicator_of_notMem h, Pi.zero_apply]
    rw [he]
    exact (hg i).indicator hE
  have hs (k : Shell 2) : SpinScreened k (g' k) := by
    change SpinScreened k (E.indicator g k)
    by_cases h : k ∈ E
    · rw [indicator_of_mem h]
      exact h
    · rw [indicator_of_notMem h]
      exact fun l _ => Boson.screen_zero (k l)
  have hfg' : f =ᵐ[volume] g' := by
    filter_upwards [hfg, hu.2.2] with p hp hscreen
    have hmem : p ∈ E := fun l i => hp ▸ hscreen i l
    change f p = E.indicator g p
    rw [indicator_of_mem hmem]
    exact hp
  let v := invariant c g'
  have huv := (hardShift_ae_invariant_cartesian_volume c u).symm.trans (hardShift_invariant_congr c hfg')
  have hv (i : Spins 2) := measurable_invariant_component c (hgm i)
  have hsc (p : Shell 2) : SpinScreened p (v p) :=
    spinScreened_const_mul _ ((spinScreened_smul_momenta_iff (inv_ne_zero c.quantum.ne')).mp (hs (c.hbar⁻¹ • p)))
  have hvalid := hardShift_symmetricSector_congr (hardShift_cartesian_congr c huv) hu
  refine ⟨v, huv, hv, hsc, ?_, hvalid⟩
  have ht : (∫⁻ p, ∑ i : Spins 2, ENNReal.ofReal (‖v p i‖^2) ∂occupationSpectralMeasure 0) < ⊤ := by
    rw [lintegral_finsetSum _ (fun i _ => ((hv i).norm.pow_const 2).ennreal_ofReal)]
    apply ENNReal.sum_lt_top.mpr
    intro i _
    rw [lintegral_hardShiftCartesian_sq c 0 (hv i)]
    apply ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    have hI := (memLp_two_iff_integrable_sq_norm (hvalid.1 i).aestronglyMeasurable).mp (hvalid.1 i)
    have hL := hI.hasFiniteIntegral
    rw [hasFiniteIntegral_iff_enorm] at hL
    simpa only [Real.enorm_eq_ofReal (sq_nonneg _)] using hL
  simpa only [hardShiftSpinSquare, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg ‖v _ i‖)] using ht

theorem hardShift_sample_ae_congr (c : Constants) {B : ℝ}
    (d : Canonical.HardShift.Data c B) {u v : Sector 2} (h : u =ᵐ[sectorMeasure 2] v) :
    ∀ᵐ k ∂(volume : Measure (Shell 3)), massShell k → d.mask (arguments k) ≠ 0 → ∀ i a,
      sample c k i a u =ᵐ[sampleMeasure] sample c k i a v := by
  let E : Set (Shell 2) := {p | u p ≠ v p}
  have hE : sectorMeasure 2 E = 0 := ae_iff.mp h
  have hP := ae_all_iff.mpr (d.pullNull E hE)
  filter_upwards [hP] with k hk hp hm i a
  filter_upwards [hk i hp hm] with z hz
  unfold sample
  split_ifs with hgood
  · have hs : u (incoming c k i z.1 z.2) = v (incoming c k i z.1 z.2) :=
      not_ne_iff.mp (hz hgood.1)
    simp only [hs]
  · rfl

theorem hardShiftData_domain (c : Constants) {B : ℝ} (hB : 0 < B)
    (hsmall : B ≤ c.mass / 2) {u : Sector 2}
    (hu : SymmetricSector (cartesian c u)) : Domain (hardShiftData c hB hsmall) u := by
  let d := hardShiftData c hB hsmall
  obtain ⟨v, huv, hv, hS, hF, hvalid⟩ := exists_hardShift_measurable_representative c hu
  have hD := hardShiftData_domain_of_measurable c hB hsmall hv hS hF hvalid
  have heq := (withDensity_absolutelyContinuous (volume : Measure (Shell 2))
    (fun p => ENNReal.ofReal (onShell p))).ae_le huv
  refine ⟨hu, ?_, ?_⟩
  · have hS := (withDensity_absolutelyContinuous (volume : Measure (Shell 3))
      (fun p => ENNReal.ofReal (onShell p))).ae_le (hardShift_sample_ae_congr c d heq)
    filter_upwards [hS, hD.2.1] with k hEq hI hk hm i a
    exact (hI hk hm i a).congr (hEq hk hm i a).symm
  · have h := Canonical.HardShift.raise_congr d heq
    exact hardShift_symmetricSector_congr (hardShift_cartesian_congr c h.symm) hD.2.2

end QG.Scalar.Scattering
