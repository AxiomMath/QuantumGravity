import QG.Scalar.Scattering.Radial.OccupationRadialPhase
import QG.Scalar.Scattering.PairComparison.PairLossSupport

/-! Inverse dilation of a sharp two-particle wave on a compact support. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ENNReal

namespace QG.Scalar.Scattering
open ScalarModel

open private symmetrize_ae_congr symmetrize_ae_eq from QG.Scalar.Scattering.PairComparison.PairLossSupport

/-- A compact support bounds the physical Jacobian and allows the
invariant wave label to satisfy the unweighted square-integrability
condition in `supported`. -/
theorem softShift_label {c : Constants} {x : Realized c} (p : Packets x)
    {a : ℝ} (ha : 0 < a) {Q : Set (Shell 2)} (hQ : IsCompact Q)
    {u : x.H.E} (hn : x.F.number.P {2} u = u)
    (hs : ∀ᵐ k ∂volume, x.F.wave 2 u k ≠ 0 → a⁻¹ • (c.hbar • k) ∈ Q) :
    ∃ g : Sector 2, supported Q g ∧ Ordered (cartesian c g) ∧ p.trial a g = u := by
  let f := invariant c (x.F.wave 2 u)
  let g := rescalePacket a⁻¹ f
  let b := c.hbar⁻¹ * a
  have hb : b ≠ 0 := mul_ne_zero (inv_ne_zero c.quantum.ne') ha.ne'
  let J (k : Shell 2) : ℂ := ((a ^ 2 * jac c (a • k) : ℝ) : ℂ)
  have hJ : Continuous J := by unfold J jac; fun_prop
  obtain ⟨D, hD⟩ := hQ.bddAbove_image hJ.norm.continuousOn
  have hg (k : Shell 2) (i : Spins 2) : g k i = J k * x.F.wave 2 u (b • k) i := by
    simp only [g, f, rescalePacket, inv_inv, invariant, b, smul_smul, J,
      Complex.ofReal_mul, mul_assoc]
  have hScale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell 2)) hb
  have hSupp : ∀ᵐ k ∂volume, k ∉ Q → g k = 0 := by
    filter_upwards [hScale.ae hs] with k hk hkQ
    have hz : x.F.wave 2 u (b • k) = 0 := by
      by_contra h
      apply hkQ
      simpa only [b, mul_smul, smul_inv_smul₀ c.quantum.ne', inv_smul_smul₀ ha.ne'] using hk h
    funext i
    rw [hg, hz, Pi.zero_apply, mul_zero]
  have hOrd : Ordered g := by
    constructor
    · intro i
      have hcomp : MemLp (fun k : Shell 2 => x.F.wave 2 u (b • k) i) 2 volume := by
        apply MemLp.comp_of_map (g := fun k : Shell 2 => x.F.wave 2 u k i) _
          (measurable_const_smul b).aemeasurable
        rw [Measure.map_addHaar_smul volume hb]
        exact ((x.F.valid 2 u).1 i).smul_measure ENNReal.ofReal_ne_top
      refine hcomp.of_le_mul (c := max D 0) ?_ ?_
      · simp only [hg]
        exact (hJ.measurable.aemeasurable.mul hcomp.aemeasurable).aestronglyMeasurable
      · filter_upwards [hSupp] with k hk
        by_cases hkQ : k ∈ Q
        · rw [hg, norm_mul]
          exact mul_le_mul_of_nonneg_right ((hD (mem_image_of_mem _ hkQ)).trans
            (le_max_left _ _)) (norm_nonneg _)
        · rw [hk hkQ, Pi.zero_apply, norm_zero]
          exact mul_nonneg (le_max_right _ _) (norm_nonneg _)
    · filter_upwards [hScale.ae (x.F.valid 2 u).2.2] with k hk i j
      have hscreen := screen_of_smul hb (show
        Screen (b • k j) (fun s => x.F.wave 2 u (b • k) (Function.update i j s)) from hk i j)
      have heq : (fun s => g k (Function.update i j s)) =
          J k • (fun s => x.F.wave 2 u (b • k) (Function.update i j s)) :=
        funext fun s => hg k (Function.update i j s)
      rw [heq]
      exact Boson.screen_smul (J k) hscreen
  have hf : Ordered (cartesian c f) := ordered_cartesian_invariant_fock_wave c x.F 0 u
  refine ⟨g, ⟨hOrd, hSupp⟩, ordered_rescale c a⁻¹ (inv_pos.mpr ha) f hf, ?_⟩
  have hRound : rescalePacket a g = f := by
    funext k i
    simp only [g, rescalePacket, inv_inv, smul_inv_smul₀ ha.ne', ← mul_assoc,
      ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, Complex.ofReal_one, one_mul]
  rw [Packets.trial, hRound]
  apply wave_extensionality x.F
  intro m
  by_cases hm : m = 2
  · subst m
    exact (p.same 2 f hf).trans ((symmetrize_ae_congr
      (ae_cartesian_invariant c (x.F.wave 2 u))).trans (symmetrize_ae_eq (x.F.valid 2 u)))
  · have hmR : (m : ℝ) ≠ 2 := by exact_mod_cast hm
    have hzero : x.F.wave m u =ᵐ[volume] 0 := by
      change ∀ᵐ k ∂volume, x.F.wave m u k = 0
      simpa only [hn, mem_singleton_iff, ite_eq_right hmR] using
        x.F.count ({2} : Set ℝ) (measurableSet_singleton _) m u
    exact (p.others 2 f hf m (Ne.symm hm)).trans hzero.symm

end QG.Scalar.Scattering
