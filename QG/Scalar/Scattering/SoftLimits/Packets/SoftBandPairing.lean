import QG.Boson.Completion
import QG.Scalar.Scattering.Radial.OccupationPacketNorm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! The observed-band pairings are Cartesian Hilbert pairings. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate ENNReal InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel

open private AmbientSector packWave sectorRep sectorInner_rep from QG.Boson.Completion

/-- On a support separated from every zero leg, the Cartesian division
preserves componentwise square integrability. -/
theorem softBand_memLp_cartesian (c : Constants) {m : ℕ} {P : Set (Shell m)}
    {v : Sector m} (hv : supported P v) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (i : Spins m) :
    MemLp (fun k => cartesian c v k i) 2 volume := by
  have hs : Measurable (fun k : Shell m => c.hbar • k) := measurable_const_smul _
  have hraw : MemLp (fun k : Shell m => v (c.hbar • k) i) 2 volume := by
    have hmap : MemLp (fun p : Shell m => v p i) 2
        ((volume : Measure (Shell m)).map (fun k => c.hbar • k)) := by
      rw [Measure.map_addHaar_smul volume c.quantum.ne']
      exact (hv.1.1 i).smul_measure ENNReal.ofReal_ne_top
    exact hmap.comp_of_map hs.aemeasurable
  have hJmeas : Measurable (fun k : Shell m => (jac c (c.hbar • k) : ℂ)) := by
    unfold jac
    fun_prop
  let J := Real.sqrt ((2 * Real.pi) ^ 3 * 2 * δ / c.hbar ^ 3)
  have hJ : 0 < J := Real.sqrt_pos.2 (by positivity [Real.pi_pos, c.quantum])
  refine hraw.of_le_mul ((hraw.aestronglyMeasurable.aemeasurable.div
    hJmeas.aemeasurable).aestronglyMeasurable)
    (c := (J ^ m)⁻¹) ?_
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell m)) c.quantum.ne'
  filter_upwards [hscale.ae hv.2] with k hk
  by_cases hm : c.hbar • k ∈ P
  · have hj : J ^ m ≤ jac c (c.hbar • k) := by
      calc
        J ^ m = ∏ _j : Fin m, J := by simp
        _ ≤ _ := by
          unfold jac
          refine Finset.prod_le_prod₀ (fun _ _ => hJ.le) fun j _ => ?_
          apply Real.sqrt_le_sqrt
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
            (hleg (c.hbar • k) hm j) (by positivity [Real.pi_pos])) (by positivity [c.quantum])
    rw [cartesian, norm_div, Complex.norm_real,
      Real.norm_of_nonneg ((pow_pos hJ m).trans_le hj).le, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ (pow_pos hJ m) hj) (norm_nonneg _)
  · simp [cartesian, hk hm]

private theorem softBand_cartesian_inner_le {m : ℕ} {f g : Sector m}
    (hf : ∀ i, MemLp (fun k => f k i) 2 volume) (hg : ∀ i, MemLp (fun k => g k i) 2 volume) :
    ‖sectorInner f g‖ ≤ normSector f * normSector g := by
  have hpack (u : Sector m) (hu : ∀ i, MemLp (fun k => u k i) 2 volume) :
      MemLp (packWave u) 2 volume :=
    (EuclideanSpace.equiv (Spins m) ℂ).symm.toContinuousLinearMap.comp_memLp' (MemLp.of_eval hu)
  let F : AmbientSector m := (hpack f hf).toLp (packWave f)
  let G : AmbientSector m := (hpack g hg).toLp (packWave g)
  have hrep (u : Sector m) (hu : ∀ i, MemLp (fun k => u k i) 2 volume) :
      sectorRep ((hpack u hu).toLp (packWave u)) =ᵐ[volume] u := by
    filter_upwards [(hpack u hu).coeFn_toLp] with k hk
    exact congrArg WithLp.ofLp hk
  have hnorm {u : Sector m} {U : AmbientSector m} (hU : sectorRep U =ᵐ[volume] u) :
      ‖U‖ = normSector u := by
    have hsq : ‖U‖ ^ 2 = (⟪U, U⟫_ℂ).re := norm_sq_eq_re_inner (𝕜 := ℂ) U
    rw [normSector, ← Boson.sectorInner_congr hU hU, sectorInner_rep, ← hsq,
      Real.sqrt_sq (norm_nonneg _)]
  calc
    ‖sectorInner f g‖ = ‖⟪F, G⟫_ℂ‖ := by
      rw [← Boson.sectorInner_congr (hrep f hf) (hrep g hg), sectorInner_rep]
    _ ≤ ‖F‖ * ‖G‖ := norm_inner_le_norm F G
    _ = normSector f * normSector g := by rw [hnorm (hrep f hf), hnorm (hrep g hg)]

/-- The physical and Cartesian integrals agree under the fixed change
of units. Square integrability gives absolute integrability as well. -/
theorem softBand_pairing_exact (c : Constants) {m : ℕ} (v w : Sector m) :
    (∫ k, (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)) =
      sectorInner (cartesian c v) (cartesian c w) ∧
    ((∀ i, MemLp (fun k => cartesian c v k i) 2 volume) →
      (∀ i, MemLp (fun k => cartesian c w k i) 2 volume) →
      Integrable (fun k => (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)) volume) := by
  let f := cartesian c v
  let g := cartesian c w
  let G (k : Shell m) := ∑ i, conj (f k i) * g k i
  let L := c.hbar ^ (3 * m)
  let H (p : Shell m) := L⁻¹ • G (c.hbar⁻¹ • p)
  have hEq : H =ᵐ[volume] fun p => (onShell p : ℂ) * (∑ i, conj (v p i) * w p i) := by
    filter_upwards [ae_shell_leg_ne_zero m] with p hlegs
    have hweight : (onShell p : ℂ) * (jac c p : ℂ)^2 = (↑(L⁻¹) : ℂ) := by
      exact_mod_cast onShell_mul_jac_sq c hlegs
    have hj : (jac c p : ℂ) ≠ 0 := by
      intro hz
      have hL : (↑(L⁻¹) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (inv_ne_zero (pow_ne_zero _ c.quantum.ne'))
      apply hL
      simpa [hz] using hweight.symm
    simp only [H, G, Complex.real_smul, f, g, cartesian, smul_inv_smul₀ c.quantum.ne',
      map_div₀, Complex.conj_ofReal, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hweight]
    field_simp [hj]
  refine ⟨(integral_congr_ae hEq).symm.trans ?_, ?integrable⟩
  case integrable =>
    intro hV hw
    have hG : Integrable G := integrable_finsetSum _ fun i _ => (hV i).star.integrable_mul (hw i)
    have hH : Integrable H := (hG.comp_smul (inv_ne_zero c.quantum.ne')).smul (L⁻¹ : ℝ)
    exact hH.congr hEq
  have hdim : Module.finrank ℝ (Shell m) = 3 * m := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  change (∫ p : Shell m, L⁻¹ • G (c.hbar⁻¹ • p)) = ∫ k, G k
  rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume G _ (hR := inv_nonneg.mpr c.quantum.le),
    hdim, inv_pow, inv_inv, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ c.quantum.ne'), one_smul]

private theorem softBand_pairing_transfer (c : Constants) {m : ℕ} {P : Set (Shell m)}
    {v w : Sector m} (hv : supported P v)
    (hV : ∀ i, MemLp (fun k => cartesian c v k i) 2 volume)
    (hw : ∀ i, MemLp (fun k => cartesian c (P.indicator w) k i) 2 volume) :
    Integrable (fun k => (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)) volume ∧
    (∫ k, (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)) =
      sectorInner (cartesian c v) (cartesian c (P.indicator w)) := by
  obtain ⟨heq,hint⟩ := softBand_pairing_exact c v (P.indicator w)
  have h : (fun k => (onShell k : ℂ) * (∑ i, conj (v k i) * P.indicator w k i)) =ᵐ[volume]
      fun k => (onShell k : ℂ) * (∑ i, conj (v k i) * w k i) := by
    filter_upwards [hv.2] with k hk
    by_cases hp : k ∈ P
    · rw [indicator_of_mem hp]
    · simp [hk hp]
  exact ⟨(hint hV hw).congr h, (integral_congr_ae h).symm.trans heq⟩

/-- The physical pairing integrand is Lebesgue integrable, including for
test packets given only as almost-everywhere representatives. -/
theorem softBand_pairing_integrable (c : Constants) {m : ℕ} {P : Set (Shell m)}
    {v w : Sector m} (hv : supported P v) {δ : ℝ} (hδ : 0 < δ)
    (hleg : ∀ k ∈ P, ∀ i, δ ≤ ‖k i‖)
    (hw : ∀ i, MemLp (fun k => cartesian c (P.indicator w) k i) 2 volume) :
    Integrable (fun k => (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)) volume :=
  (softBand_pairing_transfer c hv (softBand_memLp_cartesian c hv hδ hleg) hw).1

/-- A supported Cartesian unit test pairs against the physical error with
operator norm at most the Cartesian norm of the error on that band. -/
theorem softBand_pairing_le (c : Constants) {m : ℕ} {P : Set (Shell m)} {v w : Sector m}
    (hv : supported P v) {δ : ℝ} (hδ : 0 < δ) (hleg : ∀ k ∈ P, ∀ i, δ ≤ ‖k i‖)
    (hV : normSector (cartesian c v) ≤ 1)
    (hw : ∀ i, MemLp (fun k => cartesian c (P.indicator w) k i) 2 volume) :
    ‖∫ k, (onShell k : ℂ) * (∑ i, conj (v k i) * w k i)‖ ≤
      normSector (cartesian c (P.indicator w)) := by
  have hp := softBand_memLp_cartesian c hv hδ hleg
  rw [(softBand_pairing_transfer c hv hp hw).2]
  exact (softBand_cartesian_inner_le hp hw).trans (mul_le_of_le_one_left (Real.sqrt_nonneg _) hV)

end QG.Scalar.Scattering
