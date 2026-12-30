import QG.Canonical.Scattering
import QG.Boson.Sectors

/-! The cartesian Jacobian and the Haar-volume factor for packet dilations. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Canonical

private theorem jac_dilate {n : ℕ} (c : Constants) {b : ℝ} (hb : 0 < b) (p : Shell n) :
    jac c (b • p) = (Real.sqrt b) ^ n * jac c p := by
  calc
    _ = ∏ i : Fin n, Real.sqrt b *
        Real.sqrt ((2 * Real.pi) ^ 3 * 2 * ‖p i‖ / c.hbar ^ 3) := by
      unfold jac
      apply Finset.prod_congr rfl
      intro i _
      rw [Pi.smul_apply, norm_smul, Real.norm_of_nonneg hb.le, ← Real.sqrt_mul hb.le]
      congr 1
      ring
    _ = _ := by rw [Finset.prod_mul_distrib]; simp [jac]

private def dilatedSector {n : ℕ} (b : ℝ) (f : Sector n) : Sector n :=
  fun k i => (((b * Real.sqrt b) ^ n : ℝ) : ℂ) * f (b • k) i

private theorem cartesian_rescale {n : ℕ} (c : Constants) (a : ℝ) (ha : 0 < a)
    (u : Sector n) :
    cartesian c (rescalePacket a u) = dilatedSector a⁻¹ (cartesian c u) := by
  funext k i
  have hs : ((Real.sqrt a⁻¹ ^ n : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (Real.sqrt_pos.2 (inv_pos.2 ha)).ne')
  simp only [cartesian, rescalePacket, dilatedSector, smul_comm c.hbar a⁻¹,
    jac_dilate c (inv_pos.2 ha), mul_pow, Complex.ofReal_mul]
  rw [mul_assoc, ← mul_div_assoc, mul_div_mul_left _ _ hs, mul_div_assoc]

theorem screen_of_smul {b : ℝ} (hb : b ≠ 0) {k : Space3} {f : Fibre}
    (hf : Screen (b • k) f) : Screen k f := by
  refine ⟨hf.1, hf.2.1, fun j => ?_⟩
  have h := hf.2.2 j
  simp only [PiLp.smul_apply, smul_eq_mul, Complex.ofReal_mul, mul_assoc, ← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hb)

theorem ordered_rescale {n : ℕ} (c : Constants) (a : ℝ) (ha : 0 < a) (u : Sector n) :
    Ordered (cartesian c u) → Ordered (cartesian c (rescalePacket a u)) := by
  intro hu
  rw [cartesian_rescale c a ha u]
  have hb : 0 < a⁻¹ := inv_pos.2 ha
  refine ⟨fun i => ?_, ?_⟩
  · have hcomp : MemLp (fun k : Shell n => cartesian c u (a⁻¹ • k) i) 2 volume := by
      apply MemLp.comp_of_map (g := fun k : Shell n => cartesian c u k i) _
        (measurable_const_smul a⁻¹).aemeasurable
      rw [Measure.map_addHaar_smul volume hb.ne']
      exact (hu.1 i).smul_measure ENNReal.ofReal_ne_top
    exact hcomp.const_mul _
  · filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) hb.ne').ae hu.2]
      with k hk i j
    exact Boson.screen_smul _ (screen_of_smul hb.ne' (hk i j))

private theorem symmetrize_dilate {n : ℕ} (b : ℝ) (f : Sector n) :
    symmetrize (dilatedSector b f) = dilatedSector b (symmetrize f) := by
  funext k i
  simp only [symmetrize, dilatedSector, ← Finset.mul_sum, mul_div_assoc]
  rfl

private theorem sectorInner_dilate {n : ℕ} {b : ℝ} (hb : 0 < b) (f : Sector n) :
    sectorInner (dilatedSector b f) (dilatedSector b f) = sectorInner f f := by
  let weight : ℝ := (b * Real.sqrt b) ^ n
  let integrand (k : Shell n) : ℂ := ∑ i, conj (f k i) * f k i
  have hsq : weight * weight = b ^ (3 * n) := by
    dsimp only [weight]
    rw [← mul_pow]
    have hbase : (b * Real.sqrt b) * (b * Real.sqrt b) = b ^ 3 := by
      calc
        _ = b ^ 2 * (Real.sqrt b) ^ 2 := by ring
        _ = _ := by rw [Real.sq_sqrt hb.le]; ring
    rw [hbase, ← pow_mul]
  have hdim : Module.finrank ℝ (Shell n) = 3 * n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  calc
    sectorInner (dilatedSector b f) (dilatedSector b f) =
        ∫ k, (b ^ (3 * n) : ℝ) • integrand (b • k) := by
      apply integral_congr_ae
      apply Eventually.of_forall
      intro k
      change (∑ i, conj ((weight : ℂ) * f (b • k) i) * ((weight : ℂ) * f (b • k) i)) =
        ((b ^ (3 * n) : ℝ) : ℂ) * integrand (b • k)
      simp only [map_mul, Complex.conj_ofReal, integrand, Finset.mul_sum, ← hsq,
        Complex.ofReal_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = (b ^ (3 * n) : ℝ) • ((b ^ (3 * n) : ℝ)⁻¹ • ∫ k, integrand k) := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume integrand b (hR := hb.le), hdim]
    _ = sectorInner f f := by
      rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero _ hb.ne'), one_smul]
      rfl

theorem sectorInner_rescale {n : ℕ} (c : Constants) (a : ℝ) (ha : 0 < a) (u : Sector n) :
    sectorInner (symmetrize (cartesian c (rescalePacket a u)))
        (symmetrize (cartesian c (rescalePacket a u))) =
      sectorInner (symmetrize (cartesian c u)) (symmetrize (cartesian c u)) := by
  rw [cartesian_rescale c a ha u, symmetrize_dilate]
  exact sectorInner_dilate (inv_pos.2 ha) _

end QG.Scalar.Scattering
