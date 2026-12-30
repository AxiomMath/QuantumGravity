import QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
import QG.Scalar.Scattering.SoftLimits.Packets.Dilation
import QG.Scalar.Scattering.PhaseSpace.MeasureScale
import QG.Scalar.Scattering.SoftLimits.Packets.SoftFormedPair
import QG.Scalar.Scattering.Radial.SoftAngularImage

/-! Removal of the common dilation from the physical soft packet. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate ENNReal

namespace QG.Scalar.Scattering

open ScalarModel

open private softDilation softDilation_apply softPacket_pullback map_softDilation_symm
  cartesian_softPacket from QG.Scalar.Scattering.SoftLimits.Packets.SoftDilation
open private cartesian_rescale dilatedSector from QG.Scalar.Scattering.SoftLimits.Packets.Dilation

/-- The soft packet in units where the two hard legs are undilated. -/
def softZoom (a : ℝ) (v : Sector 3) : Sector 3 :=
  rescalePacket a⁻¹ (softPacket a v)

theorem softZoom_rescale {a : ℝ} (ha : 0 < a) (v : Sector 3) :
    rescalePacket a (softZoom a v) = softPacket a v := by
  funext k j
  simp only [softZoom, rescalePacket, inv_inv, smul_inv_smul₀ ha.ne', ← mul_assoc,
    ← Complex.ofReal_mul, ← mul_pow, inv_mul_cancel₀ ha.ne', one_pow, Complex.ofReal_one, one_mul]

theorem softZoom_value {a : ℝ} (ha : 0 < a) (v : Sector 3) (k : Shell 3) (j : Spins 3) :
    softZoom a v (softRecoilShell a k) j = ((Real.sqrt 3 / a^5 : ℝ) : ℂ) * v k j := by
  have h : a • softRecoilShell a k = softDilation ha k :=
    (softRecoilShell_scale a k).trans (softDilation_apply ha k).symm
  have hWeight : a^3 * (Real.sqrt 3 * a^(-8 : ℤ)) = Real.sqrt 3 / a^5 := by
    rw [zpow_neg]
    change a^3 * (Real.sqrt 3 * (a^(8 : ℕ))⁻¹) = _
    field_simp [ha.ne']
  simp only [softZoom, rescalePacket, inv_inv, h, softPacket_pullback ha,
    MeasurableEquiv.symm_apply_apply, ← mul_assoc, ← Complex.ofReal_mul, hWeight]

/-- The common physical dilation can be removed from both entries of the
on-shell pairing, including for arbitrary sector representatives. -/
theorem softZoom_read {a : ℝ} (ha : 0 < a) (u v : Sector 3) :
    softRead (rescalePacket a u) (softPacket a v) = softRead u (softZoom a v) := by
  let G (p : Shell 3) : ℂ :=
    (onShell p : ℂ) * ∑ j, conj (rescalePacket a u p j) * softPacket a v p j
  have hDim : Module.finrank ℝ (Shell 3) = 9 := by
    norm_num [Shell, Module.finrank_pi_fintype]
  have hPoint (k : Shell 3) :
      (a^9 : ℝ) • G (a • k) = (onShell k : ℂ) * ∑ j, conj (u k j) * softZoom a v k j := by
    simp only [G, rescalePacket, softZoom, onShell_dilate a ha, inv_smul_smul₀ ha.ne',
      inv_inv, Complex.real_smul, map_mul, Complex.conj_ofReal]
    simp only [inv_pow, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_pow, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    field_simp [Complex.ofReal_ne_zero.mpr ha.ne']
  change (∫ p, G p) = _
  unfold softRead
  calc
    (∫ p, G p) = (a^9 : ℝ) • ∫ k, G (a • k) := by
      rw [Measure.integral_comp_smul_of_nonneg volume G a (hR := ha.le), hDim, smul_smul,
        mul_inv_cancel₀ (pow_ne_zero _ ha.ne'), one_smul]
    _ = _ := by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall hPoint)

theorem softZoom_memLp (c : Constants) {a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : ∀ i, MemLp (fun k => cartesian c v k i) 2 volume) :
    ∀ i, MemLp (fun k => cartesian c (softZoom a v) k i) 2 volume := by
  intro i
  have hPull : MemLp (fun k => cartesian c v ((softDilation ha).symm k) i) 2 volume := by
    apply MemLp.comp_of_map (g := fun k => cartesian c v k i) _
      (softDilation ha).symm.measurable.aemeasurable
    rw [map_softDilation_symm ha]
    exact (hv i).smul_measure ENNReal.ofReal_ne_top
  have hPacket : MemLp (fun k => cartesian c (softPacket a v) k i) 2 volume := by
    rw [cartesian_softPacket c ha]
    exact hPull.const_mul _
  have hComp : MemLp (fun k : Shell 3 => cartesian c (softPacket a v) (a • k) i) 2 volume := by
    apply MemLp.comp_of_map (g := fun k => cartesian c (softPacket a v) k i) _
      (measurable_const_smul a).aemeasurable
    rw [Measure.map_addHaar_smul volume ha.ne']
    exact hPacket.smul_measure ENNReal.ofReal_ne_top
  simpa only [softZoom, cartesian_rescale c a⁻¹ (inv_pos.mpr ha), dilatedSector, inv_inv] using
    hComp.const_mul (((a * Real.sqrt a)^3 : ℝ) : ℂ)

theorem softZoom_ordered (c : Constants) {a : ℝ} (ha : 0 < a) {v : Sector 3}
    (hv : Ordered (cartesian c v)) : Ordered (cartesian c (softZoom a v)) :=
  ordered_rescale c a⁻¹ (inv_pos.mpr ha) _ (ordered_softPacket c ha v hv)

theorem softZoom_norm (c : Constants) {a : ℝ} (ha : 0 < a) (v : Sector 3) :
    normSector (cartesian c (softZoom a v)) = Real.sqrt 3 * normSector (cartesian c v) :=
  (ordered_rescale_norm c (softPacket a v) (inv_pos.mpr ha)).trans (normSector_softPacket c ha v)

end QG.Scalar.Scattering
