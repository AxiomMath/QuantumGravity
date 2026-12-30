import QG.Scalar.Scattering.Radial.FastRadialRescale
import QG.Scalar.Scattering.Radial.RadialSpectator
import QG.Scalar.Scattering.Shifts.HardShiftDomain
import QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

/-! Dilation of the fixed-width conversion form with Cartesian spectators. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical Canonical.LogMass

open private dilatedSector jac_dilate from QG.Scalar.Scattering.SoftLimits.Packets.Dilation
open private ae_wave_append_dilate from QG.Scalar.Scattering.PhaseSpace.Spectator
open private ordered_of_ae_eq from QG.Scalar.Scattering.Radial.OccupationRadialValid
open private hardShift_cartesian_congr hardShift_invariant_congr hardShift_ae_invariant_cartesian_volume
  from QG.Scalar.Scattering.Shifts.HardShiftDomain
open private dilation_average_change from QG.Scalar.Scattering.SoftLimits.Marks.FieldDilation

variable {c : Constants} {x : Realized c}

private theorem conversion_spectator_dilate {n : ℕ} {a : ℝ} (ha : 0 < a)
    (u ua : x.H.E) (hu : x.F.wave (2+n) ua =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave (2+n) u))
    (i : Spins n) :
    ∀ᵐ k : Shell n ∂volume,
      spectator (r := 2) x ua k i =ᵐ[volume]
        (((a⁻¹ * Real.sqrt a⁻¹)^n : ℝ) : ℂ) • rescalePacket a (spectator x u (a⁻¹ • k) i) := by
  let b := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  filter_upwards [ae_wave_append_dilate c hu] with k hk
  filter_upwards [hk] with q hq
  have happend : b • Fin.append (c.hbar⁻¹ • q) k =
      Fin.append (c.hbar⁻¹ • (b • q)) (b • k) := by
    funext l
    refine Fin.addCases (fun j => ?_) (fun j => ?_) l
    · simp only [Pi.smul_apply, Fin.append_left]
      exact smul_comm b c.hbar⁻¹ (q j)
    · simp only [Pi.smul_apply, Fin.append_right]
  funext j
  change (jac c q : ℂ) * x.F.wave (2+n) ua (Fin.append (c.hbar⁻¹ • q) k) (Fin.append j i) =
    (((b * Real.sqrt b)^n : ℝ) : ℂ) * (((b^2 : ℝ) : ℂ) *
      ((jac c (b • q) : ℂ) * x.F.wave (2+n) u (Fin.append (c.hbar⁻¹ • (b • q)) (b • k)) (Fin.append j i)))
  rw [hq]
  change (jac c q : ℂ) * ((((b * Real.sqrt b)^(2+n) : ℝ) : ℂ) *
      x.F.wave (2+n) u (b • Fin.append (c.hbar⁻¹ • q) k) (Fin.append j i)) = _
  rw [happend, jac_dilate c hb]
  simp only [pow_add, mul_pow b (Real.sqrt b) 2, Complex.ofReal_mul]
  ring

private theorem conversion_transform_dilate (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    {a : ℝ} (ha : 0 < a) (d : ℝ) {u ua : Sector 2}
    (hu : Ordered (cartesian c u)) (hua : Ordered (cartesian c ua))
    (he : ua =ᵐ[volume] (d : ℂ) • rescalePacket a u) :
    transform ϑ (some w) ua =ᵐ[volume] (d : ℂ) • rescalePacket a (transform ϑ (some w) u) := by
  have hOrd := ordered_of_ae_eq hua (hardShift_cartesian_congr c he)
  have hInv : ua =ᵐ[occupationPacketMeasure 0] (d : ℂ) • rescalePacket a u :=
    he.filter_mono (withDensity_absolutelyContinuous (volume : Measure (Shell 2))
      (fun q => ENNReal.ofReal (onShell q))).ae_le
  have hcongr := occupationRadialTransform_congr c ϑ hw hua hOrd hInv
  have hs := occupationRadialTransform_smul (n := 0) c ϑ hw (d : ℂ) (ordered_rescale c a ha u hu)
  have hd := cartesian_radialTransform_rescale c ϑ hw ha (by decide : 2 ≤ 2) hu
  have hcart : cartesian c (transform ϑ (some w) ua) =ᵐ[volume]
      cartesian c ((d : ℂ) • rescalePacket a (transform ϑ (some w) u)) := by
    filter_upwards [hcongr, hs, hd] with k hk hsk hdk
    rw [hk, hsk, Pi.smul_apply, hdk]
    funext i
    simp only [cartesian, Pi.smul_apply, smul_eq_mul, mul_div_assoc]
  exact (hardShift_ae_invariant_cartesian_volume c _).symm.trans
    ((hardShift_invariant_congr c hcart).trans (hardShift_ae_invariant_cartesian_volume c _))

private theorem conversion_entry_ae (p : Packets x) (K : KernelRS 2 2)
    {u u' v v' : Sector 2} (hu : u =ᵐ[volume] u') (hv : v =ᵐ[volume] v') :
    RadialForms.entry p K u v = RadialForms.entry p K u' v' := by
  have hμ := p.coarea 2 2 (by decide) (by decide)
  obtain ⟨hL, hR⟩ := ae_shell_projections hμ (local_marginals hμ)
  apply integral_congr_ae
  filter_upwards [hL.ae hu, hR.ae hv] with q hqL hqR
  simp only [contraction, hqL, hqR]

private theorem conversion_entry_dilate (p : Packets x) (K : KernelRS 2 2)
    {a : ℝ} (ha : 0 < a) (d : ℝ) (u v : Sector 2) :
    RadialForms.entry p K ((d : ℂ) • rescalePacket a u) ((d : ℂ) • rescalePacket a v) =
      ((d*d : ℝ) : ℂ) * RadialForms.entry p (fun k l => K (a • k) (a • l)) u v := by
  let μ := p.measure 2 2
  let G := contraction (fun k l => K (a • k) (a • l)) u v
  let e : (Shell 2 × Shell 2) ≃ₜ (Shell 2 × Shell 2) :=
    Homeomorph.smulOfNeZero a⁻¹ (inv_ne_zero ha.ne')
  have hpoint (z : Shell 2 × Shell 2) :
      contraction K ((d : ℂ) • rescalePacket a u) ((d : ℂ) • rescalePacket a v) z =
        ((d*d*(a⁻¹)^4 : ℝ) : ℂ) * G (a⁻¹ • z) := by
    simp only [contraction, Pi.smul_apply, smul_eq_mul, rescalePacket, map_mul, Complex.conj_ofReal, G,
      Prod.smul_fst, Prod.smul_snd, smul_inv_smul₀ ha.ne', Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by push_cast; ring
  have hI : (∫ z, G (a⁻¹ • z) ∂μ) = (a^4 : ℝ) • ∫ z, G z ∂μ := by
    change (∫ z, G (e z) ∂μ) = _
    rw [← e.measurableEmbedding.integral_map G]
    change (∫ z, G z ∂μ.map (fun z => a⁻¹ • z)) = _
    rw [conservation_dilate_map (p.coarea 2 2 (by decide) (by decide)) a ha,
      show a^(2*(2+2)) / a^4 = a^4 by norm_num; field_simp [ha.ne'], integral_smul_measure,
      ENNReal.toReal_ofReal (pow_nonneg ha.le _)]
  change (∫ z, contraction K ((d : ℂ) • rescalePacket a u) ((d : ℂ) • rescalePacket a v) z ∂μ) =
    ((d*d : ℝ) : ℂ) * ∫ z, G z ∂μ
  rw [integral_congr_ae (ae_of_all _ hpoint), integral_const_mul, hI, Complex.real_smul,
    ← mul_assoc, ← Complex.ofReal_mul, mul_assoc (d*d), inv_pow, inv_mul_cancel₀ (pow_ne_zero _ ha.ne'), mul_one]

private theorem conversion_active_dilate (p : Packets x) (ϑ : Cutoff)
    {w : ℝ} (hw : WidthValid (some w)) (K : KernelRS 2 2)
    {a : ℝ} (ha : 0 < a) (d : ℝ) {u v ua va : Sector 2}
    (hu : Ordered (cartesian c u)) (hv : Ordered (cartesian c v))
    (hua : Ordered (cartesian c ua)) (hva : Ordered (cartesian c va))
    (hU : ua =ᵐ[volume] (d : ℂ) • rescalePacket a u)
    (hV : va =ᵐ[volume] (d : ℂ) • rescalePacket a v) :
    RadialForms.active p ϑ (some w) K ua va =
      ((d * d : ℝ) : ℂ) *
        RadialForms.active p ϑ (some w) (fun k l => K (a • k) (a • l)) u v := by
  have hTU := conversion_transform_dilate ϑ hw ha d hu hua hU
  have hTV := conversion_transform_dilate ϑ hw ha d hv hva hV
  have hleft := (conversion_entry_ae p K hU hTV).trans
    (conversion_entry_dilate p K ha d u (transform ϑ (some w) v))
  have hright := (conversion_entry_ae p K hTU hV).trans
    (conversion_entry_dilate p K ha d (transform ϑ (some w) u) v)
  unfold RadialForms.active
  rw [hleft, hright, ← mul_sub, mul_div_assoc]

private theorem conversion_spectator_weight {n : ℕ} {b : ℝ} (hb : 0 < b) :
    (b * Real.sqrt b)^n * (b * Real.sqrt b)^n = b ^ Module.finrank ℝ (Shell n) := by
  have hdim : Module.finrank ℝ (Shell n) = 3 * n := by
    simp [Shell, Module.finrank_pi_fintype, Nat.mul_comm]
  have hbase : (b * Real.sqrt b) * (b * Real.sqrt b) = b^3 := by
    calc
      _ = b^2 * (Real.sqrt b)^2 := by ring
      _ = _ := by rw [Real.sq_sqrt hb.le]; ring
  rw [hdim, ← mul_pow, hbase, pow_mul]

private theorem conversion_integral_dilate (p : Packets x) (ϑ : Cutoff)
    {w : ℝ} (hw : WidthValid (some w)) {n : ℕ} (K : KernelRS 2 2)
    {a : ℝ} (ha : 0 < a) (u v ua va : x.H.E)
    (hu : x.F.wave (2+n) ua =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave (2+n) u))
    (hv : x.F.wave (2+n) va =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave (2+n) v))
    (i : Spins n) :
    (∫ k : Shell n, RadialForms.active p ϑ (some w) K
      (spectator x ua k i) (spectator x va k i)) =
    ∫ k : Shell n, RadialForms.active p ϑ (some w) (fun l m => K (a • l) (a • m))
      (spectator x u k i) (spectator x v k i) := by
  let b := a⁻¹
  have hb : 0 < b := inv_pos.mpr ha
  let d := (b * Real.sqrt b)^n
  let F (k : Shell n) := RadialForms.active p ϑ (some w) K
    (spectator x ua k i) (spectator x va k i)
  let G (k : Shell n) := RadialForms.active p ϑ (some w) (fun l m => K (a • l) (a • m))
    (spectator x u k i) (spectator x v k i)
  change (∫ k, F k) = ∫ k, G k
  refine (integral_congr_ae ?_).trans (dilation_average_change G hb)
  have hscale := Measure.quasiMeasurePreserving_smul (volume : Measure (Shell n)) hb.ne'
  have hU := conversion_spectator_dilate ha u ua hu i
  have hV := conversion_spectator_dilate ha v va hv i
  have hou := hscale.ae (spectator_cartesian_ordered 2 n u i)
  have hov := hscale.ae (spectator_cartesian_ordered 2 n v i)
  have houa := spectator_cartesian_ordered 2 n ua i
  have hova := spectator_cartesian_ordered 2 n va i
  filter_upwards [hU, hV, hou, hov, houa, hova] with k hkU hkV hku hkv hkua hkva
  calc
    F k = ((d*d : ℝ) : ℂ) * G (b • k) :=
      conversion_active_dilate p ϑ hw K ha d hku hkv hkua hkva hkU hkV
    _ = b ^ Module.finrank ℝ (Shell n) • G (b • k) := by
      rw [Complex.real_smul]
      exact congrArg (fun t : ℝ => (t : ℂ) * G (b • k))
        (conversion_spectator_weight (n := n) hb)

/-- Dilation of both occupied columns pulls back the two-body kernel in the
lifted conversion form at fixed width and arbitrary spectator count. -/
theorem fastConversion_lift_dilate (p : Packets x) (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w))
    (n : ℕ) (K : KernelRS 2 2) {a : ℝ} (ha : 0 < a) (u v ua va : x.H.E)
    (hu : x.F.wave (2+n) ua =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave (2+n) u))
    (hv : x.F.wave (2+n) va =ᵐ[volume] dilatedSector a⁻¹ (x.F.wave (2+n) v)) :
    RadialForms.lifted x (RadialForms.active p ϑ (some w) K) n ua va =
      RadialForms.lifted x (RadialForms.active p ϑ (some w) (fun k l => K (a • k) (a • l))) n u v := by
  unfold RadialForms.lifted
  apply congrArg (fun z : ℂ => (RadialForms.coefficient 2 2 n : ℂ) * z)
  exact Finset.sum_congr rfl fun i _ => conversion_integral_dilate p ϑ hw K ha u v ua va hu hv i

end QG.Scalar.Scattering
