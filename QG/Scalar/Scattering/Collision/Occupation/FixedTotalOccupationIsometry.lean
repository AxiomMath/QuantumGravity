import QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin

/-! Isometric transport of the physical screened, Bose-symmetric sector. -/

noncomputable section
open MeasureTheory Measure Set Filter
open scoped ENNReal
namespace QG.Scalar.Scattering
open ScalarModel Boson Canonical.LogMass

open private measurable_occupationTransport occupationTransport_add occupationTransport_smul
  from QG.Scalar.Scattering.Collision.Occupation.FixedTotalOccupationTransportSpin
open private transport_perm from QG.Scalar.Scattering.LateTime.Groups.LogMassReconstruct

/-- The momentum pullback and spin pushforward of a normalized sector map. -/
private structure OccupationTransport (n : ℕ) (P Q : Four) where
  momentum : Shell (2+n) ≃ᵐ Shell (2+n)
  spin : Lorentz
  weight : ℝ
  weight_pos : 0 < weight
  scale : ℝ
  scale_ne_zero : scale ≠ 0
  momentum_spin (q : Shell (2+n)) : (fun i => momentumMap spin (momentum q i)) = scale • q
  perm (q : Shell (2+n)) (σ : Equiv.Perm (Fin (2+n))) :
    momentum (q ∘ σ) = momentum q ∘ σ
  measure : ENNReal.ofReal (weight^2) • Measure.map momentum (occupationFibreMeasure n Q) =
    occupationFibreMeasure n P

namespace OccupationTransport

variable {n : ℕ} {P Q : Four} (D : OccupationTransport n P Q)
  {hP : P ∈ futureCone} {hQ : Q ∈ futureCone}

private theorem quasi (D : OccupationTransport n P Q) :
    QuasiMeasurePreserving D.momentum (occupationFibreMeasure n Q) (occupationFibreMeasure n P) := by
  refine ⟨D.momentum.measurable, ?_⟩
  rw [← D.measure]
  intro s hs
  have hw := (ENNReal.ofReal_pos.mpr (pow_pos D.weight_pos 2)).ne'
  exact (mul_eq_zero.mp (show ENNReal.ofReal (D.weight^2) *
    Measure.map D.momentum (occupationFibreMeasure n Q) s = 0 from hs)).resolve_left hw

private def wave (D : OccupationTransport n P Q) (f : FixedTotalOccupationAmbient n P)
    (q : Shell (2+n)) : FixedTotalSpin n :=
  WithLp.toLp 2 ((D.weight : ℂ) • transport D.spin.L (D.momentum q) (f (D.momentum q)).ofLp)

private theorem measurable_wave (f : FixedTotalOccupationAmbient n P) : Measurable (D.wave f) := by
  refine (WithLp.measurable_toLp 2 (Spins (2+n) → ℂ)).comp ?_
  refine Measurable.of_eval fun i => measurable_const.mul ?_
  exact measurable_occupationTransport D.spin D.momentum.measurable (fun j =>
    ((PiLp.continuous_apply 2 (fun _ : Spins (2+n) => ℂ) j).measurable.comp
      (Lp.stronglyMeasurable f).measurable).comp D.momentum.measurable) i

private theorem enorm_sq_wave {f : FixedTotalOccupationAmbient n P}
    (hf : FixedTotalOccupationValid n P f) :
    ∀ᵐ q ∂occupationFibreMeasure n Q, ‖D.wave f q‖ₑ^2 =
      ENNReal.ofReal (D.weight^2) * ‖f (D.momentum q)‖ₑ^2 := by
  filter_upwards [D.quasi.ae hf.1, D.quasi.ae (ae_occupationFibreMeasure_legs_ne_zero n P)] with q hq hzero
  simp only [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (sq_nonneg D.weight)]
  congr 1
  rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  change (∑ i, ‖(D.weight : ℂ) * transport D.spin.L (D.momentum q) (f (D.momentum q)).ofLp i‖ ^ 2) =
    D.weight^2 * ∑ i, ‖(f (D.momentum q)).ofLp i‖ ^ 2
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, ← Finset.mul_sum]
  rw [transport_lorentz_norm_sq D.spin hzero hq]

private theorem lintegral_enorm_sq_wave {f : FixedTotalOccupationAmbient n P}
    (hf : FixedTotalOccupationValid n P f) :
    (∫⁻ q, ‖D.wave f q‖ₑ^2 ∂occupationFibreMeasure n Q) =
      ∫⁻ p, ‖f p‖ₑ^2 ∂occupationFibreMeasure n P := by
  have hF : Measurable (fun p => ‖f p‖ₑ^2) :=
    (Lp.stronglyMeasurable f).measurable.enorm.pow_const 2
  rw [lintegral_congr_ae (D.enorm_sq_wave hf), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_map hF D.momentum.measurable]
  change ENNReal.ofReal (D.weight^2) •
      (∫⁻ p, ‖f p‖ₑ^2 ∂Measure.map D.momentum (occupationFibreMeasure n Q)) = _
  rw [← lintegral_smul_measure, D.measure]

private theorem memLp_wave {f : FixedTotalOccupationAmbient n P}
    (hf : FixedTotalOccupationValid n P f) : MemLp (D.wave f) 2 (occupationFibreMeasure n Q) := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) (D.measurable_wave f).aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two, D.lintegral_enorm_sq_wave hf]
  have h := Lp.memLp f
  simpa only [ENNReal.toReal_ofNat, ENNReal.rpow_two] using
    (eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)
      h.aestronglyMeasurable).mp h.eLpNorm_lt_top

private def ambient (f : fixedTotalOccupation n P hP) : FixedTotalOccupationAmbient n Q :=
  (D.memLp_wave f.property).toLp (D.wave f.val)

private theorem coe_ambient (f : fixedTotalOccupation n P hP) :
    ⇑(D.ambient f) =ᵐ[occupationFibreMeasure n Q] D.wave f.val :=
  MemLp.coeFn_toLp _

private theorem ambient_valid (hQ : Q ∈ futureCone) (f : fixedTotalOccupation n P hP) :
    FixedTotalOccupationValid n Q (D.ambient f) := by
  have hf : FixedTotalOccupationValid n P f.val := f.property
  constructor
  · filter_upwards [D.coe_ambient f, D.quasi.ae hf.1,
      D.quasi.ae (ae_occupationFibreMeasure_legs_ne_zero n P)] with q he hq hzero
    rw [he]
    have h := transport_lorentz_screen D.spin hzero hq
    rw [D.momentum_spin] at h
    exact spinScreened_const_mul _ ((spinScreened_smul_momenta_iff D.scale_ne_zero).mp h)
  · intro σ
    have hσQ := (occupationFibreMeasure_perm_preserving n hQ σ).quasiMeasurePreserving
    filter_upwards [D.coe_ambient f, hσQ.ae (D.coe_ambient f), D.quasi.ae (hf.2 σ)] with q he heσ hs
    rw [he, heσ]
    intro i
    change (D.weight : ℂ) * transport D.spin.L (D.momentum (q ∘ σ))
      (f.val (D.momentum (q ∘ σ))).ofLp (i ∘ σ) =
      (D.weight : ℂ) * transport D.spin.L (D.momentum q) (f.val (D.momentum q)).ofLp i
    rw [D.perm, transport_perm, funext hs]

private theorem ambient_norm (f : fixedTotalOccupation n P hP) : ‖D.ambient f‖ = ‖f.val‖ := by
  have hLp (U : Four) (g : FixedTotalOccupationAmbient n U) :
      ‖g‖ₑ ^ 2 = ∫⁻ p, ‖g p‖ₑ^2 ∂occupationFibreMeasure n U := by
    rw [Lp.enorm_def]
    simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
      (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable g))
  have he : ‖D.ambient f‖ₑ ^ 2 = ‖f.val‖ₑ ^ 2 := by
    rw [hLp Q, hLp P, ← D.lintegral_enorm_sq_wave f.property]
    exact lintegral_congr_ae ((D.coe_ambient f).mono fun q h => congrArg (fun x => ‖x‖ₑ^2) h)
  have hr := congrArg ENNReal.toReal he
  simp only [ENNReal.toReal_pow, toReal_enorm] at hr
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hr

private def linearIsometry (hQ : Q ∈ futureCone) :
    fixedTotalOccupation n P hP →ₗᵢ[ℂ] fixedTotalOccupation n Q hQ where
  toFun f := ⟨D.ambient f, D.ambient_valid hQ f⟩
  map_add' f g := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [D.coe_ambient (f+g), D.coe_ambient f, D.coe_ambient g,
      Lp.coeFn_add (D.ambient f) (D.ambient g), D.quasi.ae (Lp.coeFn_add f.val g.val)]
      with q he hf hg hfg hs
    change D.ambient (f+g) q = (D.ambient f + D.ambient g) q
    rw [he, hfg, Pi.add_apply, hf, hg]
    change D.wave (f.val+g.val) q = D.wave f.val q + D.wave g.val q
    simp only [wave, hs, Pi.add_apply, WithLp.ofLp_add, occupationTransport_add,
      smul_add, WithLp.toLp_add]
  map_smul' a f := by
    apply Subtype.ext
    apply Lp.ext
    filter_upwards [D.coe_ambient (a • f), D.coe_ambient f,
      Lp.coeFn_smul a (D.ambient f), D.quasi.ae (Lp.coeFn_smul a f.val)] with q he hf hfg hs
    change D.ambient (a • f) q = (a • D.ambient f) q
    rw [he, hfg, Pi.smul_apply, hf]
    change D.wave (a • f.val) q = a • D.wave f.val q
    simp only [wave, hs, Pi.smul_apply, WithLp.ofLp_smul, occupationTransport_smul,
      smul_comm (D.weight : ℂ) a, WithLp.toLp_smul]
  norm_map' := D.ambient_norm

end OccupationTransport

private theorem momentumMap_smul_pos (L : Lorentz) {r : ℝ} (hr : 0 < r) (k : Space3) :
    momentumMap L (r • k) = r • momentumMap L k := by
  have hnull : nullVec (r • k) = r • nullVec k :=
    Prod.ext (by simp [nullVec, norm_smul, Real.norm_of_nonneg hr.le]) rfl
  unfold momentumMap
  rw [hnull, map_smul]
  rfl

private def toPhysicalOccupation (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    OccupationTransport n (1, 0) P where
  momentum := (fixedTotalShellEquiv n P hP).symm
  spin := pairBoost P hP
  weight := (invariantMass P ^ n)⁻¹
  weight_pos := inv_pos.mpr (pow_pos (invariantMass_pos_of_future P hP) _)
  scale := (invariantMass P)⁻¹
  scale_ne_zero := inv_ne_zero (invariantMass_pos_of_future P hP).ne'
  momentum_spin q := by
    funext i
    let L := pairBoost P hP
    change momentumMap L ((invariantMass P)⁻¹ • momentumMap (inverseBoost L) (q i)) =
      (invariantMass P)⁻¹ • q i
    rw [momentumMap_smul_pos L (inv_pos.mpr (invariantMass_pos_of_future P hP)), momentum_inverse_right]
  perm q σ := fixedTotalShellEquiv_symm_perm n P hP σ q
  measure := by
    let e := fixedTotalShellEquiv n P hP
    have hm := invariantMass_pos_of_future P hP
    rw [((measurePreserving_fixedTotalShellEquiv n P hP).symm e).map_eq, smul_smul,
      ← ENNReal.ofReal_mul (sq_nonneg _), show 2*n = n*2 by omega, pow_mul,
      ← mul_pow, inv_mul_cancel₀ (pow_ne_zero n hm.ne'), one_pow, ENNReal.ofReal_one, one_smul]
    rfl

private def toUnitOccupation (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    OccupationTransport n P (1, 0) where
  momentum := fixedTotalShellEquiv n P hP
  spin := inverseBoost (pairBoost P hP)
  weight := invariantMass P ^ n
  weight_pos := pow_pos (invariantMass_pos_of_future P hP) _
  scale := invariantMass P
  scale_ne_zero := (invariantMass_pos_of_future P hP).ne'
  momentum_spin q := by
    funext i
    let L := pairBoost P hP
    change momentumMap (inverseBoost L) (momentumMap L (invariantMass P • q i)) =
      invariantMass P • q i
    exact momentum_inverse L _
  perm q σ := fixedTotalShellEquiv_perm n P hP σ q
  measure := by
    change ENNReal.ofReal ((invariantMass P ^ n)^2) •
      Measure.map (fixedTotalShellEquiv n P hP) (occupationRestMeasure n) = occupationFibreMeasure n P
    rw [← pow_mul, Nat.mul_comm n 2, ← occupationFibreMeasure_shellEquiv n P hP]

private theorem toUnitOccupation_toPhysical (n : ℕ) (P : Four) (hP : P ∈ futureCone)
    (u : fixedTotalOccupation n (1, 0) unitOccupationTotal_future) :
    ((toUnitOccupation n P hP).linearIsometry unitOccupationTotal_future)
      ((toPhysicalOccupation n P hP).linearIsometry hP u) = u := by
  let D := toPhysicalOccupation n P hP
  let E := toUnitOccupation n P hP
  let v := D.linearIsometry hP u
  let e := fixedTotalShellEquiv n P hP
  let L := pairBoost P hP
  let m := invariantMass P
  have hm : 0 < m := invariantMass_pos_of_future P hP
  apply Subtype.ext
  apply Lp.ext
  have hv : v.val = D.ambient u := rfl
  have hscreen : FixedTotalOccupationValid n (1, 0) u.val := u.property
  filter_upwards [E.coe_ambient v, E.quasi.ae (D.coe_ambient u), hscreen.1,
    ae_occupationFibreMeasure_legs_ne_zero n (1, 0)] with q he hd hs hzero
  change E.ambient v q = u.val q
  rw [he]
  apply WithLp.ofLp_injective 2
  change ((m^n : ℝ) : ℂ) • transport L.L.symm (e q) (v.val (e q)).ofLp = (u.val q).ofLp
  change D.ambient u (e q) = D.wave u.val (e q) at hd
  rw [hv, hd]
  change ((m^n : ℝ) : ℂ) • transport (inverseBoost L).L (e q)
    ((((m^n)⁻¹ : ℝ) : ℂ) • transport L.L (e.symm (e q)) (u.val (e.symm (e q))).ofLp) = (u.val q).ofLp
  rw [MeasurableEquiv.symm_apply_apply, occupationTransport_smul (inverseBoost L), smul_smul]
  have hscaled := (spinScreened_smul_momenta_iff hm.ne').mpr hs
  have hinv := transport_lorentz_inverse L (p := m • q)
    (fun i => smul_ne_zero hm.ne' (hzero i)) hscaled
  rw [transport_lorentz_smul_momenta L hm] at hinv
  change transport (inverseBoost L).L (e q) (transport L.L q (u.val q).ofLp) = (u.val q).ofLp at hinv
  rw [hinv, Complex.ofReal_inv, Complex.ofReal_pow,
    mul_inv_cancel₀ (pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hm.ne')), one_smul]

/-- The common unit-rest screened Bose sector represents the exact physical
sector at every positive timelike total. -/
def fixedTotalOccupationUnitary (n : ℕ) (P : Four) (hP : P ∈ futureCone) :
    fixedTotalOccupation n (1, 0) unitOccupationTotal_future ≃ₗᵢ[ℂ] fixedTotalOccupation n P hP := by
  let f := (toPhysicalOccupation n P hP).linearIsometry (hP := unitOccupationTotal_future) hP
  let g := (toUnitOccupation n P hP).linearIsometry (hP := hP) unitOccupationTotal_future
  have hleft (v : fixedTotalOccupation n (1, 0) unitOccupationTotal_future) : g (f v) = v :=
    toUnitOccupation_toPhysical n P hP v
  exact LinearIsometryEquiv.ofLinearIsometry f g.toLinearMap
    (LinearMap.ext fun v => g.injective (hleft (g v))) (LinearMap.ext hleft)

end QG.Scalar.Scattering
