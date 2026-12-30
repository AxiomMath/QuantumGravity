import QG.Scalar.Scattering.AnnularFrames.CellAnnularVelocityCarrier
import QG.Scalar.Scattering.Radial.OccupationRestWaveLp

/-! The Cartesian occupation L² amplitude and its invariant packet amplitude. -/

noncomputable section
open MeasureTheory Filter Function
open scoped ENNReal

namespace QG.Scalar.Scattering.AnnularFrame
open ScalarModel Canonical.LogMass

set_option maxHeartbeats 700000

open private jac_pos_of_legs from QG.Scalar.Scattering.Radial.OccupationRestWaveLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

variable (c : Constants) {n : ℕ}

private def toPacket (f : Shell (2+n) → E) : Shell (2+n) → E :=
  fun p => (jac c p : ℂ) • f (c.hbar⁻¹ • p)

private def fromPacket (g : Shell (2+n) → E) : Shell (2+n) → E :=
  fun k => (jac c (c.hbar • k) : ℂ)⁻¹ • g (c.hbar • k)

private theorem measurable_jac : Measurable (jac c (n := 2+n)) := by
  unfold jac
  fun_prop

private theorem toPacket_measurable {f : Shell (2+n) → E} (hf : Measurable f) :
    Measurable (toPacket c f) :=
  (Complex.continuous_ofReal.measurable.comp (measurable_jac c)).smul
    (hf.comp (measurable_const_smul _))

private theorem fromPacket_measurable {g : Shell (2+n) → E} (hg : Measurable g) :
    Measurable (fromPacket c g) :=
  (((Complex.continuous_ofReal.measurable.comp (measurable_jac c)).comp
    (measurable_const_smul _)).inv).smul (hg.comp (measurable_const_smul _))

omit [SecondCountableTopology E] in
private theorem toPacket_lintegral {f : Shell (2+n) → E} (hf : Measurable f) :
    (∫⁻ p, ‖toPacket c f p‖ₑ ^ 2 ∂occupationPacketMeasure n) = ∫⁻ k, ‖f k‖ₑ ^ 2 := by
  rw [← lintegral_occupationPacketMeasure_cartesian c n (hf.enorm.pow_const 2)]
  apply lintegral_congr
  intro p
  rw [toPacket, enorm_smul, mul_pow, ← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
    ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]

private theorem packet_volume_ac (n : ℕ) :
    (volume : Measure (Shell (2+n))) ≪ occupationPacketMeasure n := by
  unfold occupationPacketMeasure
  apply withDensity_absolutelyContinuous'
  · apply Measurable.aemeasurable
    unfold onShell legMeasure
    fun_prop
  · filter_upwards [ae_shell_leg_ne_zero (2+n)] with p hp
    apply (ENNReal.ofReal_pos.mpr ?_).ne'
    exact Finset.prod_pos fun j _ => by
      unfold legMeasure
      exact inv_pos.mpr (by positivity [norm_pos_iff.mpr (hp j)])

private theorem packet_ac_volume (n : ℕ) :
    occupationPacketMeasure n ≪ (volume : Measure (Shell (2+n))) :=
  withDensity_absolutelyContinuous _ _

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem ae_toPacket_congr {f g : Shell (2+n) → E} (h : f =ᵐ[volume] g) :
    toPacket c f =ᵐ[occupationPacketMeasure n] toPacket c g := by
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    (inv_ne_zero c.quantum.ne')).ae h
  filter_upwards [hq.filter_mono (packet_ac_volume n).ae_le] with p hp
  simp [toPacket, hp]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem ae_fromPacket_congr {f g : Shell (2+n) → E}
    (h : f =ᵐ[occupationPacketMeasure n] g) : fromPacket c f =ᵐ[volume] fromPacket c g := by
  have hv := h.filter_mono (packet_volume_ac n).ae_le
  have hq := (Measure.quasiMeasurePreserving_smul (volume : Measure (Shell (2+n)))
    c.quantum.ne').ae hv
  filter_upwards [hq] with k hk
  simp [fromPacket, hk]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem ae_fromPacket_toPacket (f : Shell (2+n) → E) :
    fromPacket c (toPacket c f) =ᵐ[volume] f := by
  filter_upwards [ae_shell_leg_ne_zero (2+n)] with k hk
  have hj : (jac c (c.hbar • k) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (jac_pos_of_legs c (fun i => smul_ne_zero c.quantum.ne' (hk i))).ne'
  unfold fromPacket toPacket
  rw [inv_smul_smul₀ c.quantum.ne', inv_smul_smul₀ hj]

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem ae_toPacket_fromPacket (g : Shell (2+n) → E) :
    toPacket c (fromPacket c g) =ᵐ[occupationPacketMeasure n] g := by
  filter_upwards [(ae_shell_leg_ne_zero (2+n)).filter_mono (packet_ac_volume n).ae_le]
    with p hp
  have hj : (jac c p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (jac_pos_of_legs c hp).ne'
  unfold fromPacket toPacket
  dsimp only
  rw [smul_inv_smul₀ c.quantum.ne', smul_inv_smul₀ hj]

private theorem fromPacket_lintegral {g : Shell (2+n) → E} (hg : Measurable g) :
    (∫⁻ k, ‖fromPacket c g k‖ₑ ^ 2) = ∫⁻ p, ‖g p‖ₑ ^ 2 ∂occupationPacketMeasure n := by
  rw [← toPacket_lintegral c (fromPacket_measurable c hg)]
  apply lintegral_congr_ae
  exact (ae_toPacket_fromPacket c g).mono fun _ h => congrArg (fun x => ‖x‖ₑ ^ 2) h

omit [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem memLp_two_iff_enorm_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {f : X → E} (hf : AEStronglyMeasurable f μ) :
    MemLp f 2 μ ↔ (∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ) < ⊤ := by
  rw [memLp_iff, eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top
    (by norm_num) (by norm_num) hf]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]

private theorem toPacket_memLp (f : Lp E 2 (volume : Measure (Shell (2+n)))) :
    MemLp (toPacket c f) 2 (occupationPacketMeasure n) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  rw [memLp_two_iff_enorm_sq (toPacket_measurable c hf).aestronglyMeasurable, toPacket_lintegral c hf]
  exact (memLp_two_iff_enorm_sq hf.aestronglyMeasurable).mp (Lp.memLp f)

private theorem fromPacket_memLp (g : Lp E 2 (occupationPacketMeasure n)) :
    MemLp (fromPacket c g) 2 volume := by
  have hg := (Lp.stronglyMeasurable g).measurable
  rw [memLp_two_iff_enorm_sq (fromPacket_measurable c hg).aestronglyMeasurable, fromPacket_lintegral c hg]
  exact (memLp_two_iff_enorm_sq hg.aestronglyMeasurable).mp (Lp.memLp g)

private def toPacketClass (f : Lp E 2 (volume : Measure (Shell (2+n)))) :
    Lp E 2 (occupationPacketMeasure n) :=
  (toPacket_memLp c f).toLp _

private def fromPacketClass (g : Lp E 2 (occupationPacketMeasure n)) :
    Lp E 2 (volume : Measure (Shell (2+n))) :=
  (fromPacket_memLp c g).toLp _

private theorem ae_toPacketClass (f : Lp E 2 (volume : Measure (Shell (2+n)))) :
    ⇑(toPacketClass c f) =ᵐ[occupationPacketMeasure n] toPacket c f := MemLp.coeFn_toLp _

private theorem ae_fromPacketClass (g : Lp E 2 (occupationPacketMeasure n)) :
    ⇑(fromPacketClass c g) =ᵐ[volume] fromPacket c g := MemLp.coeFn_toLp _

omit [NormedSpace ℂ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
private theorem enorm_sq_lp {X : Type*} [MeasurableSpace X] {μ : Measure X} (v : Lp E 2 μ) :
    ‖v‖ₑ ^ 2 = ∫⁻ x, ‖v x‖ₑ ^ 2 ∂μ := by
  rw [Lp.enorm_def]
  simpa only [ENNReal.coe_ofNat, NNReal.coe_ofNat, ENNReal.rpow_two] using
    (eLpNorm_nnreal_pow_eq_lintegral (p := 2) (by norm_num) (Lp.aestronglyMeasurable v))

private def toPacketIsometry :
    Lp E 2 (volume : Measure (Shell (2+n))) →ₗᵢ[ℂ] Lp E 2 (occupationPacketMeasure n) where
  toFun := toPacketClass c
  map_add' f g := by
    apply Lp.ext
    have ha := ae_toPacket_congr c (Lp.coeFn_add f g)
    filter_upwards [ae_toPacketClass c (f + g), ae_toPacketClass c f, ae_toPacketClass c g,
      Lp.coeFn_add (toPacketClass c f) (toPacketClass c g), ha] with p hfg hf hg h₁ h₂
    change toPacketClass c (f + g) p = (toPacketClass c f + toPacketClass c g) p
    rw [hfg, h₁, Pi.add_apply, hf, hg, h₂]
    simp [toPacket, smul_add]
  map_smul' a f := by
    apply Lp.ext
    have ha := ae_toPacket_congr c (Lp.coeFn_smul a f)
    filter_upwards [ae_toPacketClass c (a • f), ae_toPacketClass c f,
      Lp.coeFn_smul a (toPacketClass c f), ha] with p haf hf h₁ h₂
    change toPacketClass c (a • f) p = (a • toPacketClass c f) p
    rw [haf, h₁, Pi.smul_apply, hf, h₂]
    simp [toPacket, smul_comm (jac c p : ℂ) a]
  norm_map' f := by
    change ‖toPacketClass c f‖ = ‖f‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    have he : ‖toPacketClass c f‖ₑ ^ 2 = ‖f‖ₑ ^ 2 := by
      rw [enorm_sq_lp, enorm_sq_lp, ← toPacket_lintegral c (Lp.stronglyMeasurable f).measurable]
      exact lintegral_congr_ae ((ae_toPacketClass c f).mono fun _ h => congrArg (fun x => ‖x‖ₑ ^ 2) h)
    simpa only [ENNReal.toReal_pow, toReal_enorm] using congrArg ENNReal.toReal he

/-- The single-occupation invariant phase measure absorbs precisely the
Jacobian used by the physical Cartesian wave convention. -/
def cartesianPacketLp (n : ℕ) :
    Lp E 2 (volume : Measure (Shell (2+n))) ≃ₗᵢ[ℂ] Lp E 2 (occupationPacketMeasure n) := by
  apply LinearIsometryEquiv.ofSurjective (toPacketIsometry c)
  intro g
  refine ⟨fromPacketClass c g, ?_⟩
  apply Lp.ext
  exact (ae_toPacketClass c (fromPacketClass c g)).trans
    ((ae_toPacket_congr c (ae_fromPacketClass c g)).trans (ae_toPacket_fromPacket c g))

theorem ae_cartesianPacketLp (f : Lp E 2 (volume : Measure (Shell (2+n)))) :
    ⇑(cartesianPacketLp c n f) =ᵐ[occupationPacketMeasure n]
      fun p => (jac c p : ℂ) • f (c.hbar⁻¹ • p) :=
  ae_toPacketClass c f

theorem ae_cartesianPacketLp_symm (g : Lp E 2 (occupationPacketMeasure n)) :
    ⇑((cartesianPacketLp c n).symm g) =ᵐ[volume]
      fun k => (jac c (c.hbar • k) : ℂ)⁻¹ • g (c.hbar • k) := by
  let T : Lp E 2 (volume : Measure (Shell (2+n))) ≃ₗᵢ[ℂ] Lp E 2 (occupationPacketMeasure n) :=
    cartesianPacketLp c n
  have he : T (fromPacketClass c g) = g := by
    apply Lp.ext
    exact (ae_cartesianPacketLp c (fromPacketClass c g)).trans
      ((ae_toPacket_congr c (ae_fromPacketClass c g)).trans (ae_toPacket_fromPacket c g))
  have hi : T.symm g = fromPacketClass c g := T.injective (by rw [T.apply_symm_apply, he])
  change ⇑(T.symm g) =ᵐ[volume] _
  rw [hi]
  exact ae_fromPacketClass c g

end QG.Scalar.Scattering.AnnularFrame
