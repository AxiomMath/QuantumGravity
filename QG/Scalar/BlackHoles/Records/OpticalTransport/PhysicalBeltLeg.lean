import QG.Scalar.BlackHoles.Records.OpticalTransport.BeltPacketEquation
import QG.Scalar.BlackHoles.Records.OpticalTransport.ActiveOpeningTransport
import QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector
import QG.Scalar.BlackHoles.Barriers.Apertures.AperturePortNormDomain
import QG.Scalar.Geometry.Normalization.EpochProjection

/-! The physical one-particle synthesis of the same installed radial belt. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven Boson
open QG.Scalar.Geometry (amplitudeSpace amplitudePoint amplitudePoint_inner)
open QG.Scalar.Barriers (aperture_mode_valid)
open QG.Scalar.Evaporation (mode_pair)
open private momentum momentum_apply optical_momentum_band from QG.Scalar.BlackHoles.Records.OpticalTransport.OpticalForms
open private opticalPhase opticalPhase_norm from QG.Scalar.BlackHoles.Records.OpticalTransport.BeltOpticalRegularity
open private mass_mul_length from QG.Scalar.BlackHoles.Records.Outgoing.HousingSoftSector
open private radialLp_norm_one from QG.Scalar.BlackHoles.Records.OpticalTransport.ActiveOpeningTransport

variable {c : Constants} {d : Mesh} {R : ℝ} {a : Aperture d R}

private theorem beltLength_pos (c : Constants) : 0 < c.length :=
  Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum)

private def beltLegPoint (c : Constants) (H : Harmonics) (i : ModeIndex) {f : Wave}
    (h : MemLp f 2 volume) : amplitudeSpace :=
  amplitudePoint (dilate_valid (beltLength_pos c) (aperture_mode_valid H i h))

private theorem beltLegPoint_rep (c : Constants) (H : Harmonics) (i : ModeIndex)
    {f : Wave} (h : MemLp f 2 volume) :
    frameRep (beltLegPoint c H i h) =ᵐ[volume] dilate c.length (mode H i f) :=
  frameRep_ampLp (dilate_valid (beltLength_pos c) (aperture_mode_valid H i h))

private theorem beltLegPoint_inner (c : Constants) (H : Harmonics) (i : ModeIndex)
    {f g : Wave} (h : MemLp f 2 volume) (k : MemLp g 2 volume) :
    ⟪beltLegPoint c H i h, beltLegPoint c H i k⟫_ℂ = waveGram f g := by
  rw [beltLegPoint, beltLegPoint, amplitudePoint_inner, dilate_pair (beltLength_pos c),
    mode_pair, ite_eq_left rfl]

private theorem beltLegPoint_add (c : Constants) (H : Harmonics) (i : ModeIndex)
    {f g : Wave} (h : MemLp f 2 volume) (k : MemLp g 2 volume) :
    beltLegPoint c H i (h.add k) = beltLegPoint c H i h + beltLegPoint c H i k := by
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [beltLegPoint_rep c H i (h.add k), frameRep_add
    (beltLegPoint c H i h : RealFrameAmbient) (beltLegPoint c H i k : RealFrameAmbient),
    beltLegPoint_rep c H i h, beltLegPoint_rep c H i k] with p h₀ h₁ h₂ h₃
  change _ = frameRep ((beltLegPoint c H i h : RealFrameAmbient) +
    (beltLegPoint c H i k : RealFrameAmbient)) p
  rw [h₀, h₁, Pi.add_apply, h₂, h₃]
  funext j
  simp only [dilate, mode, Pi.add_apply]
  ring

private theorem beltLegPoint_smul (c : Constants) (H : Harmonics) (i : ModeIndex)
    (z : ℂ) {f : Wave} (h : MemLp f 2 volume) :
    beltLegPoint c H i (h.const_smul z) = z • beltLegPoint c H i h := by
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [beltLegPoint_rep c H i (h.const_smul z),
    frameRep_smul z (beltLegPoint c H i h : RealFrameAmbient),
    beltLegPoint_rep c H i h] with p h₀ h₁ h₂
  change _ = frameRep (z • (beltLegPoint c H i h : RealFrameAmbient)) p
  rw [h₀, h₁, Pi.smul_apply, h₂]
  funext j
  simp only [dilate, mode, Pi.smul_apply, smul_eq_mul]
  ring

private theorem beltLegPoint_congr (c : Constants) (H : Harmonics) (i : ModeIndex)
    {f g : Wave} (h : MemLp f 2 volume) (k : MemLp g 2 volume)
    (he : f =ᵐ[volume] g) : beltLegPoint c H i h = beltLegPoint c H i k := by
  have hh (u : Wave) :
      waveGram u f = waveGram u g := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae he).mono fun p hp => by dsimp; rw [hp]
  have hh' (u : Wave) :
      waveGram f u = waveGram g u := by
    apply integral_congr_ae
    exact (ae_restrict_of_ae he).mono fun p hp => by dsimp; rw [hp]
  have hzero : ‖beltLegPoint c H i h - beltLegPoint c H i k‖ = 0 := by
    have hi := norm_sq_eq_re_inner (𝕜 := ℂ) (beltLegPoint c H i h - beltLegPoint c H i k)
    rw [inner_sub_left, inner_sub_right, inner_sub_right] at hi
    simp only [beltLegPoint_inner, hh, hh', sub_self] at hi
    exact (pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp hi
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

private theorem positiveBand_memLp' {f : Wave} (h : positiveBand f) : MemLp f 2 volume :=
  (h.1 0).continuous.memLp_of_hasCompactSupport h.2.1

/-- The original finite belt, embedded into the physical screened amplitude
space in the specified harmonic. The norm is the original radial norm. -/
def physicalBeltSynthesis (c : Constants) (H : Harmonics) (i : ModeIndex)
    (O : Optics a) : (Dits O.n).E →ₗᵢ[ℂ] amplitudeSpace where
  toLinearMap := {
    toFun := fun v => beltLegPoint c H i (positiveBand_memLp' (O.unit v v).2)
    map_add' v w := by
      rw [← beltLegPoint_add]
      apply beltLegPoint_congr
      exact (opticsSynthesis_ae O (v + w)).symm.trans (by
        rw [map_add]
        exact (Lp.coeFn_add _ _).trans ((opticsSynthesis_ae O v).add (opticsSynthesis_ae O w)))
    map_smul' z v := by
      rw [RingHom.id_apply, ← beltLegPoint_smul]
      apply beltLegPoint_congr
      exact (opticsSynthesis_ae O (z • v)).symm.trans (by
        rw [map_smul]
        exact (Lp.coeFn_smul _ _).trans ((opticsSynthesis_ae O v).const_smul z)) }
  norm_map' v := by
    have hv := norm_sq_eq_re_inner (𝕜 := ℂ)
      (beltLegPoint c H i (positiveBand_memLp' (O.unit v v).2))
    have hI := (beltLegPoint_inner c H i (positiveBand_memLp' (O.unit v v).2)
      (positiveBand_memLp' (O.unit v v).2)).trans (O.unit v v).1
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      (hv.trans ((congrArg Complex.re hI).trans (norm_sq_eq_re_inner (𝕜 := ℂ) v).symm))

theorem physicalBeltSynthesis_rep (c : Constants) (H : Harmonics) (i : ModeIndex)
    (O : Optics a) (v : (Dits O.n).E) :
    frameRep (physicalBeltSynthesis c H i O v) =ᵐ[volume]
      dilate c.length (mode H i (O.V v)) :=
  beltLegPoint_rep c H i (positiveBand_memLp' (O.unit v v).2)

/-- Frequency multiplication before compressing back to the installed belt,
in the dimensionless schedule units. -/
def physicalBeltFrequency (c : Constants) (H : Harmonics) (i : ModeIndex)
    (O : Optics a) (v : (Dits O.n).E) : amplitudeSpace :=
  beltLegPoint c H i (positiveBand_memLp' (optical_momentum_band (O.unit v v).2))

theorem physicalBeltFrequency_rep (c : Constants) (H : Harmonics) (i : ModeIndex)
    (O : Optics a) (v : (Dits O.n).E) :
    ∀ᵐ k ∂volume, frameRep (physicalBeltFrequency c H i O v) k =
      ((c.length * ‖k‖ : ℝ) : ℂ) • frameRep (physicalBeltSynthesis c H i O v) k := by
  filter_upwards [beltLegPoint_rep c H i
    (positiveBand_memLp' (optical_momentum_band (O.unit v v).2)),
    physicalBeltSynthesis_rep c H i O v] with k h₁ h₂
  rw [show frameRep (physicalBeltFrequency c H i O v) k = _ from h₁, h₂]
  funext j
  simp only [dilate, mode, momentum_apply, Pi.smul_apply, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (beltLength_pos c).le]
  ring

theorem physicalBeltEnergy_rep (c : Constants) (H : Harmonics) (i : ModeIndex)
    (O : Optics a) (v : (Dits O.n).E) :
    ∀ᵐ k ∂volume, frameRep (c.mass • physicalBeltFrequency c H i O v : amplitudeSpace) k =
      ((c.hbar * ‖k‖ : ℝ) : ℂ) • frameRep (physicalBeltSynthesis c H i O v) k := by
  have h := frameRep_smul (c.mass : ℂ) (physicalBeltFrequency c H i O v : RealFrameAmbient)
  filter_upwards [h, physicalBeltFrequency_rep c H i O v] with k h₁ h₂
  change frameRep ((c.mass : ℂ) • (physicalBeltFrequency c H i O v : RealFrameAmbient)) k = _
  rw [h₁, Pi.smul_apply, h₂, smul_smul, ← Complex.ofReal_mul, ← mul_assoc, mass_mul_length]

/-- The physical omitted frequency has exactly the radial projection-error
norm. Here the cutoff and compression are the original installed ones. -/
theorem physicalBeltFrequency_projection_error (c : Constants) (H : Harmonics)
    (i : ModeIndex) (O : Optics a) (v : (Dits O.n).E) :
    let w := radialLp (optical_momentum_band (O.unit v v).2)
    ‖physicalBeltFrequency c H i O v - physicalBeltSynthesis c H i O (O.H v)‖ =
      ‖w - opticsProjection O w‖ := by
  dsimp only
  let hm := optical_momentum_band (O.unit v v).2
  let hf := (O.unit (O.H v) (O.H v)).2
  let p := beltLegPoint c H i (positiveBand_memLp' hm)
  let q := beltLegPoint c H i (positiveBand_memLp' hf)
  let w := radialLp hm
  let z := radialLp hf
  have hz : z = opticsProjection O w := by
    rw [← opticsSynthesis_analysis, opticsAnalysis_momentum]
    exact Lp.ext ((radialLp_ae hf).trans (opticsSynthesis_ae O (O.H v)).symm)
  change ‖p - q‖ = ‖w - opticsProjection O w‖
  rw [← hz]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ)]
  have hp : ‖p‖ ^ 2 = ‖w‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) p).trans
      ((congrArg Complex.re ((beltLegPoint_inner c H i _ _).trans
        (radialLp_inner hm hm).symm)).trans (norm_sq_eq_re_inner (𝕜 := ℂ) w).symm)
  have hq : ‖q‖ ^ 2 = ‖z‖ ^ 2 :=
    (norm_sq_eq_re_inner (𝕜 := ℂ) q).trans
      ((congrArg Complex.re ((beltLegPoint_inner c H i _ _).trans
        (radialLp_inner hf hf).symm)).trans (norm_sq_eq_re_inner (𝕜 := ℂ) z).symm)
  have hpair : ⟪p, q⟫_ℂ = ⟪w, z⟫_ℂ :=
    (beltLegPoint_inner c H i _ _).trans (radialLp_inner hm hf).symm
  rw [hp, hq, hpair]

variable {F : Barrier} {s₀ : ℕ} {t : Schedule F d R s₀}

theorem beltPacket_norm_le (L : Route t) (hR : 0 < R) (u : t.Port) (q : ℝ) :
    ‖beltPacket L hR u q‖ ≤ 1 := by
  let v := opticsAnalysis L.light (radialLp (packet_positiveBand L hR u q))
  calc
    ‖beltPacket L hR u q‖ ≤ ‖opticalPhase L (L.m q)‖ * ‖v‖ := (opticalPhase _ _).le_opNorm _
    _ ≤ ‖v‖ := mul_le_of_le_one_left (norm_nonneg _) (opticalPhase_norm _ _)
    _ ≤ ‖radialLp (packet_positiveBand L hR u q)‖ := opticsAnalysis_norm_le _ _
    _ = 1 := radialLp_norm_one (packet_unitWave L hR u q)

end QG.Scalar.Records
