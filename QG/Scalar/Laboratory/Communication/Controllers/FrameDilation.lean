import QG.Scalar.Laboratory.Communication.Apertures.PacketMap
import QG.Scalar.Laboratory.Controls.HighPackets
import QG.Recognition.Transport

/-! Dilation of a position section with its exact carrier phase. -/

noncomputable section

open MeasureTheory
open scoped BigOperators

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition
open ScalarModel.Lab (Envelopes Forty bandSlot packet side)
open private cis_add_l from QG.Scalar.Laboratory.Controls.HighPackets

set_option autoImplicit false

private def frameCarrierAngle (j : ℕ) (X : Forty) (i : Fin 40) : ℝ :=
  physicalS j * side i * bandSlot j i * X i 2

/-- The ratio of the stage-j and stage-zero carrier characters. -/
def frameDilationPhase (j : ℕ) (X : Forty) : ℂ :=
  ∏ i, cis (frameCarrierAngle j X i - frameCarrierAngle 0 X i)

private theorem frameDilationPhase_continuous (j : ℕ) : Continuous (frameDilationPhase j) := by
  unfold frameDilationPhase
  apply continuous_finsetProd
  intro i _
  unfold frameCarrierAngle cis
  fun_prop

private theorem frameDilationPhase_norm (j : ℕ) (X : Forty) : ‖frameDilationPhase j X‖ = 1 := by
  simp only [frameDilationPhase, norm_prod, cis, Complex.norm_exp_I_mul_ofReal, Finset.prod_const_one]

private theorem frameDilationPhase_packet (j : ℕ) (E : Envelopes) (X : Forty) :
    frameDilationPhase j X * packet E 0 X = packet E j X := by
  let f (i : Fin 40) : ℂ := (E.ξ ^ (-3 / 2 : ℝ) : ℝ) * E.F i (E.ξ⁻¹ • (X i - ScalarModel.Lab.centres i))
  change (∏ i, cis (frameCarrierAngle j X i - frameCarrierAngle 0 X i)) *
    (∏ i, f i * cis (frameCarrierAngle 0 X i)) = ∏ i, f i * cis (frameCarrierAngle j X i)
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by rw [mul_left_comm, ← cis_add_l, sub_add_cancel]

variable {c : Constants} {x : Realized c}

private theorem dilateFrame_memLp (S : Sectors x.H) (j : ℕ) (u : FrameSpace x.H) :
    MemLp (fun X => frameDilationPhase j X • S.scaling (physicalS j) (u X)) 2 volume := by
  apply (Lp.memLp u).of_le
  · exact (frameDilationPhase_continuous j).aestronglyMeasurable.smul
      ((S.scaling (physicalS j)).continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable u))
  · exact ae_of_all _ fun X => by
      rw [norm_smul, frameDilationPhase_norm, LinearIsometryEquiv.norm_map, one_mul]

/-- Change the carrier phase from stage zero to stage j and dilate the
Hilbert-space vector in each position fibre. -/
def dilateFrame (S : Sectors x.H) (j : ℕ) : FrameSpace x.H →ₗᵢ[ℂ] FrameSpace x.H :=
  let F (u : FrameSpace x.H) := (dilateFrame_memLp S j u).toLp _
  have hF (u : FrameSpace x.H) :
      F u =ᵐ[volume] fun X => frameDilationPhase j X • S.scaling (physicalS j) (u X) :=
    (dilateFrame_memLp S j u).coeFn_toLp
  { toFun := F
    map_add' := fun u v => by
      apply Lp.ext
      filter_upwards [hF (u + v), hF u, hF v, Lp.coeFn_add u v, Lp.coeFn_add (F u) (F v)]
        with X ha hu hv h₁ h₂
      rw [ha, h₂, Pi.add_apply, h₁, Pi.add_apply, hu, hv, map_add, smul_add]
    map_smul' := fun a u => by
      apply Lp.ext
      filter_upwards [hF (a • u), hF u, Lp.coeFn_smul a u, Lp.coeFn_smul a (F u)]
        with X ha hu h₁ h₂
      rw [RingHom.id_apply, ha, h₂, Pi.smul_apply, h₁, Pi.smul_apply, hu, map_smul, smul_comm]
    norm_map' := fun u => by
      change ‖(dilateFrame_memLp S j u).toLp _‖ = ‖u‖
      rw [Lp.norm_toLp, Lp.norm_def u]
      congr 1
      apply eLpNorm_congr_norm_ae (dilateFrame_memLp S j u).aestronglyMeasurable
        (Lp.aestronglyMeasurable u)
      exact ae_of_all _ fun X => by
        rw [norm_smul, frameDilationPhase_norm, LinearIsometryEquiv.norm_map, one_mul] }

theorem dilateFrame_ae (S : Sectors x.H) (j : ℕ) (u : FrameSpace x.H) :
    dilateFrame S j u =ᵐ[volume] fun X => frameDilationPhase j X • S.scaling (physicalS j) (u X) :=
  (dilateFrame_memLp S j u).coeFn_toLp

theorem dilateFrame_packetMap (S : Sectors x.H) (j : ℕ) (E : Envelopes) (v : x.H.E) :
    dilateFrame S j (packetMap x E 0 v) = packetMap x E j (S.scaling (physicalS j) v) := by
  apply Lp.ext
  filter_upwards [dilateFrame_ae S j (packetMap x E 0 v), packetMap_ae E 0 v,
    packetMap_ae E j (S.scaling (physicalS j) v)] with X hD h₀ hj
  rw [hD, h₀, hj, map_smul, smul_smul, frameDilationPhase_packet]

theorem dilateFrame_row (S : Sectors x.H) (j : ℕ) (Q : Op x.H) (u : FrameSpace x.H) :
    dilateFrame S j (Q.compLp u) =
      (carry (S.scaling (physicalS j)) Q).compLp (dilateFrame S j u) := by
  apply Lp.ext
  filter_upwards [dilateFrame_ae S j (Q.compLp u), Q.coeFn_compLp u, dilateFrame_ae S j u,
    (carry (S.scaling (physicalS j)) Q).coeFn_compLp (dilateFrame S j u)] with X hD hQ hu hCarry
  rw [hD, hQ, hCarry, hu, map_smul, carryAt]

end QG.Scalar.Measurements.Laboratory
