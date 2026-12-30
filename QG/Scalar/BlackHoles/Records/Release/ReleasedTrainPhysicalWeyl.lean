import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainFibreChart
import QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy
import QG.Scalar.Laboratory.Resets.ResetSchwartzQuadratures
import QG.Scalar.Laboratory.Resets.ResetWhiteSpan

/-! The ordinary and adapted finite embeddings use the original physical
Weyl action on the entire finite oscillator factor. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.Boson QG.Oscillator QG.Approximation QG.Recognition
open QG.Witness QG.Scalar.Laboratory

namespace QG.Scalar.Records

open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding
open private resetOrdinary_vacuumEmbedding from QG.Scalar.Laboratory.Resets.ResetOrdinaryEnergy
open private coordinateVacuum_spec joinPhase joinPhase_weight pair_smul_both
  from QG.Scalar.Laboratory.Paths.PathCoordinateJoin

variable {H : Hilbert} {n : ℕ}

/-- The canonical position-cylinder embedding takes the full coordinate
vacuum to the original physical vacuum. -/
theorem releaseCylinderEmbedding_vacuum (S : Sectors H) (b : WhiteBasis) (n : ℕ) :
    cylinderVacuumEmbedding S b n (coordinateVacuum n) = S.vac := by
  obtain ⟨K, F, v, _, hv, hF⟩ := resetOrdinary_split S b n
  exact (resetOrdinary_vacuumEmbedding S b F hF v hv (coordinateVacuum n)).symm.trans hv

/-- The same embedding intertwines both full Weyl quadratures and keeps
the actual ambient spectator fixed. -/
theorem releaseCylinderEmbedding_weyl (S : Sectors H) (b : WhiteBasis)
    (z : PhaseSpace n) (u : Osc n) :
    cylinderVacuumEmbedding S b n (weylCoord 1 z.fst z.snd u) =
      S.displacement (resetPlaneAmplitude b z) (cylinderVacuumEmbedding S b n u) := by
  obtain ⟨K, F, v, _, hv, hF⟩ := resetOrdinary_split S b n
  let P := resetOrdinary_vacuumEmbedding S b F hF v hv
  rw [← P (weylCoord 1 z.fst z.snd u), ← P u]
  exact ((F.first (unitaryOp (H := oscillatorSpace n) (weylCoord 1 z.fst z.snd)) u v).symm).trans
    (DFunLike.congr_fun (hF z) (F.pair u v))

/-- Remove the positive Gaussian factor from the ordinary Weyl orbit
of the Schrödinger vacuum. -/
def releaseCoordinateCoherent (z : PhaseSpace n) : Osc n :=
  ((weightG 1 z : ℂ)⁻¹) • weylCoord 1 z.fst z.snd (coordinateVacuum n)

theorem releaseCoordinateCoherent_total (n : ℕ) :
    Total (releaseCoordinateCoherent (n := n)) := by
  rw [totalSpan]
  apply ((totalSpan _).mp (coordinateVacuum_spec n).2).mono
  apply Submodule.span_le.mpr
  rintro _ ⟨z, rfl⟩
  have hn := Complex.ofReal_ne_zero.mpr (weightG_pos 1 z).ne'
  have h := Submodule.subset_span (R := ℂ) (Set.mem_range_self z : releaseCoordinateCoherent z ∈
    Set.range (releaseCoordinateCoherent (n := n)))
  change weylCoord 1 z.fst z.snd (show Osc n from coordinateVacuum n) ∈ _
  have hs := (Submodule.span ℂ _).smul_mem (weightG 1 z : ℂ) h
  simp only [releaseCoordinateCoherent, smul_inv_smul₀ hn] at hs
  exact hs

/-- The unnormalized coordinate coherent vector goes to the ordinary
physical exponential vector with the exact white-plane amplitude. -/
theorem releaseCylinderEmbedding_coherent (S : Sectors H) (b : WhiteBasis)
    (z : PhaseSpace n) :
    cylinderVacuumEmbedding S b n (releaseCoordinateCoherent z) =
      S.expVec (resetPlaneAmplitude b z) := by
  have hW := resetOrdinaryPlane_vacuum S b z
  change ⟪S.expVec 0, S.displacement (resetPlaneAmplitude b z) (S.expVec 0)⟫_ℂ =
    (weightG 1 z : ℂ) at hW
  rw [S.displacement_expect (resetPlaneAmplitude_valid b z)] at hW
  have hn := Complex.ofReal_ne_zero.mpr (weightG_pos 1 z).ne'
  rw [releaseCoordinateCoherent, map_smul,
    releaseCylinderEmbedding_weyl S b z (coordinateVacuum n), releaseCylinderEmbedding_vacuum]
  change _ • S.displacement (resetPlaneAmplitude b z) (S.expVec 0) = _
  rw [S.displacement_vac (resetPlaneAmplitude_valid b z), hW, inv_smul_smul₀ hn]

set_option backward.isDefEq.respectTransparency false in
/-- On a joined oscillator split, the two normalized coherent factors
give the full finite coherent vector, with no scalar left over. -/
theorem releaseCoordinateCoherent_join {m : ℕ}
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (hV : J.pair (coordinateVacuum n) (coordinateVacuum m) = coordinateVacuum (n + m))
    (hW : ∀ (q p : Coord n) (r s : Coord m),
      J.left.pull (unitaryOp (H := oscillatorSpace n) (weylCoord 1 q p)) *
        J.right.pull (unitaryOp (H := oscillatorSpace m) (weylCoord 1 r s)) =
          unitaryOp (H := oscillatorSpace (n + m)) (weylCoord 1 (joinCoord q r) (joinCoord p s)))
    (z : PhaseSpace n) (w : PhaseSpace m) :
    J.pair (releaseCoordinateCoherent z) (releaseCoordinateCoherent w) =
      releaseCoordinateCoherent (WithLp.toLp 2 (joinCoord z.fst w.fst, joinCoord z.snd w.snd)) := by
  have h := DFunLike.congr_fun (hW z.fst z.snd w.fst w.snd)
    (J.pair (coordinateVacuum n) (coordinateVacuum m))
  rw [mul_apply_eq_comp, J.second, J.first, hV] at h
  change _ = releaseCoordinateCoherent (joinPhase z w)
  rw [releaseCoordinateCoherent, releaseCoordinateCoherent, releaseCoordinateCoherent,
    pair_smul_both, joinPhase_weight, mul_inv_rev, mul_comm ((weightG 1 w : ℂ)⁻¹)]
  exact congrArg (((weightG 1 z : ℂ)⁻¹ * (weightG 1 w : ℂ)⁻¹) • ·) h

/-- A prescribed prefix containing the train's real quadrature span
recovers each actual packet in the same physical momentum measure. -/
theorem releasedTrain_packet_plane_of_prefix {m : ℕ} (packet : Fin m → Amp)
    (hPacket : ∀ j, Amplitude (packet j)) (b : WhiteBasis) (d : ℕ)
    (hSpan : RetainedTrain.trainWhiteSpan packet ≤ Submodule.span ℝ (b '' Set.Iio d))
    (j : Fin m) :
    resetPlaneAmplitude b (resetPlanePoint b d (packet j)) =ᵐ[volume] packet j := by
  apply resetPlaneAmplitude_recovers b d (hPacket j)
  · exact hSpan (Submodule.subset_span ⟨(j,false), by simp [RetainedTrain.quadrature]⟩)
  · apply hSpan
    rw [resetMomentum]
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨(j,true), by simp [RetainedTrain.quadrature]⟩

/-- Both white quadratures of each actual train packet have a finite prefix
realization, on one white basis and with no modification to the packet. -/
theorem releasedTrain_exists_packet_white_prefix {m : ℕ} (packet : Fin m → Amp)
    (hPacket : ∀ j, Amplitude (packet j)) :
    ∃ (b : WhiteBasis) (d : ℕ) (z : Fin m → PhaseSpace d),
      Submodule.span ℝ (b '' Set.Iio d) = RetainedTrain.trainWhiteSpan packet ∧
      ∀ j, resetPlaneAmplitude b (z j) =ᵐ[volume] packet j := by
  obtain ⟨b, d, hSpan⟩ := resetWhiteSpan_exact (RetainedTrain.trainWhiteSpan packet) inferInstance
  exact ⟨b, d, fun j => resetPlanePoint b d (packet j), hSpan,
    releasedTrain_packet_plane_of_prefix packet hPacket b d hSpan.ge⟩

/-- At the phase coordinate of any original packet, the physical
displacement intertwines the same canonical field inclusion. -/
theorem releaseCylinderEmbedding_packetWeyl (S : Sectors H) (b : WhiteBasis)
    (f : Amp) (hf : Amplitude f) (z : PhaseSpace n)
    (hz : resetPlaneAmplitude b z =ᵐ[volume] f) (u : Osc n) :
    cylinderVacuumEmbedding S b n (weylCoord 1 z.fst z.snd u) =
      S.displacement f (cylinderVacuumEmbedding S b n u) := by
  rw [releaseCylinderEmbedding_weyl, S.displacement_congr (resetPlaneAmplitude_valid b z) hf hz]

end QG.Scalar.Records
