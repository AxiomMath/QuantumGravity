import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainReachedWeyl
import QG.Scalar.BlackHoles.Records.Release.ReleasedTrainSchwartzPhase
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.Laboratory.Resets.JoinedCubicMultiplier

/-! The original reached occupation is a bounded Hermite contraction in
a compatible finite adapted coordinate system. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Oscillator QG.Approximation
open QG.Recognition QG.Witness QG.Scalar.Laboratory QG.Canonical.TrainTransfer

namespace QG.Scalar.Records

open RetainedTrain QG.Scalar.Geometry.PriorGaussian
open private cylinderVacuumEmbedding from QG.Scalar.Laboratory.Resets.CylinderVacuumEmbedding

variable {c : Constants} {x : Realized c} {n m : ℕ} {packet : Fin m → Amp}

/-- The normalized packet ket in the coordinate occupation basis. -/
def releasePacketKet (i : Fin m → ℕ) : Osc m :=
  occupationBasis (H := oscillatorSpace m) one_pos (LinearIsometryEquiv.refl ℂ (Osc m)) i

theorem releasePacketKet_norm (i : Fin m → ℕ) : ‖releasePacketKet i‖ = 1 :=
  (occupationBasis (H := oscillatorSpace m) one_pos
    (LinearIsometryEquiv.refl ℂ (Osc m))).orthonormal.norm_eq_one i

/-- Conjugate the prescribed occupation in the packet leg. This map is
linear in the incoming column. -/
def releaseOccupationContract
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (i : Fin m → ℕ) : Osc (n + m) →L[ℂ] Osc n :=
  (pairWith J (releasePacketKet i)).adjoint

theorem releaseOccupationContract_pair
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (i : Fin m → ℕ) (u : Osc n) (v : Osc m) :
    releaseOccupationContract J i (J.pair u v) = ⟪releasePacketKet i, v⟫_ℂ • u :=
  pairWith_adjoint J u v (releasePacketKet i)

set_option backward.isDefEq.respectTransparency false in
theorem releaseOccupationContract_norm_le
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (i : Fin m → ℕ) : ‖releaseOccupationContract J i‖ ≤ 1 := by
  change ‖(pairWith J (releasePacketKet i)).adjoint‖ ≤ 1
  rw [LinearIsometryEquiv.norm_map]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => ?_
  change ‖J.pair u (releasePacketKet i)‖ ≤ _
  rw [pairNorm J u (releasePacketKet i), releasePacketKet_norm, mul_one, one_mul]

/-- Ordinary cylinder embedding after undoing the real adapted change of
coordinates. The target is still the original field and its fixed vacuum. -/
def releaseAdaptedEmbedding (S : Sectors x.H) (b : WhiteBasis)
    (e : Coord (n + m) ≃L[ℝ] Coord (n + m)) : Between (oscillatorSpace (n + m)) x.H :=
  (cylinderVacuumEmbedding S b (n + m)).toContinuousLinearMap.comp
    (linearChange e).symm.toLinearIsometry.toContinuousLinearMap

/-- Incoming compatibility for an adapted coordinate system. The two coherent
families span the two coordinate factors. The physical amplitudes have the
displayed packet coordinates and retain the same complementary wave when
those coordinates are set to zero. The zero packet vector is the ordinary
coordinate vacuum. -/
structure ReleaseAdaptedBasis (S : Sectors x.H) (b : WhiteBasis)
    (e : Coord (n + m) ≃L[ℝ] Coord (n + m))
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m))) where
  retained : Osc n → Osc n
  packetCoherent : (Fin m → ℂ) → Osc m
  retained_total : Total retained
  packet_total : Total packetCoherent
  packet_zero : packetCoherent 0 = coordinateVacuum m
  packet_inner : ∀ i z, ⟪releasePacketKet i, packetCoherent z⟫_ℂ =
    ∏ j, z j ^ i j / Real.sqrt (i j).factorial
  physical : Osc n → (Fin m → ℂ) → ValidAmp
  coordinates : ∀ a z j, pairAmp (packet j) (physical a z).val = z j
  remainder : ∀ a z,
    retainedTrainExchangeRemainder packet (physical a z).val = (physical a 0).val
  incoming : ∀ a z,
    releaseAdaptedEmbedding S b e (J.pair (retained a) (packetCoherent z)) =
      x.F.expVec (physical a z).val

set_option backward.isDefEq.respectTransparency false in
/-- Every input in the compatible coordinate chart has the actual exchange
fibre given by the occupation contraction and reattachment of the emptied
packet vacuum. -/
theorem retainedTrainExchangeFibre_adapted (reset : Reset x packet) (S : Sectors x.H)
    (b : WhiteBasis) (e : Coord (n + m) ≃L[ℝ] Coord (n + m))
    (J : Split (oscillatorSpace n) (oscillatorSpace m) (oscillatorSpace (n + m)))
    (A : ReleaseAdaptedBasis (packet := packet) S b e J)
    (i : Fin m → ℕ) (g : Osc (n + m)) :
    retainedTrainExchangeFibre reset i (x.J (releaseAdaptedEmbedding S b e g)) =
      releaseAdaptedEmbedding S b e (J.pair (releaseOccupationContract J i g) (coordinateVacuum m)) := by
  let E := releaseAdaptedEmbedding S b e
  let left := (retainedTrainExchangeFibre reset i).comp
    (x.J.toLinearIsometry.toContinuousLinearMap.comp E)
  let right := E.comp ((pairWith J (coordinateVacuum m)).comp (releaseOccupationContract J i))
  suffices h : left = right from DFunLike.congr_fun h g
  apply onTotal (pairTotal J)
  rintro ⟨u,v⟩
  have hp (a : Osc n) (z : Fin m → ℂ) :
      left (J.pair (A.retained a) (A.packetCoherent z)) =
        right (J.pair (A.retained a) (A.packetCoherent z)) := by
    change retainedTrainExchangeFibre reset i (x.J (releaseAdaptedEmbedding S b e
      (J.pair (A.retained a) (A.packetCoherent z)))) =
      releaseAdaptedEmbedding S b e (pairWith J (coordinateVacuum m)
        (releaseOccupationContract J i (J.pair (A.retained a) (A.packetCoherent z))))
    rw [A.incoming, retainedTrainExchangeFibre_coherent reset i (A.physical a z).property,
      releaseOccupationContract_pair, map_smul, map_smul, A.packet_inner, A.remainder]
    change retainedTrainExchangeCoefficient packet i (A.physical a z).val • x.F.expVec (A.physical a 0).val =
      (∏ j, z j ^ i j / Real.sqrt (i j).factorial) •
        releaseAdaptedEmbedding S b e (J.pair (A.retained a) (coordinateVacuum m))
    rw [← A.packet_zero, A.incoming]
    simp only [retainedTrainExchangeCoefficient, A.coordinates]
  have hu (z : Fin m → ℂ) :
      left (J.pair u (A.packetCoherent z)) = right (J.pair u (A.packetCoherent z)) := by
    have h : left.comp (pairWith J (A.packetCoherent z)) =
        right.comp (pairWith J (A.packetCoherent z)) :=
      onTotal A.retained_total fun a => hp a z
    exact DFunLike.congr_fun h u
  have hv : left.comp (pairWith (swapLegs J) u) = right.comp (pairWith (swapLegs J) u) :=
    onTotal A.packet_total hu
  exact DFunLike.congr_fun hv v

end QG.Scalar.Records
