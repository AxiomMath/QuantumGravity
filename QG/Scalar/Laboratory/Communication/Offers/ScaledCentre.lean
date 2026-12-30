import QG.Scalar.Laboratory.Communication.Offers.AlignedHead
import QG.Scalar.Laboratory.Communication.Offers.ScaledWaitCentre
import QG.Scalar.Laboratory.Communication.Offers.ScaledLiftCentre

/-! Exact dilation of the two full centre column sums to the physical stock. -/

noncomputable section

open Set
open scoped ENNReal

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Canonical.Timing
open ScalarModel.Lab (Ordinary Means Step centres)

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {j : ℕ} {ε : ℝ}
  {O : Ordinary A} {O' : Ordinary A'} {y : Means ι} {g : List (Step ι)}
  {slots slots' : List (ℝ × ℝ)}

/-- The complete pre-opening and reached column errors at the physical
centres, for arbitrary rows in the tested set and either sign of the waits. -/
structure PhysicalCentreEstimates (U : StockBand A' j ε)
    {C' : Circle O' (physicalS j) ε y g slots'} (P' : Trajectory C')
    (s : Preset) (τ' : State x.H) (v' : ℕ → x.H.E) (V' : Set (Op x.H)) (η : ℝ) : Prop where
  pre : ∀ a ∈ Icc (-(physicalS j)) (4 * physicalS j),
    centreColumnError (fun i => lowWait U centres (a + physicalS j) (τ'.vec i))
      (fun i => liftPacket U.modes C' s a (fun θ => P'.U θ a (v' i))) ≤ ENNReal.ofReal (η ^ 2)
  post : ∀ Q ∈ V', ∀ t ∈ Icc (-(physicalS j)) (4 * physicalS j),
    ∀ a ∈ Icc (-(physicalS j)) (4 * physicalS j),
    centreColumnError (fun i => lowWait U centres (a - t)
      (Q (lowWait U centres (t + physicalS j) (τ'.vec i))))
      (fun i => liftPacket U.modes C' s a (fun θ =>
        P'.U θ a ((P'.U θ t).symm (Q (P'.U θ t (v' i)))))) ≤ ENNReal.ofReal (η ^ 2)

private theorem normalized_circle_date {L t : ℝ} (hL : 0 < L) (ht : t ∈ Icc (-L) (4 * L)) :
    t / L ∈ Icc (-(1 : ℝ)) (4 * 1) := by
  exact ⟨(le_div_iff₀ hL).mpr (by simpa only [neg_mul, one_mul] using ht.1),
    (div_le_iff₀ hL).mpr (by simpa only [mul_one] using ht.2)⟩

variable (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hq : A'.q = dilate (physicalS j) ∘ A.q) (hp : A'.p = dilate (physicalS j) ∘ A.p)
  {C : Circle O 1 ε y g slots}

local notation "J" => S.scaling (physicalS j)

/-- Carry the actual ordinary pulse and shifted reset lists using the
same dilation as the bank, drive and trajectory. Both full errors keep
their unit-scale squared tolerance. -/
theorem circleCentreEstimates_scaling (hF : x.F = S.fock c.hbar)
    (U : StockBand A' j ε) (hB : U.B = QG.Scalar.Laboratory.LabTriangle.triangle)
    (P : Trajectory C) (B : DialBank x U.r) (s : Preset) {d : Op x.H} (hd : IsSelfAdjoint d)
    (hDrive : U.d = carry J d)
    (τ τ' : State x.H) (hPulse : ∀ i, τ'.vec i = J (τ.vec i))
    (v v' : ℕ → x.H.E) (hVec : ∀ i, v' i = J (v i))
    (V : Set (Op x.H)) {η : ℝ} (hCentre : CircleCentreEstimates P B s d hd τ v V η) :
    let hL : 0 < physicalS j := by unfold physicalS; positivity
    U.modes = ScaledBank.bank S hF hL B →
      PhysicalCentreEstimates U (ScaledTrajectory.trajectory a S b hx hL hq hp P)
        s τ' v' (carry J '' V) η := by
  dsimp only
  intro hModes
  have hL : 0 < physicalS j := by unfold physicalS; positivity
  let C' := ScaledCircle.circle a S b hx hL hq hp C
  let P' := ScaledTrajectory.trajectory a S b hx hL hq hp P
  constructor
  · intro u hu
    have hWait (i : ℕ) : lowWait U centres (u + physicalS j) (τ'.vec i) =
        J (circleWait d hd (u / physicalS j + 1) (τ.vec i)) := by
      rw [hPulse, lowWait_at_centres_carry U hB J hd hDrive, add_div, div_self hL.ne']
    have hLift (i : ℕ) :
        liftPacket U.modes C' s u (fun θ => P'.U θ u (v' i)) =
          J (circlePreLift P B s (u / physicalS j) (v i)) := by
      rw [hModes, hVec]
      exact ScaledEntry.liftPacket_trajectory a S b hx hL hq hp C hF B s u P (v i)
    change centreColumnError _ (fun i => liftPacket U.modes C' s u (fun θ => P'.U θ u (v' i))) ≤ _
    unfold centreColumnError
    simp_rw [hWait, hLift, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hCentre.pre ⟨_, normalized_circle_date hL hu⟩
  · rintro _ ⟨R, hR, rfl⟩ t ht u hu
    have hWait (i : ℕ) :
        lowWait U centres (u - t) (carry J R (lowWait U centres (t + physicalS j) (τ'.vec i))) =
          J (circleWait d hd (u / physicalS j - t / physicalS j)
            (R (circleWait d hd (t / physicalS j + 1) (τ.vec i)))) := by
      rw [hPulse, lowWait_at_centres_carry U hB J hd hDrive (t + physicalS j), carryAt,
        lowWait_at_centres_carry U hB J hd hDrive (u - t), add_div, div_self hL.ne', sub_div]
    have hLift (i : ℕ) :
        liftPacket U.modes C' s u (fun θ => P'.U θ u ((P'.U θ t).symm (carry J R (P'.U θ t (v' i))))) =
          J (circlePostLift P B s (t / physicalS j) (u / physicalS j) R (v i)) := by
      rw [hModes, hVec]
      exact liftPacket_opened_scaling a S b hx hL hq hp hF B s P t u R (v i)
    change centreColumnError _ (fun i => liftPacket U.modes C' s u
      (fun θ => P'.U θ u ((P'.U θ t).symm (carry J R (P'.U θ t (v' i)))))) ≤ _
    unfold centreColumnError
    simp_rw [hWait, hLift, ← map_sub, LinearIsometryEquiv.norm_map]
    exact hCentre.post R hR ⟨_, normalized_circle_date hL ht⟩ ⟨_, normalized_circle_date hL hu⟩

end QG.Scalar.Measurements.Laboratory
