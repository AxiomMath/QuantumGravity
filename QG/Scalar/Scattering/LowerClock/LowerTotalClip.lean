import QG.Scalar.Scattering.Radial.RadialGeneratorForm
import QG.Scalar.Scattering.LowerClock.LowerAngularClip
import QG.Scalar.Scattering.LowerClock.LowerClockTotalEnds

/-! Clipped number powers for the physical total lower-clock action. -/

noncomputable section
open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical LogMass QG.Spectral

open private collisionColumn collisionColumn_graph from QG.Scalar.Scattering.UpperClock.Operators.UpperCellForm
open private lowerClip_boundedEnergy from QG.Scalar.Scattering.LowerClock.LowerAngularClip

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
variable {ϑ : Cutoff} {w : ℕ → Option ℝ}

/-- On the collision core the real part of the total lower-clock action has
one clipped number-power bound for all upper clipping levels. -/
theorem lowerTotalClip (h : FullCollisionCoreBounds p A) (g : GeneratorLaw p A true)
    (hr : OrdinaryBandReserve p A) (T : Carrier x ϑ w) (hT : star T.op = -T.op)
    {B : ℝ} (hB : 0 ≤ B) (r : ℕ) :
    ∃ C ≥ (0 : ℝ), ∀ L : ℕ, ∀ u : collisionCoreSubmodule x,
      let W := radialClip (radialNumber x) 0 L r
      |(⟪W u, W (LowerClock.totalAction g T B u)⟫_ℂ).re| ≤ C * ‖W u‖^2 := by
  obtain ⟨E, hE, hentries⟩ := radialEntries_number h g hr hB
  obtain ⟨C, hC, hcomm⟩ := radialEntries_commutator r
  let P := LowerClock.low x B
  let D := LowerClock.totalRadial T B
  have hCD : 0 ≤ C * E * ‖D‖ := by positivity
  refine ⟨C * E * ‖D‖, hCD, ?_⟩
  intro L u W
  let v := P u
  let K₁ := collisionColumn g (1 : Op x.H) (fun _ h => h)
  let K₂ := collisionColumn g D (fun _ h => LowerClock.totalRadial_core T B h)
  have hPP (a : x.H.E) : P (P a) = P a := DFunLike.congr_fun (LowerClock.low_idempotent B) a
  have hDP (a : x.H.E) : D (P a) = D a := by
    change P (T.op (P (P a))) = P (T.op (P a))
    rw [hPP]
  have hEv : boundedEnergy x B v := LowerClock.low_boundedEnergy B _
  obtain ⟨N, _, _, hN⟩ := u.property
  have hvN : finiteCount x N v := LowerClock.low_finiteCount B hN
  have hv : v ∈ collisionCore x := ⟨N, B, hEv, hvN⟩
  have hw : W v ∈ collisionCore x :=
    ⟨N, B, lowerClip_boundedEnergy L r hEv, lowerClip_finiteCount L r hvN⟩
  have hWE : boundedEnergy x B (W v) := lowerClip_boundedEnergy L r hEv
  have hyu : Graph x.K.operator u (K₁ u) := collisionColumn_graph g (1 : Op x.H) (fun _ h => h) u
  have hy : Graph x.K.operator v (P (K₁ u)) := LowerClock.low_graph g B hyu
  have hz : Graph x.K.operator (D v) (K₂ u) := by
    change Graph x.K.operator (D (P u)) (K₂ u)
    rw [hDP]
    exact collisionColumn_graph g D (fun _ h => LowerClock.totalRadial_core T B h) u
  have hW : IsSelfAdjoint W := radialClip_selfAdjoint (radialNumber x) 0 L r
  have hWD : Commute W D := lowerClip_total_commute T B L r
  have hWP : Commute W P := lowerClip_low_commute x B L r
  have hDcore (a : x.H.E) (ha : a ∈ collisionCore x) : D a ∈ collisionCore x :=
    LowerClock.totalRadial_core T B ha
  have hDb (a : x.H.E) : boundedEnergy x B (D a) := LowerClock.low_boundedEnergy B _
  have hform := (hcomm hE hentries L).anticommutator (mul_nonneg hC hE) g hW
    (LowerClock.totalRadial_skew T B hT) hWD hDcore hDb hv hEv hw hWE hy hz
  have haction : LowerClock.totalAction g T B u = (-(1/4 : ℂ)) • (D (P (K₁ u)) + K₂ u) := by
    change (-(1/4 : ℂ)) • (D (K₁ u) + K₂ u) = _
    rw [hDP]
  have hPself : IsSelfAdjoint P := LowerClock.low_isSelfAdjoint B
  have hout : P (LowerClock.totalAction g T B u) = LowerClock.totalAction g T B u :=
    lowerClock_totalAction_low g T B u
  have hpair := radial_weighted_adjoint hW hWP (u : x.H.E) (LowerClock.totalAction g T B u)
  rw [hPself.adjoint_eq, hout] at hpair
  rw [hpair, haction]
  refine hform.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hCD)
  rw [show W v = P (W u) from DFunLike.congr_fun hWP.eq (u : x.H.E)]
  exact (fromSpectral x.F.energy).toEvents.contract measurableSet_Ioo (W u)

end QG.Scalar.Scattering
