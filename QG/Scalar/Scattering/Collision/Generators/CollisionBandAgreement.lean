import QG.Scalar.Scattering.Collision.Generators.CollisionBandPerturbation

/-! Compatibility of the bounded collision lift on nested lab-energy bands. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Scattering
open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {M : BlockLaw}

theorem collisionBandOperator_compatible (hs : SymmetricBlocks M)
    (hi : CollisionLiftIntegrable p M) (hb : CollisionLiftCountBound p M)
    {d D Cd CD : ℝ} (hCd : 0 ≤ Cd) (hCD : 0 ≤ CD)
    (hd : CollisionLiftBandBound p M d Cd) (hD : CollisionLiftBandBound p M D CD)
    (hle : d ≤ D) {v : x.H.E} (hv : boundedEnergy x d v) :
    boundedEnergy x d (collisionBandOperator hs hi hb D v) ∧
      collisionBandOperator hs hi hb D v = collisionBandOperator hs hi hb d v := by
  let P := x.F.energy.P (Iic d)
  let Bd := collisionBandOperator hs hi hb d
  let BD := collisionBandOperator hs hi hb D
  have hproj : P v = v := hv
  have hmem : (fun w => P (Bd w)) = fun w => Bd w := by
    apply Continuous.ext_on (dense_collisionCore x) (P.continuous.comp Bd.continuous) Bd.continuous
    intro w hw
    let u : collisionCoreSubmodule x := ⟨w, hw⟩
    change P (Bd u) = Bd u
    rw [collisionBandOperator_apply_core hs hi hb hCd hd]
    exact collisionLiftCoreOperator_energy hs hi hb _ _ (energyCutCore_mem d u)
  have heq : (fun w => BD (P w)) = fun w => Bd w := by
    apply Continuous.ext_on (dense_collisionCore x) (BD.continuous.comp P.continuous) Bd.continuous
    intro w hw
    let u : collisionCoreSubmodule x := ⟨w, hw⟩
    change BD (P u) = Bd u
    change BD (x.F.energy.P (Iic d) u) = Bd u
    rw [← energyCutCore_coe d u, collisionBandOperator_apply_core hs hi hb hCD hD,
      collisionBandOperator_apply_core hs hi hb hCd hd]
    have huD : boundedEnergy x D (energyCutCore d u) :=
      (boundedEnergy_iff D _).mpr fun n => ((boundedEnergy_iff d _).mp (energyCutCore_mem d u) n).mono
        fun _ hzero hD' => hzero (hle.trans_lt hD')
    have hfix : energyCutCore D (energyCutCore d u) = energyCutCore d u :=
      Subtype.ext ((energyCutCore_coe D _).trans huD)
    rw [hfix]
  have hvEq : BD v = Bd v := by simpa only [hproj] using congrFun heq v
  exact ⟨by change P (BD v) = BD v; rw [hvEq]; exact congrFun hmem v, hvEq⟩

end QG.Scalar.Scattering
