import QG.Scalar.Measurements.Laboratory.ElementaryCut
import QG.Scalar.Integration.Placement.RegisteredCutGrowth

/-! Integer joint energy orders and the norm constants charged to one
stage. The price may be prescribed before choosing its implementing map. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory
open ScalarModel Boson

set_option autoImplicit false

structure JointPrice where
  input : ℕ → ℕ
  price : ℕ → ℝ
  nonneg : ∀ m, 0 ≤ price m

namespace JointPrice

def Controls (P : JointPrice) (c : Constants) (U : Unitary completedHilbert completedHilbert) : Prop :=
  let S := completedSectors.jointEnergy c.hbar 1
  ∀ m : ℕ, ∀ v w, Graph (S.power (P.input m)) v w →
    S.graphBound m (U v) (P.price m * ‖w‖)

def trans (P Q : JointPrice) : JointPrice where
  input m := P.input (Q.input m)
  price m := Q.price m * P.price (Q.input m)
  nonneg m := mul_nonneg (Q.nonneg m) (P.nonneg _)

theorem Controls.trans {c : Constants} {U V : Unitary completedHilbert completedHilbert}
    {P Q : JointPrice} (hP : P.Controls c U) (hQ : Q.Controls c V) :
    (P.trans Q).Controls c (U.trans V) := by
  intro m v w hw
  obtain ⟨z, hz, hzm⟩ := hP (Q.input m) v w hw
  obtain ⟨y, hy, hym⟩ := hQ m _ z hz
  exact ⟨y, hy, hym.trans ((mul_le_mul_of_nonneg_left hzm (Q.nonneg m)).trans_eq
    (mul_assoc _ _ _).symm)⟩

/-- A cofinal sequence accommodating any one polynomial sublevel loss. -/
def polynomial (k : ℕ) : JointPrice where
  input m := k * m
  price m := (k : ℝ)^m
  nonneg m := by positivity

end JointPrice
end QG.Scalar.Measurements.Laboratory
