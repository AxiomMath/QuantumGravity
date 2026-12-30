import QG.ScalarModel.BlackHoles.SignedFront

/-! Volumes IV and V · The actual sign sample, four conversions and recoiling front on the
common inputs. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical
open scoped Matrix.Norms.Frobenius
open Null
namespace BH
variable {c : Constants} {x : Realized c} {J : ℝ} {s : Schedule}
variable {w : Field x} {f : Factors x} {F : Barrier}

structure Inputs (B : BH.System w f J F) where
  e : ℝ
  above : 1 < e ∧ ∀ k, e < frequency c k →
    ∀ p : Fin 3 → Space3, k ∈ Set.range p → x.θ.boundary.cut.cut.weight p = 0
  rotations : Measure Mat3
  isotropic : uniformFrames rotations
  centre : ∀ n, Spins n → (Fin n → Bool) → Shell n → Mat3 → Space3
  recenter : ∀ n a h p Q, spinFrame Q → centreSample a h p Q (centre n a h p Q)
  conversion : ∀ X, FourCurrents x e X
  read : Front.Read B e rotations centre
  profile : Front.Profile read
  rows : ∀ R > 0, ∀ l, valid B.clock.s l → Front.Readout → Recoil x R l
  launch : ∀ R h l hl z, Front.atStart profile (rows R h l hl z) z
  sharpVacuum : ∀ i, rapid atTop id (fun R => 1-(labels B i R).real {l | selected l})


end BH

end QG.ScalarModel
