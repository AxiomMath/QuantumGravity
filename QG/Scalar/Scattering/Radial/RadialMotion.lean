import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowSign
import QG.ScalarModel.Waves

/-! Actions relevant to the radial comparison. The spatial character is
evaluated on physical momenta on the ordered sectors. -/

noncomputable section
open scoped ComplexConjugate
namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Binding

inductive RadialMotion
  | sign
  | mate
  | spatial (y : Space3)
  | rotate (A : Lorentz) (hA : A.L (1,0) = (1,0))

namespace RadialMotion

def act {c : Constants} (S : RadialMotion) (x : Realized c) : x.H.E → x.H.E :=
  match S with
  | .sign => x.θ.boundary.symmetry.sign
  | .mate => x.θ.boundary.symmetry.mate
  | .spatial y => freeTranslation x (0,y)
  | .rotate A _ => x.F.boost A

def scalar : RadialMotion → ℂ →+* ℂ
  | .mate => starRingEnd ℂ
  | _ => RingHom.id ℂ

def onSector (S : RadialMotion) (c : Constants) {n : ℕ} (u : Sector n) : Sector n :=
  match S with
  | .sign => fun p i => RowSign.weight i * u p i
  | .mate => fun p i => conj (u (-p) i)
  | .spatial y => fun p i => character c.hbar (0,y) (total p) * u p i
  | .rotate A hA => fun p =>
    let R := (vacancyLorentzRotation A hA).val
    BindingSourceRotation.spinMix R (u (vacancyShellIsometry R.symm n p))

end RadialMotion
end QG.Scalar.Scattering
