import QG.Scalar.BlackHoles.Binding.Receipts.AxialDilation
import QG.Scalar.BlackHoles.Binding.Receipts.AxialFockExchange
import QG.Scalar.BlackHoles.Binding.Receipts.AxialLaunch

/-! The checked ordinary exchange and axial parity specialize to the physical
three-column launch on the prescribed undilated packets. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson
open QG.Canonical.BH.AxialInput

namespace QG.Scalar.Binding.AxialPhysicalLaunch

open AxialLaunch

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
  {L : QG.Canonical.BH.Strip B} {i : Bool} {R κ : ℝ}

/-- On the two prescribed orthogonal axial planes the packet uses the
normalized Fock implementer of their exact signed exchange. -/
def packet (rails : Fin 2 ↪ Fin 5) (S : Frame5) (hS : canonical S)
    (hIS : ∀ j, S j true = Complex.I • S j false)
    (hStandard : Standard B.H S)
    (hInitial : canonical (QG.Canonical.BH.oddAxes L i false κ))
    (hAxial : ∀ j p, axial B.H (QG.Canonical.BH.oddAxes L i false κ j p))
    (hOrth : ∀ j p m q, pairAmp (S j p) (QG.Canonical.BH.oddAxes L i false κ m q) = 0) :
    Packet L i κ := by
  have hStd (j : Fin 5) (p : Bool) : axial B.H (S j p) := by
    cases p
    · simpa only [one_smul] using AxialOneParticle.standard_axial_smul hS hStandard j 1
    · rw [hIS]
      exact AxialOneParticle.standard_axial_smul hS hStandard j Complex.I
  have hSkew (j : Fin 5) (p : Bool) (m : Fin 5) (q : Bool) :
      skew (S j p) (QG.Canonical.BH.oddAxes L i false κ m q) = 0 := by
    simp [skew, hOrth j p m q]
  let h := AxialFockExchange.exists_exchange hS hInitial hSkew x B.H hStd hAxial
  exact ⟨rails,S,hS,hIS,hOrth,hStandard,hInitial,h.choose,h.choose_spec.1,
    AxialParity.parity x B.H,h.choose_spec.2⟩

/-- With the actual physical load represented by ordinary displacement,
complementarity of its amplitude implies the whole-space launch covariance. -/
theorem load_covariance_of_displacement (hR : 0 < R) {a : Amp}
    (ha : complement B.H a)
    (hLoad : ∀ z, QG.Canonical.BH.load (B.pair.ref i) w R 8 (x.J z) = x.J (x.F.D a z))
    (z : x.H.E) :
    (AxialParity.parity x B.H).flip (ordinary x (loaded B i R z)) =
      ordinary x (loaded B i R ((AxialParity.parity x B.H).flip z)) := by
  have hLength : 0 < length c R :=
    mul_pos hR (Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum))
  simp only [loaded, LinearIsometryEquiv.trans_apply, ordinary, hLoad,
    LinearIsometryEquiv.symm_apply_apply]
  rw [AxialDilation.parity_even_weyl x ha, AxialDilation.parity_scaling x B.H hLength]

end QG.Scalar.Binding.AxialPhysicalLaunch
