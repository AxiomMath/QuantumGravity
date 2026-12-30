import QG.Scalar.Fields.Occupation.OccupiedKernelMotion
import QG.Scalar.Fields.Occupation.OccupiedShiftMotion

/-! The three output legs of the occupied anchor supply precisely the
character of the incoming momentum shift. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Removal QG.Scalar.Binding Scattering
open QG.Scalar.Integration.RegisteredSpeciesMotion
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator
open private legCharacter shifted_transfer from QG.Scalar.Fields.Occupation.OccupiedShiftMotion

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem occupied_shift_kernel (c : Constants) (cut : ShearCut) (k : ℕ)
    (M : RadialMotion) :
    let K := (annularCanonicalCubicShellInput c cut k).kernel (anchorShellScale k)
      occupiedCubicDefectBump
    ∀ᵐ p : Shell 3 ∂volume, ∀ i : Spins 3,
      Complex.I * K (M.shell 3 p,i) * legCharacter M c p =
        ∑ j, spinMatrix M c (c.hbar • p) i j * M.scalar (Complex.I * K (p,j)) := by
  intro K
  cases M with
  | sign =>
    filter_upwards [occupiedAnchorKernel_sign c cut k] with p hp i
    have h : RowSign.weight i * K (p,i) = K (p,i) := hp i
    change Complex.I * K (p,i) * 1 = _
    simp only [spinMatrix, RadialMotion.scalar, RingHom.id_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one]
    rw [mul_left_comm, h]
  | mate =>
    filter_upwards [occupiedAnchorKernel_mate c cut k] with p hp i
    have h : K (-p,i) = -conj (K (p,i)) := hp i
    change Complex.I * K (-p,i) * 1 = _
    simp [spinMatrix, RadialMotion.scalar, ite_mul, h]
  | spatial y =>
    filter_upwards with p i
    change Complex.I * K (p,i) * character c.hbar (0,y) (total (c.hbar • p)) = _
    simp [spinMatrix, RadialMotion.scalar, ite_mul, mul_comm]
  | rotate A hA =>
    filter_upwards [occupiedAnchorKernel_rotation c cut k A hA] with p hp i
    let R := (vacancyLorentzRotation A hA).val
    have h : K (R ∘ p,i) = BindingSourceRotation.spinMix R (fun j => K (p,j)) i := hp i
    change Complex.I * K (R ∘ p,i) * 1 = _
    rw [h, mul_one, BindingSourceRotation.spinMix, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

/-- The signed labelled raising map transforms the exact incoming
list, before compression onto the symmetric transverse sectors. -/
theorem occupiedAnchor_transfer (c : Constants) (cut : ShearCut) (k n : ℕ) (M : RadialMotion) :
    let σ := anchorShellScale k
    let S := annularCanonicalCubicShellInput c cut k
    TransferMotion M c (Complex.I • anchoredCubicLabelled (n := n)
      (S.kernel_memLp σ occupiedCubicDefectBump) (Λ := anchorOccupationScale σ)
      (Real.rpow_pos_of_pos (anchorShellScale_pos k) _) (anchorLegRadius σ)) :=
  shifted_transfer M c _ _ _ n (occupied_shift_kernel c cut k M)

end QG.Scalar.Fields.OccupiedSandwich
