import QG.Scalar.Integration.LocalTests.RegisteredTensorTransfer
import QG.Scalar.Integration.LocalTests.RegisteredTensorRotated
import QG.Scalar.Integration.LocalTests.RegisteredTensorReflected

/-! All four physical motion laws on the normalized two-tensor
transfer before attaching spectators and screening the total output. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.Removal Recognition Scattering
open RegisteredSpeciesMotion (ModeRead TransferMotion)
open private spinMatrix from QG.Scalar.Scattering.Radial.RadialMotionSpectator

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem spin_sum_spatial {n : ℕ} (c : Constants) (y : Space3)
    (k : Shell n) (s : Spins n) (f : Spins n → ℂ) :
    (∑ t, spinMatrix (.spatial y) c k s t * (RadialMotion.spatial y).scalar (f t)) =
      character c.hbar (0,y) (total k) * f s := by
  simp [spinMatrix, RadialMotion.scalar, ite_mul]

private theorem readTwo_spatial (a : ℝ) (j : ℕ) {c : Constants}
    {u u' : Lp ℂ 2 (dm 1)} (y : Space3) (h : ModeRead (.spatial y) c u u') :
    let M := RadialMotion.spatial y
    ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2,
      readTwo a j u' (M.shell 2 k, s) =
        ∑ t, spinMatrix M c (c.hbar • k) s t * M.scalar (readTwo a j u (k, t)) := by
  dsimp only
  filter_upwards [total_quasiMeasurePreserving.ae h] with k hk s
  let p := k 0 + k 1
  let z := character c.hbar (0,y) (total (c.hbar • k))
  have hPhase : character c.hbar (0,y) (total (c.hbar • (fun _ : Fin 1 => p))) = z := by
    simp only [z, character, zero_mul, total, Prod.snd_add, nullVec, Pi.smul_apply,
      Fin.sum_univ_one, Fin.sum_univ_two, p, smul_add]
  have hRead : readOne u' p = z • readOne u p := by
    funext d
    have he := hk (fun _ => d)
    change readOne u' p d = _ at he
    rw [spin_sum_spatial, hPhase] at he
    exact he
  rw [spin_sum_spatial]
  let A := column a j p (k 0) s
  change A (readOne u' p) = z • A (readOne u p)
  rw [hRead, map_smul]

/-- The physical pair map supplies the dyad premise of install_nearby. -/
theorem transfer_motion {a : ℝ} (ha : 0 < a) (c : Constants) (M : RadialMotion) (j : ℕ) :
    TransferMotion M c (transfer ha j) := by
  intro u u' h
  have law : ∀ᵐ k : Shell 2 ∂volume, ∀ s : Spins 2,
      readTwo a j u' (M.shell 2 k, s) =
        ∑ t, spinMatrix M c (c.hbar • k) s t * M.scalar (readTwo a j u (k, t)) := by
    cases M with
    | sign => exact readTwo_sign ha j h
    | mate => exact readTwo_mate a j h
    | spatial y => exact readTwo_spatial a j y h
    | rotate A hA => exact readTwo_rotate a j A hA h
  filter_upwards [law, transfer_read ha j u, (M.shell_preserving 2).quasiMeasurePreserving.ae
    (transfer_read ha j u')] with k hk hu hu' s
  simp only [hu' s, hk s, hu]

end QG.Scalar.Integration.RegisteredTensor
