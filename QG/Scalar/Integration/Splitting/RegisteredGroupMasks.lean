import QG.Scalar.Fields.Newton.Profiles.NewtonColourGlobal
import QG.Scalar.Integration.Splitting.RegisteredGroupGuards

/-! The actual radial colour profiles act on the grouped phase families. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering Canonical.RadialDelay
open Scattering.RadialRegistration (base)
open private groupAction_of_free_commute from QG.Scalar.Integration.Splitting.RegisteredGroupGuards

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

theorem groupMask_action {N : ℕ} {c : Constants} {w : SplittingWindows N c}
    {W : Windows} {Ec δ a : ℝ} {B : ℕ → ℕ → Op completedHilbert}
    (h : NewtonColourProfiles w W Ec δ a B) (j i : ℕ) (out : Bool) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (B j i) := by
  let F : Fock completedHilbert c.hbar := (base c).F
  let m (n : ℕ) (k : Shell n) : ℂ :=
    (newtonColourGlobal c W Ec δ a (r j) (r (w.d+i)) (w.J i)).value n k
  have hWave (n : ℕ) (v : completedHilbert.E) :
      F.wave n (B j i v) =ᵐ[volume] fun k => m n k • F.wave n v k :=
    h j i n v
  apply groupAction_of_free_commute (base c)
  · exact fieldFamilies_diagonal (base c) (B j i) (fun n => ⟨m n, hWave n⟩) out
  · intro v t
    change B j i (F.free t v) = F.free t (B j i v)
    apply wave_extensionality F
    intro n
    filter_upwards [hWave n (F.free t v), hWave n v,
      fock_energy_bounded_wave F (forwardBB c.hbar t) n v,
      fock_energy_bounded_wave F (forwardBB c.hbar t) n (B j i v)]
      with k hLeft hInput hFree hRight
    change F.wave n (F.free t v) k = _ at hFree
    change F.wave n (F.free t (B j i v)) k = _ at hRight
    rw [hLeft, hFree, hRight, hInput, smul_smul, smul_smul, mul_comm (m n k)]

end QG.Scalar.Integration.RegisteredSplitting
