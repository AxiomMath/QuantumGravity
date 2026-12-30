import QG.Scalar.Fields.Newton.Angular.HighAngularGamma
import QG.Scalar.Fields.Newton.Angular.HighDirectionalMask
import QG.Scalar.Laboratory.Newton.Flow.NewtonKernelZero

/-! The exact difference produced by restoring the soft angular mask. -/

noncomputable section

open Filter
open scoped ContDiff Topology Polynomial

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Laboratory Geometry.Dirichlet Canonical.CellRegion Canonical.RadialDelay
open private activation_pair from QG.Scalar.Fields.Newton.Angular.HighAngularGamma
open private softLambda softGamma from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1300000

private abbrev E := ↥freeSpace

/-- Squared energy minus squared momentum at the soft edge, in
the same units as the angular tolerance. -/
def highAngularDefect (p : Fin 7 → ℝ) : ℝ :=
  p 2 ^ 2 - (p 4 ^ 2 + p 5 ^ 2 + p 6 ^ 2)

/-- The correction in `sp:II:generators`, before multiplying by the free mass profile and
the Planck and damping constants. -/
def highAngularTerm (a ε : ℝ) (p : Fin 7 → ℝ) (m : ℝ) : ℝ :=
  highSoftMask a (fun q => p q.succ) * (softGamma (highAngularDefect p / ε)^2 - 1) * m

theorem high_angular_symbol_smooth {a : ℝ} (ha : 0 < a) (ε : ℝ)
    {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    (i : ℕ) {L : ℝ} (hL : 0 < L) {m : E → ℝ} (hm : ContDiff ℝ ∞ m) :
    ContDiff ℝ ∞ (fun z => highAngularTerm a ε (fun k => highPhaseActivation d F i hL k z) (m z)) := by
  have h (k : Fin 7) : ContDiff ℝ ∞ (highPhaseActivation d F i hL k) := by
    obtain ⟨Q,hQ⟩ := activation_pair d F i hL k
    rw [← funext hQ]
    exact Q.contDiff.clm_apply contDiff_id
  have hD : ContDiff ℝ ∞ (fun z => highAngularDefect (fun k => highPhaseActivation d F i hL k z)) :=
    ((h 2).pow 2).sub ((((h 4).pow 2).add ((h 5).pow 2)).add ((h 6).pow 2))
  have hOuter : ContDiff ℝ ∞ (fun r : ℝ => softGamma (r / ε) ^ 2 - 1) := by
    have hT : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    unfold softGamma
    exact ((hT.comp (by fun_prop)).pow 2).sub contDiff_const
  have hMask : ContDiff ℝ ∞ (fun z k => highPhaseActivation d F i hL (Fin.succ (n := 6) k) z) :=
    contDiff_pi.mpr fun k => h k.succ
  exact (((high_soft_mask_smooth ha).comp hMask).mul (hOuter.comp hD)).mul hm

theorem high_angular_symbol_zero {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    {c : Constants} {M : UpperMesh} (d : Design c M) (F : Profiles)
    (i : ℕ) {L : ℝ} (hL : 0 < L) (m : E → ℝ) (x : E)
    (hOff : ¬ (a / 8 ≤ highPhaseActivation d F i hL 1 x ∧
      highAngularDefect (fun k => highPhaseActivation d F i hL k x) ≤ 4 * ε)) :
    (fun z => highAngularTerm a ε (fun k => highPhaseActivation d F i hL k z) (m z))
      =ᶠ[𝓝 x] fun _ => 0 := by
  have h (k : Fin 7) : Continuous (highPhaseActivation d F i hL k) := by
    obtain ⟨Q,hQ⟩ := activation_pair d F i hL k
    rw [← funext hQ]
    exact Q.continuous.clm_apply continuous_id
  by_cases hMass : a / 8 ≤ highPhaseActivation d F i hL 1 x
  · have hD : Continuous (fun z => highAngularDefect (fun k => highPhaseActivation d F i hL k z)) :=
      ((h 2).pow 2).sub ((((h 4).pow 2).add ((h 5).pow 2)).add ((h 6).pow 2))
    have hg := lt_of_not_ge (fun h => hOff ⟨hMass,h⟩)
    filter_upwards [hD.continuousAt.eventually_const_lt hg] with z hz
    have hOne : 1 ≤ highAngularDefect (fun k => highPhaseActivation d F i hL k z) / ε / 2 - 1 := by
      have he : 4 ≤ highAngularDefect (fun k => highPhaseActivation d F i hL k z) / ε :=
        (le_div_iff₀ hε).mpr hz.le
      linarith only [he]
    simp only [highAngularTerm,softGamma,Real.smoothTransition.one_of_one_le hOne,one_pow,
      sub_self,mul_zero,zero_mul]
  · filter_upwards [(h 1).continuousAt.eventually_lt_const (lt_of_not_ge hMass)] with z hz
    have hZero : 8 * highPhaseActivation d F i hL 1 z / a - 1 ≤ 0 := by
      rw [sub_nonpos,div_le_iff₀ ha,one_mul]
      linarith only [hz]
    change highAngularTerm a ε (fun k => highPhaseActivation d F i hL k z) (m z) = 0
    simp only [highAngularTerm, highSoftMask, softLambda, show (0 : Fin 6).succ = (1 : Fin 7) from rfl,
      Real.smoothTransition.zero_of_nonpos hZero, zero_pow (by decide : 2 ≠ 0), zero_mul]

end QG.Scalar.Fields
