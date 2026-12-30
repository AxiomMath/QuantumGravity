import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalRow
import QG.Scalar.Laboratory.Newton.Densities.NewtonDilatedLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonDyadGradient
import QG.Scalar.Laboratory.Newton.Densities.NewtonEdgeGradientLimit

/-! Rescale the full cutoff product before taking its derivative. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Boson Recognition Fields Scattering Canonical Canonical.RadialDelay
open Canonical.CellRegion (scale)
open Geometry.Dirichlet
open private strongFree strongFree_hasFDerivAt
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

theorem newton_free_dilation {s : ℝ} (hs : 0 < s) (z : E) :
    strongFree (newtonPhaseDilation hs z) = s * strongFree z := by
  rw [strongFree_weakNorm,newtonPhaseDilation_weakNorm,mul_pow,Real.sq_sqrt hs.le,
    strongFree_weakNorm]

variable {c : Constants} {x : Realized c} {M : RadialDelay.UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ} (d : Design c M)
    {A : CellRegion.Data x d.windows a m} (P : EinsteinStages A (fun j => b j) ℓ C₀)

theorem newton_scaled_row {L : ℝ} (hL : 0 < L) {i : ℕ} (hi : m ≤ i) :
    let j := ⟨d.windows.stage (scale i),(P.onset i hi).choose⟩
    let D := newtonPhaseDilation (div_pos hL (by unfold scale; positivity : 0 < scale i))
    newtonPhysicalRow d P hL i = fun z => (L/scale i)⁻¹ *
      (newtonMassCut c a (strongFree (D z)) * newtonPhysicalMiddle d P j (D z)) := by
  intro j D
  funext z
  simp only [newtonPhysicalRow,dite_eq_left hi,newtonMassCut,D,j,newton_free_dilation,
    inv_div,mul_assoc]

theorem newton_cut_limit (c : Constants) (a : ℝ)
    {u : ℕ → E} {y : E} (hu : Tendsto u atTop (𝓝 y)) :
    NewtonFirstLimit u (fun _ => newtonMassCut c a ∘ strongFree)
      (newtonMassCut c a (strongFree y)) (deriv (newtonMassCut c a) (strongFree y) • y) := by
  have hE := (strongFree_hasFDerivAt y).continuousAt.tendsto.comp hu
  have h : NewtonFirstLimit u (fun _ => strongFree) (strongFree y) y := by
    refine ⟨hE,?_,?_⟩
    · simp only [newton_gradient_eq (strongFree_hasFDerivAt _)]
      exact (weakHilbert.continuous.tendsto y).comp hu
    · refine Eventually.of_forall fun n => ?_
      rw [newton_gradient_eq (strongFree_hasFDerivAt (u n))]
      exact strongFree_hasFDerivAt _
  have hd := (newton_mass_cut_smooth c a 2).differentiable_deriv_two
  exact h.comp (p := fun _ => newtonMassCut c a)
    (fun _ => (newton_mass_cut_smooth c a 1).differentiable (by norm_num))
    ((newton_mass_cut_smooth c a 0).continuous.tendsto _ |>.comp hE)
    (hd.continuous.tendsto _ |>.comp hE)

/-- Covariance of the remainder and of its gradient gives the derivative
of the partition coefficient in the original, undilated coordinates. -/
theorem newton_scaled_variation (c : Constants) (a : ℝ) {s : ℝ} (hs : 0 < s)
    (x g : E) (R : ℝ)
    (hr : trialEinsteinPhysicalRemainder c (newtonPhaseDilation hs x) = s * R)
    (hg : (trialEinsteinPhysicalGradient c).gradient (newtonPhaseDilation hs x) =
      newtonPhaseDilation hs g) :
    let z := newtonPhaseDilation hs x
    let u := strongFree z
    newtonPhaseDilation (inv_pos.mpr hs)
      (newtonMassCut c a u • (c.mass⁻¹^2 • newtonMassLimitGradient c z) +
        (c.mass⁻¹^2 * (u^2 * trialEinsteinPhysicalRemainder c z)) •
          (deriv (newtonMassCut c a) u • z)) =
        newtonDyadGradient c a s (strongFree x) R x g := by
  intro z u
  have inv (v : E) : newtonPhaseDilation (inv_pos.mpr hs) (newtonPhaseDilation hs v) = v :=
    DFunLike.congr_fun (newtonPhaseDilation_inverse hs) v
  simp only [newtonMassLimitGradient,newtonDyadGradient,u,z,newton_free_dilation,
    hr,hg,map_smul,map_add,inv]
  module

end QG.Scalar.Laboratory
