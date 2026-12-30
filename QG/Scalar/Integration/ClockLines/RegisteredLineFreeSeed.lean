import QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
import QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion
import QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus

/-! Radial symmetry of the clipped free seed and the wide active-energy window. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Integration.RegisteredClockBlocks

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open private lineShellEvent_motion lineGuard_frequency_isometry from QG.Scalar.Integration.ClockLines.RegisteredLineGuardMotion
open private regularFitFreeObservable regularFitFreeSymbol_borel from QG.Scalar.Fields.Energy.Traces.RegularCoherentFree
open private commutes_of_re_diagonal from QG.Scalar.Scattering.UpperClock.Operators.FittedRoundedSymmetryCalculus

set_option autoImplicit false

private theorem lineShell_boundedReal_motion {c : Constants} {x : Realized c}
    {X : Type} [MeasurableSpace X] (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (M : RadialMotion) (A : ShellObservable X)
    (hIsom : ∀ (R : Space3 ≃ₗᵢ[ℝ] Space3) n (k : Shell n), A.value n (R ∘ k) = A.value n k)
    {f : X → ℝ} (hf : IsBoundedBorel (fun t => (f t : ℂ))) :
    Function.Commute ((A.spectral S).bounded (fun t => (f t : ℂ))) (M.act x) := by
  let D := A.spectral S
  have hEvents (E : Set X) (hE : MeasurableSet E) : Function.Commute (D.P E) (M.act x) := by
    refine lineShellEvent_motion M (fun n => A.value n ⁻¹' E)
      (fun n => A.measurable n hE) (fun n σ k => by rw [mem_preimage, mem_preimage, A.perm])
      (fun R n k => by rw [mem_preimage, mem_preimage, hIsom]) (D.P E) ?_
    intro v n
    rw [hF]
    exact A.spectral_event S E hE n v
  have hLaw (v : x.H.E) : D.law (M.realAction x v) = D.law v := by
    let := D.finite (M.realAction x v)
    let := D.finite v
    apply finiteMeasureExt
    intro E hE
    rw [D.mass _ _ hE, D.mass _ _ hE, M.realAction_apply x v, hEvents E hE v,
      ← M.realAction_apply x, (M.realAction x).norm_map]
  have hSelf : IsSelfAdjoint (D.bounded (fun t => (f t : ℂ))) := by
    change (D.bounded _).adjoint = D.bounded _
    rw [boundedAdj D hf]
    congr 1
    funext t
    exact Complex.conj_ofReal _
  rw [← funext (M.realAction_apply x)]
  apply commutes_of_re_diagonal (M.realAction x) _ hSelf
  intro v
  rw [boundedDiag D hf, boundedDiag D hf, hLaw]

/-- The clipped free seed has radial symmetry for every measurable taper,
including when the two leg bounds for the unclipped formula are unavailable. -/
theorem lineFreeSeed_motion {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (M : RadialMotion) (band scale : ℝ)
    (taper : ℝ → ℝ) (htaper : Measurable taper) (wide : Plateau) (j : ℕ) :
    Function.Commute (regularCoherentFitFree S c band scale taper htaper wide j) (M.act x) := by
  let A := regularFitFreeObservable c band scale taper htaper
  let f (z : ℝ × ℝ) : ℝ := (1 - wide.taper j z.1) ^ 2 * min (2 * wide.edge j) (max 0 z.2)
  change Function.Commute ((A.spectral S).bounded (fun t => (f t : ℂ))) (M.act x)
  refine lineShell_boundedReal_motion S hF M A ?_ (regularFitFreeSymbol_borel wide j)
  intro R n k
  change (sumEnergy c (R ∘ k) (scaledEdge band scale),
      sumEnergy c (R ∘ k) (fun u => (u / scale) * taper u ^ 2)) =
    (sumEnergy c k (scaledEdge band scale), sumEnergy c k (fun u => (u / scale) * taper u ^ 2))
  simp only [sumEnergy, Function.comp_apply, lineGuard_frequency_isometry]

/-- The wide plateau depends only on the radial active energy of the same shell. -/
theorem lineWide_motion {c : Constants} {x : Realized c} (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (M : RadialMotion) (band scale : ℝ) (wide : Plateau) (j : ℕ) :
    Function.Commute (wide.window ((activeObservable c band scale).spectral S) j 1) (M.act x) := by
  unfold Plateau.window
  refine lineShell_boundedReal_motion S hF M (activeObservable c band scale) ?_
    (plateauWindow_borel wide j 1)
  intro R n k
  change sumEnergy c (R ∘ k) (scaledEdge band scale) = sumEnergy c k (scaledEdge band scale)
  simp only [sumEnergy, Function.comp_apply, lineGuard_frequency_isometry]

end QG.Scalar.Integration.RegisteredClockBlocks
