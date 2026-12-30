import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral

/-! Rectangular derivatives and projection in the first cosine coordinate. -/

noncomputable section

open Filter Set MeasureTheory

namespace QG.Scalar.Fields

open private wickShellCosine wickShellCosine_deriv from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesCosine
open private wickShellHeadCoeff wickShell_continuousCons wickShell_headCoeffContinuous from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellSeriesProduct

/-- Derivatives through order two in each coordinate. The family includes the
first derivatives on the faces and the mixed derivatives of those traces. -/
structure WickShellRectangularDerivatives {d : ℕ} (f : (Fin d → ℝ) → ℂ) where
  jet : (Fin d → Fin 3) → (Fin d → ℝ) → ℂ
  zero : jet (fun _ => 0) = f
  continuous : ∀ a, Continuous (jet a)
  derivative : ∀ (a : Fin d → Fin 3) (i : Fin d) (hi : (a i : ℕ) < 2) x t,
    HasDerivAt (fun s => jet a (Function.update x i s))
      (jet (Function.update a i ⟨(a i : ℕ) + 1, by omega⟩) (Function.update x i t)) t

/-- Differentiation in a spectator coordinate commutes with a cosine
projection in the first coordinate. Compact parameter rectangles give
the local domination required for the interval integral. -/
private theorem wickShell_parametricCosineDerivative {F D : ℝ → ℝ → ℂ}
    (hF : Continuous (Function.uncurry F)) (hD : Continuous (Function.uncurry D))
    (hDer : ∀ t z, HasDerivAt (fun s => F s z) (D t z) t) (n : ℕ) (t : ℝ) :
    HasDerivAt (fun s => relativeEntry_wickShellCosineCoeff (F s) n)
      (relativeEntry_wickShellCosineCoeff (D t) n) t := by
  let K : Set (ℝ × ℝ) := Icc (t-1) (t+1) ×ˢ Icc 0 1
  have hC : Continuous (wickShellCosine n) :=
    continuous_iff_continuousAt.mpr fun z => (wickShellCosine_deriv n z).continuousAt
  have hFD : Continuous (fun p : ℝ × ℝ => D p.1 p.2 * wickShellCosine n p.2) :=
    hD.mul (hC.comp continuous_snd)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact K)
    |>.exists_bound_of_continuousOn hFD.continuousOn
  have contF (s : ℝ) : Continuous (fun z => F s z * wickShellCosine n z) :=
    (hF.comp (continuous_const.prodMk continuous_id)).mul hC
  have contD : Continuous (fun z => D t z * wickShellCosine n z) :=
    (hD.comp (continuous_const.prodMk continuous_id)).mul hC
  unfold relativeEntry_wickShellCosineCoeff
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := volume) (a := 0) (b := 1) (F' := fun s z => D s z * wickShellCosine n z)
    (s := Icc (t-1) (t+1)) (bound := fun _ => M)
    (Icc_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun s => (contF s).aestronglyMeasurable)
    ((contF t).intervalIntegrable _ _) contD.aestronglyMeasurable ?_
    (intervalIntegrable_const) ?_).2
  · exact ae_of_all _ fun z hz s hs => hM (s,z)
      ⟨hs, Ioc_subset_Icc_self (by simpa using hz)⟩
  · exact ae_of_all _ fun z _ s _ => (hDer s z).mul_const _

/-- Projecting in the first coordinate consumes that coordinate and
commutes with all rectangular derivatives in the remaining ones. -/
def relativeEntry_wickShell_projectDerivatives {d : ℕ} {f : (Fin (d+1) → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (n : ℕ) :
    WickShellRectangularDerivatives (wickShellHeadCoeff f n) := by
  refine ⟨fun a => wickShellHeadCoeff (J.jet (Fin.cons 0 a)) n, ?_,
    fun a => wickShell_headCoeffContinuous (J.continuous _) n, ?_⟩
  · have h : (Fin.cons 0 (fun _ : Fin d => (0 : Fin 3)) : Fin (d+1) → Fin 3) = fun _ => 0 := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> simp
    rw [h, J.zero]
  · intro a i hi x t
    let b : Fin d → Fin 3 := Function.update a i ⟨(a i : ℕ) + 1, by omega⟩
    let F (s z : ℝ) := J.jet (Fin.cons 0 a) (Fin.cons z (Function.update x i s))
    let D (s z : ℝ) := J.jet (Fin.cons 0 b) (Fin.cons z (Function.update x i s))
    have consCont : Continuous (fun p : ℝ × ℝ => (Fin.cons p.2 (Function.update x i p.1) : Fin (d+1) → ℝ)) :=
      wickShell_continuousCons.comp
        ((continuous_const.update i continuous_fst).prodMk continuous_snd)
    have hDer (s z : ℝ) : HasDerivAt (fun u => F u z) (D s z) s := by
      have h := J.derivative (Fin.cons 0 a) i.succ (by simpa using hi) (Fin.cons z x) s
      simpa only [F, D, b, Fin.cons_update, Fin.cons_succ] using h
    have h := wickShell_parametricCosineDerivative (F := F) (D := D)
      ((J.continuous _).comp consCont) ((J.continuous _).comp consCont) hDer n t
    exact h.const_mul _

/-- Slices of the rectangular data have the two derivatives used in
integration by parts in the first coordinate. -/
theorem relativeEntry_wickShell_headDerivatives {d : ℕ} {f : (Fin (d+1) → ℝ) → ℂ}
    (J : WickShellRectangularDerivatives f) (a : Fin d → Fin 3) (y : Fin d → ℝ) :
    (∀ t, HasDerivAt (fun z => J.jet (Fin.cons 0 a) (Fin.cons z y))
      (J.jet (Fin.cons 1 a) (Fin.cons t y)) t) ∧
    (∀ t, HasDerivAt (fun z => J.jet (Fin.cons 1 a) (Fin.cons z y))
      (J.jet (Fin.cons 2 a) (Fin.cons t y)) t) ∧
    Continuous (fun z => J.jet (Fin.cons 2 a) (Fin.cons z y)) := by
  refine ⟨?_, ?_, (J.continuous _).comp
    (wickShell_continuousCons.comp (continuous_const.prodMk continuous_id))⟩
  · intro t
    have hIdx : (⟨((0 : Fin 3) : ℕ) + 1, by decide⟩ : Fin 3) = 1 := by decide
    simpa only [Fin.update_cons_zero, Fin.cons_zero, hIdx] using
      J.derivative (Fin.cons 0 a) 0 (by norm_num) (Fin.cons 0 y) t
  · intro t
    have hIdx : (⟨((1 : Fin 3) : ℕ) + 1, by decide⟩ : Fin 3) = 2 := by decide
    simpa only [Fin.update_cons_zero, Fin.cons_zero, hIdx] using
      J.derivative (Fin.cons 1 a) 0 (by norm_num) (Fin.cons 0 y) t

end QG.Scalar.Fields
