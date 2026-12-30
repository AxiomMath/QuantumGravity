import QG.Scalar.Geometry.Dirichlet.EinsteinStationary
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorWickSum

/-! All mixed Taylor coefficients of the stationary energy after an inverse
quadratic shear and the strong-coordinate embedding. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel QG.Scalar.Geometry.Dirichlet

private abbrev TrialL2 := Lp ℂ 2 (volume : Measure Space3)

/-- The quadratic energy in the unweighted localized coordinates. -/
def trialFreeColumnEnergy (v : TrialColumnSpace) : ℝ := ∑ a, ‖v a‖ ^ 2

private theorem trialFreeColumnEnergy_analytic (v : TrialColumnSpace) :
    AnalyticAt ℝ trialFreeColumnEnergy v := by
  let : InnerProductSpace ℝ TrialL2 := InnerProductSpace.complexToReal
  unfold trialFreeColumnEnergy
  apply Finset.analyticAt_fun_sum
  intro a _
  let P : TrialColumnSpace →L[ℝ] TrialL2 := ContinuousLinearMap.proj a
  have hP := P.analyticAt v
  have h := ((innerSL ℝ (E := TrialL2)).analyticAt_bilinear (P v, P v)).comp
    (f := fun u : TrialColumnSpace => (P u, P u)) (hP.prod hP)
  have he : (fun u : TrialColumnSpace => (innerSL ℝ (E := TrialL2)) (P u) (P u)) =
      fun u => ‖u a‖ ^ 2 := by
    funext u
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq, show P u = u a from rfl]
  change AnalyticAt ℝ (fun u : TrialColumnSpace => (innerSL ℝ (E := TrialL2)) (P u) (P u)) v at h
  rwa [he] at h

/-- Subtract the free quadratic energy after pulling the selected Einstein
stationary energy back by the inverse shear. The strong-coordinate map
and the continuous bilinear extension of the shear are separate inputs. -/
def trialEinsteinRemainder (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) (v : TrialColumnSpace) : ℝ :=
  let w := W v
  (einsteinStationary c).e (w - S w w) - trialFreeColumnEnergy v

/-- The analytic germ has the actual stationary energy as its outer map,
at the vacuum of its selected strong chart. -/
theorem trialEinsteinRemainder_analytic (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) :
    AnalyticAt ℝ (trialEinsteinRemainder c S W) 0 := by
  let q := fun w : TrialColumnSpace => w - S w w
  have hq : AnalyticAt ℝ q 0 := by
    have hdiag : AnalyticAt ℝ (fun w : TrialColumnSpace => (w, w)) 0 :=
      analyticAt_id.prod analyticAt_id
    exact analyticAt_id.sub ((S.analyticAt_bilinear (0, 0)).comp
      (f := fun w : TrialColumnSpace => (w, w)) hdiag)
  have hE : AnalyticAt ℝ (einsteinStationary c).e (q (W 0)) := by
    apply (einsteinStationary c).energy_analytic
    simpa [q] using (einsteinStationary c).positive
  have hqw : AnalyticAt ℝ q (W 0) := by simpa only [map_zero] using hq
  have hcomp := hqw.comp (f := (W : TrialColumnSpace → TrialColumnSpace)) (W.analyticAt 0)
  exact (hE.comp (f := fun w : TrialColumnSpace => q (W w)) hcomp).sub
    (trialFreeColumnEnergy_analytic 0)

/-- Convert the factorial-normalized real derivative to the form consumed
by the Taylor Wick rows. -/
def trialDifferentiatedTerm (f : TrialColumnSpace → ℝ) (n : ℕ) : TrialRealTaylorTerm where
  degree := n
  form := Complex.ofRealCLM.compContinuousMultilinearMap
    ((Nat.factorial n : ℝ)⁻¹ • iteratedFDeriv ℝ n f 0)
  realValue := by intro v; simp

theorem trialDifferentiatedTerm_apply (f : TrialColumnSpace → ℝ) (n : ℕ)
    (v : Fin n → TrialColumnSpace) :
    (trialDifferentiatedTerm f n).form v =
      ((iteratedFDeriv ℝ n f 0 v / (Nat.factorial n : ℝ) : ℝ) : ℂ) := by
  change (↑((Nat.factorial n : ℝ)⁻¹ * iteratedFDeriv ℝ n f 0 v) : ℂ) = _
  rw [div_eq_inv_mul]

/-- Restricting to physical test directions commutes with taking each
mixed Taylor derivative. A local equality of the physical symbol is enough. -/
theorem trialDifferentiatedTerm_comp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : TrialColumnSpace → ℝ} (hf : AnalyticAt ℝ f 0) (L : E →L[ℝ] TrialColumnSpace)
    {F : E → ℝ} (hF : F =ᶠ[𝓝 0] f ∘ L) (n : ℕ) (v : Fin n → E) :
    (trialDifferentiatedTerm f n).form (fun i => L (v i)) =
      ((iteratedFDeriv ℝ n F 0 v / (Nat.factorial n : ℝ) : ℝ) : ℂ) := by
  obtain ⟨p, r, hp⟩ := hf
  have hpL : HasFPowerSeriesOnBall f p (L (0 : E)) r := by simpa only [map_zero] using hp
  calc
    _ = ((iteratedFDeriv ℝ n f 0 (fun i => L (v i)) / (Nat.factorial n : ℝ) : ℝ) : ℂ) :=
      trialDifferentiatedTerm_apply f n (fun i => L (v i))
    _ = _ := by
      rw [(hF.iteratedFDeriv ℝ n).eq_of_nhds,
        hpL.compContinuousLinearMap.iteratedFDeriv_eq_sum_of_completeSpace,
        hp.iteratedFDeriv_eq_sum_of_completeSpace]
      simp only [FormalMultilinearSeries.compContinuousLinearMap_apply]
      rfl

/-- There is exactly one differentiated real form in each degree from
zero through the inclusive cutoff. -/
def trialEinsteinTaylorTerms (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) (N : ℕ) : List TrialRealTaylorTerm :=
  List.ofFn fun n : Fin (N + 1) => trialDifferentiatedTerm (trialEinsteinRemainder c S W) n

theorem trialEinsteinTaylorTerms_get (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) {N : ℕ} (i : Fin (N + 1)) :
    (trialEinsteinTaylorTerms c S W N)[i.val]'(by simpa [trialEinsteinTaylorTerms] using i.isLt) =
      trialDifferentiatedTerm (trialEinsteinRemainder c S W) i.val := by
  simp only [trialEinsteinTaylorTerms, List.getElem_ofFn]

private theorem apply_map_sum {n : ℕ} (p : List (TrialTaylorForm n)) (v : Fin n → TrialColumnSpace) :
    (p.map (fun A => A v)).sum = p.sum v := by
  induction p with
  | nil => simp
  | cons A p ih => simp only [List.map_cons, List.sum_cons, add_apply, ih]

/-- The paired polarizations sum to the scalar Taylor polynomial of
the selected stationary remainder, including all factorials. -/
theorem trialEinsteinTaylorTerms_polarization (c : Constants)
    (S : TrialColumnSpace →L[ℝ] TrialColumnSpace →L[ℝ] TrialColumnSpace)
    (W : TrialColumnSpace →L[ℝ] TrialColumnSpace) (N : ℕ) (v : TrialColumnSpace) :
    ((trialEinsteinTaylorTerms c S W N).map fun p =>
      (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => v)).sum).sum =
    ∑ n : Fin (N + 1), ((iteratedFDeriv ℝ n.val (trialEinsteinRemainder c S W) 0
      (fun _ => v) / (Nat.factorial n.val : ℝ) : ℝ) : ℂ) := by
  have h (p : TrialRealTaylorTerm) :
      (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => v)).sum =
        p.form (fun _ => v) := by
    have hmap : (p.polarization.map fun e => (e.2 + trialConjugateForm e.2) (fun _ => v)) =
        (p.polarization.map (fun e => e.2 + trialConjugateForm e.2)).map
          (fun A : TrialTaylorForm p.degree => A (fun _ => v)) := by
      rw [List.map_map]
      rfl
    rw [hmap, apply_map_sum, p.polarization_spec.2]
  simp only [h, trialEinsteinTaylorTerms, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
  exact Finset.sum_congr rfl fun n _ =>
    trialDifferentiatedTerm_apply (trialEinsteinRemainder c S W) n.val (fun _ => v)

end QG.Scalar.Scattering
