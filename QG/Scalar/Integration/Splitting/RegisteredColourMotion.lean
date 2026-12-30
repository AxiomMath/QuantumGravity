import QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
import QG.Scalar.Scattering.Radial.RadialMotionCore
import QG.Scalar.Scattering.RadialRegistration

/-! Signed graph laws imply physical motion of the closed colour groups. -/

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering QG.Spectral
open Scattering.RadialRegistration (base)
open private stone_zero stone_graph_orbit stone_orbit_deriv from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine

set_option autoImplicit false

private theorem stone_commutes_of_signed_graph {H : Hilbert} {G : Spectrum H}
    {U : ℝ → Unitary H H} (hU : Stone G U) (R : H.E ≃ₗᵢ[ℝ] H.E)
    (hGraph : ∀ v w, Graph G.operator v w →
      ∃ w', Graph G.operator (R v) w' ∧ Complex.I • w' = R (Complex.I • w)) (t : ℝ) :
    Function.Commute (U t) R := by
  have hDense : Dense (G.operator.domain : Set H.E) := (G.real id measurable_id).dense_domain
  have hEq : (fun v => R (U t v)) = fun v => U t (R v) := by
    refine Continuous.ext_on hDense (R.continuous.comp (U t).continuous)
      ((U t).continuous.comp R.continuous) ?_
    intro a ha
    let b := G.operator ⟨a, ha⟩
    have hab : Graph G.operator a b := ⟨ha, rfl⟩
    obtain ⟨b', hb', _⟩ := hGraph a b hab
    let F (s : ℝ) := R (U s a) - U s (R a)
    have hDerivative (s : ℝ) : ∃ y, Graph G.operator (F s) y ∧
        HasDerivAt F (Complex.I • y) s := by
      obtain ⟨w, hw, hIw⟩ := hGraph _ _ (stone_graph_orbit hU hab s)
      refine ⟨w - U s b', graphSub hw (stone_graph_orbit hU hb' s), ?_⟩
      have hMotion := R.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s
        (stone_orbit_deriv hU hab s)
      change HasDerivAt (fun r : ℝ => R (U r a)) (R (Complex.I • U s b)) s at hMotion
      rw [← hIw] at hMotion
      simpa only [F, Pi.sub_def, smul_sub] using hMotion.sub (stone_orbit_deriv hU hb' s)
    have hNorm (s : ℝ) : HasDerivAt (fun r => ⟪F r, F r⟫_ℂ) 0 s := by
      obtain ⟨y, hy, hd⟩ := hDerivative s
      have hSym := realSymmetric G measurable_id ⟨F s, hy.choose⟩ ⟨F s, hy.choose⟩
      change ⟪G.operator ⟨F s, hy.choose⟩, F s⟫_ℂ =
        ⟪F s, G.operator ⟨F s, hy.choose⟩⟫_ℂ at hSym
      rw [hy.choose_spec] at hSym
      convert hd.inner ℂ hd using 1
      simp only [inner_smul_right, inner_smul_left, Complex.conj_I, hSym, neg_mul, add_neg_cancel]
    have hConst := is_const_of_deriv_eq_zero (fun s => (hNorm s).differentiableAt)
      (fun s => (hNorm s).deriv) t 0
    have hZero : F 0 = 0 := by simp only [F, stone_zero hU, sub_self]
    rw [hZero, inner_zero_left] at hConst
    exact sub_eq_zero.mp ((inner_self_eq_zero (𝕜 := ℂ)).mp hConst)
  exact fun v => (congrFun hEq v).symm

variable {c : Constants} {G : Spectrum completedHilbert}
variable {U : ℝ → Unitary completedHilbert completedHilbert}

/-- A signed graph law commutes the physical motion with the entire closed colour group. -/
theorem colourStone_motion (hU : Stone G U) (M : RadialMotion)
    (hGraph : ∀ v w, Graph G.operator v w →
      ∃ w', Graph G.operator (M.act (base c) v) w' ∧ Complex.I • w' = M.act (base c) (Complex.I • w))
    (t : ℝ) : Function.Commute (U t) (M.act (base c)) := by
  let R : completedHilbert.E ≃ₗᵢ[ℝ] completedHilbert.E := M.realAction (base c)
  have hR (v : completedHilbert.E) : R v = M.act (base c) v := M.realAction_apply (base c) v
  have hMotion := stone_commutes_of_signed_graph hU R
    (fun v w h => by simpa only [hR] using hGraph v w h) t
  intro v
  simpa only [hR] using hMotion v

/-- The same conclusion requires the signed graph law only on a finite-count, bounded-energy
graph core. -/
theorem colourStone_motion_of_core (hU : Stone G U) (M : RadialMotion)
    (hCore : IsGraphCore G.operator (collisionCore (base c)))
    (hGraph : ∀ (d n : ℕ) v w, boundedEnergy (base c) d v → finiteCount (base c) n v →
      Graph G.operator v w →
      ∃ w', Graph G.operator (M.act (base c) v) w' ∧ Complex.I • w' = M.act (base c) (Complex.I • w))
    (t : ℝ) : Function.Commute (U t) (M.act (base c)) := by
  let R : completedHilbert.E ≃ₗᵢ[ℝ] completedHilbert.E := M.realAction (base c)
  have hR (v : completedHilbert.E) : R v = M.act (base c) v := M.realAction_apply (base c) v
  let transport (p : completedHilbert.E × completedHilbert.E) :=
    (R p.1, (-Complex.I) • R (Complex.I • p.2))
  have hContinuous : Continuous transport :=
    (R.continuous.comp continuous_fst).prodMk
      ((R.continuous.comp (continuous_snd.const_smul Complex.I)).const_smul (-Complex.I))
  have hClosed : IsClosed (G.operator.graph : Set (completedHilbert.E × completedHilbert.E)) :=
    (G.real id measurable_id).isClosed
  have hMaps : MapsTo transport
      {p | p.1 ∈ collisionCore (base c) ∧ Graph G.operator p.1 p.2} (G.operator.graph : Set _) := by
    rintro ⟨a, b⟩ ⟨⟨n, D, hD, hn⟩, hg⟩
    obtain ⟨d, hd⟩ := exists_nat_ge D
    obtain ⟨y, hy, hIy⟩ := hGraph d n a b (boundedEnergy_mono hd hD) hn hg
    have hY : (-Complex.I) • R (Complex.I • b) = y := by
      rw [hR, ← hIy, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    change (R a, (-Complex.I) • R (Complex.I • b)) ∈ G.operator.graph
    rw [hR a, hY]
    exact graphMem.mp hy
  refine colourStone_motion hU M (fun v w hv => ?_) t
  have hLift := closure_minimal hMaps (hClosed.preimage hContinuous) ((hCore v w).mp hv)
  have hTwice : Complex.I • ((-Complex.I) • R (Complex.I • w)) = R (Complex.I • w) := by
    rw [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  refine ⟨(-Complex.I) • R (Complex.I • w), ?_, hTwice.trans (hR _)⟩
  change (R v, (-Complex.I) • R (Complex.I • w)) ∈ G.operator.graph at hLift
  exact graphMem.mpr (by simpa only [hR v] using hLift)

end QG.Scalar.Integration.RegisteredSplitting
