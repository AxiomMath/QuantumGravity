import QG.Canonical.BlackHoles.ClockRun
import QG.Spectral.Calculus

/-! The true generator graph of the autonomous columns and its mass normalization. -/

noncomputable section

open scoped InnerProductSpace

namespace QG.Scalar.Evaporation

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.BH.IdleLaw QG.ScalarModel.BH.IdleLaw
open QG.Canonical.BH.OldSource

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} {R : ℝ}
  {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}

/-- The physical waiting group sends the launch graph to the same
generator graph at every physical time. The input and output are both
evolved with the installed wait. -/
theorem actualAt_graph_of_enter {v : Letters.E} {y : x.H.E} (t : ℝ)
    (hy : Graph x.D.energy.operator ((A.cols i R h).enter v) y) :
    Graph x.D.energy.operator (actualAt A i h t v) (elapsed x t y) := by
  change Graph x.D.energy.operator
    (x.D.S.act (.wait (c.length * t)) ((A.cols i R h).enter v))
    (x.D.S.act (.wait (c.length * t)) y)
  rw [x.D.wait, x.D.wait]
  exact QG.Spectral.boundedPreserves QG.Recognition.freqMeas
    (QG.Recognition.forwardBB c.hbar (c.length * t)) hy

/-- Three launch graph tests suffice for the exact physical graph on the
entire input space. This gives a linear generator image valid uniformly
at every date, before any norm estimates on the graph are applied. -/
theorem actualAt_graph_of_basis (Y : Fin 3 → x.H.E)
    (hY : ∀ j, Graph x.D.energy.operator ((A.cols i R h).enter (ket j)) (Y j))
    (t : ℝ) (v : Letters.E) :
    Graph x.D.energy.operator (actualAt A i h t v)
      (elapsed x t (∑ j, ⟪ket j, v⟫_ℂ • Y j)) := by
  apply actualAt_graph_of_enter
  let b := EuclideanSpace.basisFun (Fin 3) ℂ
  let E := x.D.energy.operator
  let g (j : Fin 3) : E.domain := ⟨(A.cols i R h).enter (ket j), (hY j).choose⟩
  let u : E.domain := ∑ j, ⟪ket j, v⟫_ℂ • g j
  have hv : (u : x.H.E) = (A.cols i R h).enter v := by
    change E.domain.subtype u = _
    simp only [u, map_sum, map_smul, Submodule.subtype_apply, g]
    have hb : (∑ j, ⟪ket j, v⟫_ℂ • ket j) = v := b.sum_repr' v
    simpa only [map_sum, map_smul] using congrArg (A.cols i R h).enter hb
  have he : E u = ∑ j, ⟪ket j, v⟫_ℂ • Y j := by
    change E.toFun u = _
    simp only [u, map_sum, map_smul]
    apply Finset.sum_congr rfl
    intro j _
    congr 1
    exact (hY j).choose_spec
  have hG : Graph E (u : x.H.E) _ := ⟨u.property, he⟩
  exact hv ▸ hG

/-- Ordinary-field readout commutes with the prescribed inverse mass unit.
This identifies the second test vector in `idleAt` without changing the
generator graph or normalizing its image. -/
theorem ordinary_massImage (y : x.H.E) :
    ordinary x ((c.mass)⁻¹ • y) = (c.mass)⁻¹ • ordinary x y := by
  rw [ordinary, ordinary, ← Complex.coe_smul, map_smul, Complex.coe_smul]

variable {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {T : Table B} {D : Placement Y T} {L : Chart D} {N : Link D L}

/-- The retained hard and old terms are controlled using the exact
calibration on the cosine column and the two canonical operator ceilings.
The vector may be an input column or its mass-scaled generator image. -/
theorem beforeIdentification_of_cosine (E : Balance N R) {u y : x.H.E} {κ δ : ℝ}
    (hy : HasSum (fun j => f.occupied.symm (D.cosine j (D.Q j (lateInput f u)))) y)
    (hcos : E.before (E.V y) = E.V y)
    (herr : ‖E.before (E.V (ordinary x u)) - E.V y‖ ≤ κ)
    (hδ : κ ≤ δ) (hcharge : (2 * R ^ 5) * κ ≤ δ) :
    beforeIdentification E u δ := by
  have hh := (E.read.2.1 E.hard (by simp)).2.2.2
  have ho := (E.read.2.1 E.old (by simp)).2.2.2
  let z := E.before (E.V (ordinary x u)) - E.V y
  have hnorm (U : Op E.H) (hU : ‖U‖ ≤ R ^ 5) : ‖U z‖ ≤ R ^ 5 * κ :=
    (U.le_opNorm z).trans (mul_le_mul hU herr (norm_nonneg _) ((norm_nonneg _).trans hU))
  refine ⟨y, hy, herr.trans hδ, ?_⟩
  change retainedCharge E.V E.before E.hard _ (ordinary x u) y +
    retainedCharge E.V E.before E.old _ (ordinary x u) y ≤ δ
  have hc := E.original y hcos
  unfold retainedCharge QG.Canonical.BH.OldSource.clipped
  rw [← hc.1, ← hc.2, ← map_sub, ← map_sub]
  have ht := add_le_add (hnorm E.hard hh) (hnorm E.old ho)
  exact ht.trans (by linarith [hcharge])

end QG.Scalar.Evaporation
