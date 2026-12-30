import QG.Recognition.ScalarLaws
import QG.Recognition.TimeAverage
import QG.Recognition.Fields
import QG.Recognition.Irreducible
import QG.Recognition.NecessaryContinuity

/-! The point mass at zero, vacuum simplicity and the two directions of K2. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Topology ENNReal ComplexConjugate
namespace QG.Recognition
open ScalarModel

variable {H : Hilbert} {hbar : ℝ}

theorem groundProject (B : Spectrum H) (v : H.E) :
    Graph B.operator (B.P {0} v) 0 := by
  rw [show B.operator = B.mult freq from rfl, graphZero _ freqMeas,
    projLaw B (measurableSet_singleton _)]
  filter_upwards [ae_restrict_mem (μ := B.law v) (measurableSet_singleton (0 : ℝ))] with x hx
  rw [Set.mem_singleton_iff] at hx
  simp [hx, freq]

theorem projectGround (B : Spectrum H) (v : H.E) (h : Graph B.operator v 0) :
    B.P {0} v = v := by
  apply projectionFixed B (measurableSet_singleton _)
  have he := (graphZero B freqMeas).mp h
  filter_upwards [he] with x hx
  simpa [freq] using hx

variable (D : Dynamics H hbar)

theorem simpleProject (hs : D.simple) (v : H.E) :
    D.energy.P {0} v = ⟪D.S.vacuum, v⟫_ℂ • D.S.vacuum := by
  obtain ⟨c, hc⟩ := hs _ (groundProject _ v)
  have he : ⟪D.energy.P {0} D.S.vacuum, v⟫_ℂ =
      ⟪D.S.vacuum, D.energy.P {0} v⟫_ℂ :=
    (fromSpectral D.energy).flip (measurableSet_singleton (0 : ℝ)) _ _
  rw [projectGround _ _ D.zero, hc, inner_smul_right, D.S.normalized, mul_one] at he
  rw [he, hc]

theorem vacuumIff (ht : Total D.S.column) (hc : ∀ v, Continuous fun t => D.S.act (.wait t) v) :
    VacuumAverage (Matrix.gram ℂ D.S.column) ↔ D.simple := by
  constructor
  · intro h
    let P := (innerSL ℂ D.S.vacuum).smulRight D.S.vacuum
    have he : D.energy.P {0} = P := by
      apply onTotal ht
      intro u
      apply eqByTotal ht
      intro w
      have hwu := tendsto_nhds_unique (crossAverage D hc (D.S.column w) (D.S.column u)) (h w u)
      change _ = ⟪D.S.column w, ⟪D.S.vacuum, D.S.column u⟫_ℂ • D.S.vacuum⟫_ℂ
      rw [inner_smul_right, mul_comm]
      exact hwu
    intro v hv
    exact ⟨⟪D.S.vacuum, v⟫_ℂ, (projectGround _ _ hv).symm.trans (DFunLike.congr_fun he v)⟩
  · intro hs w u
    have h := crossAverage D hc (D.S.column w) (D.S.column u)
    rw [simpleProject D hs, inner_smul_right, mul_comm] at h
    exact h

theorem necessaryK2 (C : Continuum hbar) : K2 C.kernel :=
  ⟨(vacuumIff C.D (continuumTotal C) (waitContinuous C)).mpr C.simple,
    (fieldIff C.D).mpr C.generators, necessaryDomination C⟩

theorem ofK2 (ht : Total D.S.column) (hc : ∀ v, Continuous fun t => D.S.act (.wait t) v)
    (h : K2 (Matrix.gram ℂ D.S.column)) :
    D.simple ∧ (∀ z, D.S.vacuum ∈ (D.field z).operator.domain) ∧ Irreducible D :=
  ⟨(vacuumIff D ht hc).mp h.1, (fieldIff D).mp h.2.1, irreducibleOfDomination ht h.2.2⟩

end QG.Recognition
