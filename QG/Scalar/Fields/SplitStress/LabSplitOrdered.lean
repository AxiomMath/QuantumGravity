import QG.Scalar.Fields.SplitStress.LabSplitProduct
import QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds
import QG.Boson.Ordinary

/-! Pull the two successive physical field actions back from the free offset. -/

noncomputable section

open scoped Topology InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Canonical.AppliedStress (fifth)
open private lowerClock_freeUnitary lowerClock_freeUnitary_symm
  from QG.Scalar.Scattering.LowerClock.LowerClockInsertionEnds

set_option autoImplicit false

/-- The ordered field product on the common fifth domain, with the free
offset removed from its value and the physical field Gram as its pairing. -/
theorem labSplitOrdered {c : Constants} {x : Realized c} {f : Factors x}
    (hf : Assigned x f) (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ (Y : fifth x → ℝ → Label → x.H.E) (V : Label → x.H.E)
      (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E),
      Continuous V ∧
        (∀ v s z, Graph (x.D.field z).operator (Lab.offset x s v.val) (Y v s z)) ∧
        (∀ z, Graph (x.D.field z).operator x.o (V z)) ∧
        (∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v)) ∧
        (∀ v s z w, Graph (x.D.field z).operator (Y v s w) (Lab.offset x s (T s z w v))) ∧
        ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ := by
  obtain ⟨Y, V, _, hVc, hY, hV⟩ := labSplitGraph hf a S b hx
  obtain ⟨P, hPc, hP⟩ := labSplitProduct a S b hx
  have hSecond (v : fifth x) (s : ℝ) (z w : Label) :
      Graph (x.D.field z).operator (Y v s w) (P v s z w) := by
    obtain ⟨y, hy, hp⟩ := hP v s z w
    rw [graphUnique (hY v s w) hy]
    exact hp
  let O (s : ℝ) : Unitary x.H x.H :=
    (x.J.symm.trans (lowerClock_freeUnitary x s)).trans x.J
  have hOffset (s : ℝ) (v : x.H.E) : O s v = Lab.offset x s v := rfl
  have yAdd (s : ℝ) (z : Label) (v u : fifth x) :
      Y (v + u) s z = Y v s z + Y u s z := by
    have h : Graph (x.D.field z).operator
        (Lab.offset x s v.val + Lab.offset x s u.val) (Y v s z + Y u s z) :=
      graphMem.mpr ((x.D.field z).operator.graph.add_mem
        (graphMem.mp (hY v s z)) (graphMem.mp (hY u s z)))
    exact graphUnique (hY (v + u) s z)
      (by simpa only [← hOffset, Submodule.coe_add, map_add] using h)
  have ySmul (s : ℝ) (z : Label) (k : ℂ) (v : fifth x) :
      Y (k • v) s z = k • Y v s z := by
    have h : Graph (x.D.field z).operator
        (k • Lab.offset x s v.val) (k • Y v s z) :=
      graphMem.mpr ((x.D.field z).operator.graph.smul_mem k (graphMem.mp (hY v s z)))
    exact graphUnique (hY (k • v) s z)
      (by simpa only [← hOffset, Submodule.coe_smul, map_smul] using h)
  let T (s : ℝ) (z w : Label) : fifth x →ₗ[ℂ] x.H.E :=
    { toFun := fun v => (O s).symm (P v s z w)
      map_add' := fun v u => by
        change (O s).symm (P (v + u) s z w) = (O s).symm (P v s z w) + (O s).symm (P u s z w)
        rw [← map_add]
        apply congrArg (O s).symm
        apply graphUnique (hSecond (v + u) s z w)
        rw [yAdd]
        exact graphMem.mpr ((x.D.field z).operator.graph.add_mem
          (graphMem.mp (hSecond v s z w)) (graphMem.mp (hSecond u s z w)))
      map_smul' := fun k v => by
        change (O s).symm (P (k • v) s z w) = k • (O s).symm (P v s z w)
        rw [← map_smul]
        apply congrArg (O s).symm
        apply graphUnique (hSecond (k • v) s z w)
        rw [ySmul]
        exact graphMem.mpr ((x.D.field z).operator.graph.smul_mem k
          (graphMem.mp (hSecond v s z w))) }
  have hUnshift (s : ℝ) (z w : Label) (v : fifth x) :
      Lab.offset x s (T s z w v) = P v s z w := by
    rw [← hOffset]
    exact (O s).apply_symm_apply _
  have hFree (v : x.H.E) : Continuous (fun s : ℝ => x.F.free s v) := by
    simp_rw [← translations_time x.F]
    have hTime : Continuous (fun s : ℝ => ((-s, 0) : Four)) :=
      continuous_neg.prodMk continuous_const
    exact (translations_strong (hbar := c.hbar) x.F.charge v).comp hTime
  have hOrbit (v : x.H.E) : Continuous (fun s : ℝ => (O s).symm v) := by
    change Continuous (fun s : ℝ => x.J ((lowerClock_freeUnitary x s).symm (x.J.symm v)))
    simp_rw [lowerClock_freeUnitary_symm]
    exact x.J.continuous.comp ((hFree (x.J.symm v)).comp continuous_neg)
  refine ⟨Y, V, T, hVc, hY, hV, ?_, ?_, ?_⟩
  · intro v
    apply continuous_iff_continuousAt.mpr
    intro p
    exact unitary_tendsto_apply (U := fun q : ℝ × Label × Label => (O q.1).symm)
      (V := (O p.1).symm) (fun u => ((hOrbit u).comp continuous_fst).tendsto p)
      ((hPc v).tendsto p)
  · intro v s z w
    rw [hUnshift]
    exact hSecond v s z w
  · intro s z w v u
    calc
      ⟪v.val, T s z w u⟫_ℂ = ⟪O s v.val, O s (T s z w u)⟫_ℂ :=
        ((O s).inner_map_map _ _).symm
      _ = ⟪Y v s z, Y u s w⟫_ℂ := by
        rw [hOffset, hOffset, hUnshift]
        exact (symmetricPair (realSymmetric (x.D.field z) measurable_id)
          (hY v s z) (hSecond u s z w)).symm

end QG.Scalar.Fields
