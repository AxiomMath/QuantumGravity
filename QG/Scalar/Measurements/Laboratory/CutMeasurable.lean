import QG.Scalar.Laboratory.Controls.ProperClock
import QG.Registration.Complement
import QG.Recognition.Uniform

/-! Measurability on the full transported domain. Test finite cuts
on fixed columns, then use their symmetry before inserting the waits. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Classical Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Canonical.AppliedStress
open private properKernel properKernel_support from QG.Scalar.Laboratory.Controls.ProperClock

private theorem strong_of_dense_tests {α : Type} [MeasurableSpace α] {H : Hilbert}
    {V : Submodule ℂ H.E} (hd : Dense (V : Set H.E)) {F : α → H.E}
    (h : ∀ u : V, StronglyMeasurable fun s => ⟪u.val, F s⟫_ℂ) :
    StronglyMeasurable F := by
  have hall (u : H.E) : StronglyMeasurable fun s => ⟪u, F s⟫_ℂ := by
    obtain ⟨v, hv, hlim⟩ := mem_closure_iff_seq_limit.mp (hd u)
    apply stronglyMeasurable_of_tendsto atTop (f := fun n s => ⟪v n, F s⟫_ℂ)
      (fun n => h ⟨v n, hv n⟩)
    exact tendsto_pi_nhds.mpr fun _ => hlim.inner tendsto_const_nhds
  obtain ⟨ι, b, _⟩ := exists_hilbertBasis ℂ H.E
  let : Countable ι := Registration.countableBasisIndex b
  apply stronglyMeasurable_of_tendsto atTop
    (f := fun t : Finset ι => fun s => ∑ i ∈ t, ⟪b i, F s⟫_ℂ • b i)
  · intro t
    induction t using Finset.induction_on with
    | empty => simp only [Finset.sum_empty]; exact stronglyMeasurable_const
    | @insert i t hi ih =>
      simp only [Finset.sum_insert hi]
      exact ((hall (b i)).smul stronglyMeasurable_const).add ih
  · refine tendsto_pi_nhds.mpr fun s => ?_
    simp only [← HilbertBasis.repr_apply_apply]
    exact b.hasSum_repr (F s)

variable {c : Constants} {x : Realized c} {R : Smoothing} {C d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four}

/-- These real finite-cut expectations are the scalars in
`SplitRows.diagonal`, with the labelled vector and spatial centre fixed. -/
def MeasurableCuts (T : Table x R C d I g) : Prop :=
  ∀ r ρ k i j (v : fifth x), Measurable fun a : I =>
    (⟪v.val, (T a r ρ).cut k r i j v⟫_ℂ).re

variable {T : Table x R C d I g}

private theorem cut_pair_measurable (h : MeasurableCuts T)
    (r : Space3) (ρ : Width d) (k : ℕ) (i j : Index) (u v : fifth x) :
    StronglyMeasurable fun a : I => ⟪u.val, (T a r ρ).cut k r i j v⟫_ℂ := by
  let A (a : I) := (T a r ρ).cut k r i j
  have hRe (w : fifth x) :
      Measurable fun a => (⟪u.val, A a w⟫_ℂ).re := by
    have he (a : I) : (⟪u.val, A a w⟫_ℂ).re =
        ((⟪(u+w).val, A a (u+w)⟫_ℂ).re - (⟪u.val, A a u⟫_ℂ).re -
          (⟪w.val, A a w⟫_ℂ).re) / 2 := by
      have hs : ⟪w.val, A a u⟫_ℂ = conj ⟪u.val, A a w⟫_ℂ := by
        rw [inner_conj_symm]
        exact (T a r ρ).cutSymmetric k r i j w u
      simp only [Submodule.coe_add, map_add, inner_add_left, inner_add_right, hs,
        Complex.add_re, Complex.conj_re]
      ring
    simp_rw [he]
    exact (((h r ρ k i j (u+w)).sub (h r ρ k i j u)).sub (h r ρ k i j w)).div_const _
  have hIm : Measurable fun a => (⟪u.val, A a v⟫_ℂ).im := by
    simpa only [map_smul, inner_smul_right, Complex.I_mul_re, Pi.neg_def, neg_neg] using
      (hRe (Complex.I • v)).neg
  have hm := (Complex.continuous_ofReal.measurable.comp (hRe v)).add
    ((Complex.continuous_ofReal.measurable.comp hIm).mul_const Complex.I)
  simpa only [Function.comp_def, Pi.add_def, Complex.re_add_im, A] using hm.stronglyMeasurable

theorem clockDate_continuous (hd : 0 < d) (L : Clock R I d g p) :
    Continuous (fun t : tsupport L.kernel => L.date t.val) := by
  let σ : ℝ := if p.1+d/2 ∈ I then 1 else -1
  have hσ : σ = 1 ∨ σ = -1 := by unfold σ; split <;> simp
  have hk : L.kernel = properKernel R d σ := funext L.shape
  refine continuousOn_iff_continuous_domRestrict.mp fun s hs => ?_
  have hm : σ*s ∈ Ioo 0 (d/4) :=
    properKernel_support R hd hσ (by rwa [← hk])
  exact (L.derivative s (Ioo_subset_Icc_self hm)).2.continuousAt.continuousWithinAt

/-- Apply each finite cut to a moving column. Symmetry moves the cut to
the fixed test vector, so measurability never requires a uniform graph
bound on the moving column. -/
theorem cutIntegrand_measurable (hd : 0 < d) (hV : Dense (fifth x : Set x.H.E))
    (h : MeasurableCuts T) (L : Clock R I d g p) (ρ : Width d)
    (i j : Index) (v : transported x p.1 L.kernel L.date) (k : ℕ) :
    AEStronglyMeasurable (cutIntegrand T L ρ i j v k) volume := by
  let E := tsupport L.kernel
  let a (s : E) : I := ⟨L.date s.val, L.inside s.val s.property⟩
  have ht := clockDate_continuous hd L
  have ha : Continuous a := ht.subtype_mk _
  let A (u : I) := (T u p.2 ρ).cut k p.2 i j
  let z (s : E) := onColumn L v s.val s.property
  have hz : Continuous fun s => (z s).val :=
    (waitContinuous x.C v.val).comp (ht.sub continuous_const)
  have hCut (u : fifth x) : StronglyMeasurable fun t => A t u :=
    strong_of_dense_tests (H := x.H) hV fun w => cut_pair_measurable h p.2 ρ k i j w u
  have hMoved : StronglyMeasurable fun s => A (a s) (z s) := by
    apply strong_of_dense_tests (H := x.H) hV
    intro w
    have he (s : E) : ⟪w.val, A (a s) (z s)⟫_ℂ = ⟪A (a s) w, (z s).val⟫_ℂ :=
      (T (a s) p.2 ρ).cutSymmetric k p.2 i j w (z s)
    simp_rw [he]
    exact ((hCut w).comp_measurable ha.measurable).inner hz.stronglyMeasurable
  have hWait : Continuous (fun y : ℝ × x.H.E => x.wait (p.1-y.1) y.2) :=
    continuousAction (fun y : ℝ × x.H.E => x.wait (p.1-y.1))
      (fun u => (waitContinuous x.C u).comp (continuous_const.sub continuous_fst)) continuous_snd
  have hKernel : Continuous (fun s : E => L.kernel s.val) :=
    (L.unit.1 0).continuous.comp continuous_subtype_val
  have hProduct := hKernel.stronglyMeasurable.smul
    (hWait.comp_stronglyMeasurable (ht.stronglyMeasurable.prodMk hMoved))
  borelize x.H.E
  exact (hProduct.measurable.dite (measurable_const (a := (0 : x.H.E)))
    (isClosed_tsupport _).measurableSet).aestronglyMeasurable

end QG.Scalar.Measurements.Laboratory
