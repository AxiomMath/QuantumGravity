import QG.Witness.SiteSelection

/-! A countable set of onto registrations suffices. Use second
countability of finite vector lists and strict tolerances, without
requiring separability of the operator norm on unitaries. -/

noncomputable section
open Filter MeasureTheory Set TopologicalSpace
open scoped Classical Topology
namespace QG.Witness
open ScalarModel

variable {F H : Hilbert} {w : ℕ → H.E}

def ProbeFit (w : ℕ → H.E) (x : ℕ → F.E) (n : ℕ) (U : Unitary F H) :=
  ∀ j : Fin n, dist (U (x j)) (w j) < 1 / ((n : ℝ) + 1)

structure Registrations (F : Hilbert) (w : ℕ → H.E) where
  maps : ℕ → ℕ → Unitary F H
  covers : ∀ n x U, ProbeFit w x n U → ∃ k, ProbeFit w x n (maps n k)

theorem countableRegistrations (U₀ : Unitary F H) (w : ℕ → H.E) :
    Nonempty (Registrations F w) := by
  have each (n : ℕ) : ∃ T : ℕ → Unitary F H,
      ∀ x U, ProbeFit w x n U → ∃ k, ProbeFit w x n (T k) := by
    let S (U : Unitary F H) := {x : ℕ → F.E | ProbeFit w x n U}
    have ho (U) : IsOpen (S U) := by
      simp only [S,ProbeFit,ofPred_forall]
      exact isOpen_iInter_of_finite fun j => isOpen_lt
        ((U.continuous.comp (continuous_apply (j : ℕ) :
          Continuous fun x : ℕ → F.E => x j)).dist continuous_const) continuous_const
    obtain ⟨s,hs,he⟩ := isOpen_iUnion_countable S ho
    refine ⟨enumerateCountable hs U₀,fun x U hx => ?_⟩
    have hm : x ∈ ⋃ V ∈ s, S V := he.symm ▸ mem_iUnion.mpr ⟨U,hx⟩
    obtain ⟨V,hv,hx⟩ := mem_iUnion₂.mp hm
    obtain ⟨k,rfl⟩ := subset_range_enumerate hs U₀ hv
    exact ⟨k,hx⟩
  choose T hT using each
  exact ⟨T,hT⟩

namespace Registrations
variable (R : Registrations F w)

def length (N : ℕ) (x : ℕ → F.E) :=
  Nat.findGreatest (fun n => ∃ k, ProbeFit w x n (R.maps n k)) N

theorem le_length {n N : ℕ} {x : ℕ → F.E} {U : Unitary F H}
    (hn : n ≤ N) (h : ProbeFit w x n U) : n ≤ R.length N x :=
  Nat.le_findGreatest hn (R.covers n x U h)

theorem success (N : ℕ) (x : ℕ → F.E) :
    ∃ k, ProbeFit w x (R.length N x) (R.maps (R.length N x) k) :=
  Nat.findGreatest_spec (P := fun n => ∃ k, ProbeFit w x n (R.maps n k))
    (Nat.zero_le N) ⟨0,fun j => Fin.elim0 j⟩

def code (N : ℕ) (x : ℕ → F.E) : ℕ × ℕ :=
  (R.length N x, Nat.find (R.success N x))

def pick (N : ℕ) (x : ℕ → F.E) :=
  Function.uncurry R.maps (R.code N x)

theorem fits (N : ℕ) (x : ℕ → F.E) :
    ProbeFit w x (R.length N x) (R.pick N x) :=
  Nat.find_spec (R.success N x)

theorem measurable_code {X : Type} [MeasurableSpace X] (N : ℕ)
    {x : X → ℕ → F.E} (hx : ∀ j, StronglyMeasurable fun a => x a j) :
    Measurable fun a => R.code N (x a) := by
  have hm (n k) : MeasurableSet {a | ProbeFit w (x a) n (R.maps n k)} := by
    simp only [ProbeFit,ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    exact (((R.maps n k).continuous.comp_stronglyMeasurable (hx i)).dist
      stronglyMeasurable_const).measurable isOpen_Iio.measurableSet
  have hl : Measurable fun a => R.length N (x a) := by
    refine measurable_findGreatest (p := fun a n => ∃ k, ProbeFit w (x a) n (R.maps n k))
      fun n _ => ?_
    rw [ofPred_exists]
    exact MeasurableSet.iUnion (hm n)
  refine hl.prodMk (measurable_find (fun a => R.success N (x a)) fun k => ?_)
  have hp : Measurable fun p : X × ℕ => ProbeFit w (x p.1) p.2 (R.maps p.2 k) :=
    measurable_from_prod_countable_left fun n => measurableSet_setOfPred.mp (hm n k)
  exact measurableSet_setOfPred.mpr (hp.comp (measurable_id.prodMk hl))

end Registrations

/-- The same countable choice acts on varying measurable inputs in
both directions, also after a record-dependent change of settings. -/
theorem readRegistration {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {T : X → Unitary F H} {f : X → ℕ × ℕ} (hf : Measurable f)
    (V : ℕ × ℕ → Unitary F H) (h : ∀ x, T x = V (f x)) {θ : Y → X} (hθ : Measurable θ)
    {v : Y → F.E} (hv : StronglyMeasurable v) :
    StronglyMeasurable fun y => T (θ y) (v y) := by
  let : MeasurableSpace H.E := borel _
  have : BorelSpace H.E := ⟨rfl⟩
  have hm : Measurable fun z : Y × (ℕ × ℕ) => V z.2 (v z.1) :=
    measurable_from_prod_countable_left fun i =>
      ((V i).continuous.comp_stronglyMeasurable hv).measurable
  simp_rw [h]
  exact (hm.comp (measurable_id.prodMk (hf.comp hθ))).stronglyMeasurable

end QG.Witness
