import QG.Geometry.Hamiltonian.GeneratorCurves

/-! The integrated variational formula at arbitrary small symmetric
states. The second argument of the comparison fixes the multipliers
before varying the first argument. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry.Hamiltonian
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {c : Constants}
  {z : E → Fields} {p m : E → Potentials} {s : ℕ}

def Generates (c : Constants) (z : E → Fields) (p : E → Potentials) (m : Potentials)
    (F : E → ℝ) (y : E) : Prop :=
  ∀ a : ℝ → E, a 0 = y → DifferentiableAt ℝ a 0 →
    let X := generator c (z y) (p y) (1 + m.u) m.Y
    let d := direction c (z ∘ a) (p ∘ a)
    Integrable (fun x => pairing (X x) (d x)) ∧
      HasDerivAt (F ∘ a) (∫ x, pairing (X x) (d x)) 0

theorem Generates.congr {y : E} {M : Potentials} {F G : E → ℝ}
    (h : Generates c z p M F y) (he : F =ᶠ[𝓝 y] G) : Generates c z p M G y := by
  intro a ha hd
  subst y
  exact ⟨(h a rfl hd).1, (h a rfl hd).2.congr_of_eventuallyEq
    (hd.continuousAt.tendsto.eventually he.symm)⟩

set_option maxHeartbeats 500000 in
theorem fixed_multipliers
    (H : FieldBounds s (z ∘ (Prod.fst : E × E → E)) (p ∘ Prod.fst))
    (G : FieldBounds s (z ∘ (Prod.snd : E × E → E)) (p ∘ Prod.snd))
    (hu : SobGerm (s+2) 0 false (fun y : E × E => (m y.2).u))
    (hv : ∀ i, SobGerm (s+2) 0 false (fun y : E × E => (m y.2).Y i))
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (z y) (p y)) :
    ∀ᶠ y in 𝓝 0, Generates c z p (m y) (fun w => potential c (z w) (p w) (m y)) y := by
  have h₁ : Tendsto (Prod.fst : E × E → E) (𝓝 0) (𝓝 0) := continuous_fst.continuousAt
  have h₂ : Tendsto (Prod.snd : E × E → E) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  have h₃ : Tendsto (fun y : E => (y,y)) (𝓝 0) (𝓝 0) :=
    (continuous_id.prodMk continuous_id).continuousAt
  have hn : WithConstant (s+2) (fun y : E × E => 1 + (m y.2).u) :=
    (WithConstant.const _ 1).add hu.adjoin
  have hc := integral_change (m := m ∘ Prod.snd) H G c hu hv (h₁.eventually hs)
    (h₂.eventually hs)
  have hd := difference_decay H G c hn hv
  filter_upwards [hs, h₃.eventually (state_regular H c), h₃.eventually (curves H c),
    h₃.eventually hc.eventually_nhds, h₃.eventually (hd.under_integral (by decide))]
    with y hy hreg hcur hchange hder a ha ha'
  subst y
  let b := fun t => (a t, a 0)
  let m₀ := m (a 0)
  let X := generator c (z (a 0)) (p (a 0)) (1+m₀.u) m₀.Y
  let d := direction c (z ∘ a) (p ∘ a)
  have hb : DifferentiableAt ℝ b 0 := ha'.prodMk (differentiableAt_const _)
  have hR : RegularState c ((z ∘ a) 0) ((p ∘ a) 0) := hreg hy.1 hy.2
  have ht (x : Space3) : CurveAt c (z ∘ a) (p ∘ a) m₀.Y x := hcur b rfl hb _ x
  obtain ⟨hi, hD⟩ := hder b rfl hb (fun x => pairing (X x) (d x))
    (fun x => difference_deriv (ht x) (1+m₀.u) hR)
  refine ⟨hi, (hD.add_const (potential c (z (a 0)) (p (a 0)) m₀)).congr_of_eventuallyEq ?_⟩
  filter_upwards [hb.continuousAt.tendsto.eventually hchange] with t ht'
  exact (sub_add_cancel _ _).symm.trans (congrArg (· + potential c (z (a 0)) (p (a 0)) m₀) ht')

set_option synthInstance.maxSize 1024

theorem first_variation {Z : E → FreeData s} {P M : E → Unknown s}
    (hz : Z 0 = 0) (hp : P 0 = 0) (hm : M 0 = 0)
    (ha : AnalyticAt ℝ Z 0) (hb : AnalyticAt ℝ P 0) (hd : AnalyticAt ℝ M 0)
    (hs : ∀ᶠ y in 𝓝 0, Symmetric c (readData (Z y)) (readPotential (P y))) :
    ∀ᶠ y in 𝓝 0, Generates c (readData ∘ Z) (readPotential ∘ P) (readPotential (M y))
      (fun w => potential c (readData (Z w)) (readPotential (P w)) (readPotential (M y))) y := by
  have H := fieldBounds_of_analytic (Z := Z ∘ (Prod.fst : E × E → E)) (P := P ∘ Prod.fst)
    hz hp (ha.comp_of_eq analyticAt_fst rfl) (hb.comp_of_eq analyticAt_fst rfl)
  have G := fieldBounds_of_analytic (Z := Z ∘ (Prod.snd : E × E → E)) (P := P ∘ Prod.snd)
    hz hp (ha.comp_of_eq analyticAt_snd rfl) (hb.comp_of_eq analyticAt_snd rfl)
  have L := fieldBounds_of_analytic (Z := Z ∘ (Prod.snd : E × E → E)) (P := M ∘ Prod.snd)
    hz hm (ha.comp_of_eq analyticAt_snd rfl) (hd.comp_of_eq analyticAt_snd rfl)
  exact fixed_multipliers (z := readData ∘ Z) (p := readPotential ∘ P) (m := readPotential ∘ M)
    H G L.u L.Y hs

end QG.Geometry.Hamiltonian
