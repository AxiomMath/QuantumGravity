import QG.Geometry.Constraints.SourceGerms
import QG.Geometry.Constraints.AnalyticSolve
import QG.Geometry.Constraints.SpatialBootstrap

/-! The analytic implicit solution at every Sobolev order s+3. The
ambient data need not be TT. On TT labels the removed linear scalar
divergence and the linear momentum divergence vanish. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

/-- The two inverses acting on the quadratic sources with opposite signs. -/
def sourceInverse (s : ℕ) : Sources s →L[ℝ] Unknown s :=
  (-lapInv (s+1)).prodMap (vectorInv (s+1))

theorem inverse_equations {c : Constants} {s : ℕ} {w : Unknown s} {z : Fields}
    {v : Sources s}
    (h : z.scalarSource c (readPotential w) = ⇑(sobValue s 2 v.1))
    (hv : ∀ i, z.vectorSource c (readPotential w) i = ⇑(sobValue s 2 (v.2 i))) :
    sourceInverse s v = w ↔ Equations c z (readPotential w) := by
  change (-lapInv (s+1) v.1, vectorInv (s+1) v.2) = w ↔ _
  rw [Prod.ext_iff]
  change (-lapInv (s+1) v.1 = w.1 ∧ vectorInv (s+1) v.2 = w.2) ↔ _
  rw [← map_neg, laplace_classical_iff, vector_classical_iff, map_neg]
  simp only [Equations, h, hv, funext_iff, BoundedContinuousFunction.neg_apply]
  refine and_congr (forall_congr' fun _ => ?_) Iff.rfl
  dsimp only [readPotential]
  constructor <;> intro he <;> linarith

/-- Local analytic realization of the entire right hand side. The
first derivative at zero vanishes on data and potentials together. -/
theorem constraint_map (c : Constants) (s : ℕ) :
    ∃ F : Coupled s → Unknown s, AnalyticAt ℝ F 0 ∧ F 0 = 0 ∧
      HasFDerivAt F (0 : Coupled s →L[ℝ] Unknown s) 0 ∧
      ∀ᶠ p in 𝓝 0, F p = p.2 ↔ Equations c (readData p.1) (readPotential p.2) := by
  obtain ⟨U, hz, ha, hu, hd⟩ := (ambient_bounds s).scalar_source c
  choose V hz' hb hv hd' using (ambient_bounds s).vector_source c
  let W : Coupled s → SobVector (s+1) 2 := fun p i => V i p
  have hw : AnalyticAt ℝ W 0 := analyticAt_pi_iff.mpr hb
  have hdW : HasFDerivAt W (0 : Coupled s →L[ℝ] SobVector (s+1) 2) 0 := by
    refine hasFDerivAt_pi'.mpr fun i => ?_
    rw [ContinuousLinearMap.comp_zero]
    exact (hd' i rfl).1
  let R := fun p => (U p, W p)
  have hR : AnalyticAt ℝ R 0 := ha.prod hw
  have hR0 : R 0 = 0 := Prod.ext hz (funext hz')
  have hRd : HasFDerivAt R (0 : Coupled s →L[ℝ] Sources s) 0 := (hd rfl).1.prodMk hdW
  let L := sourceInverse s
  refine ⟨L ∘ R, (L.analyticAt _).comp hR, by rw [Function.comp_apply, hR0, map_zero], ?_, ?_⟩
  · have h := L.hasFDerivAt.comp 0 hRd
    rw [ContinuousLinearMap.comp_zero] at h
    exact h
  · filter_upwards [hu, eventually_all.mpr hv] with p hp hp'
    exact inverse_equations (v := R p) hp hp'

/-- A germ in the pair of Banach spaces. The uniqueness statement is
on a product neighborhood, hence applies also to translated solutions. -/
structure SolutionGerm (c : Constants) (s : ℕ) where
  solve : FreeData s → Unknown s
  origin : solve 0 = 0
  analytic : AnalyticAt ℝ solve 0
  flat : HasFDerivAt solve (0 : FreeData s →L[ℝ] Unknown s) 0
  equations : ∀ᶠ Z in 𝓝 0, Equations c (readData Z) (readPotential (solve Z))
  unique : ∀ᶠ p : Coupled s in 𝓝 0,
    Equations c (readData p.1) (readPotential p.2) → p.2 = solve p.1

theorem solution_germ_exists (c : Constants) (s : ℕ) : Nonempty (SolutionGerm c s) := by
  obtain ⟨F, ha, hz, hd, he⟩ := constraint_map c s
  obtain ⟨w, hw, hb, hs, hu⟩ := analytic_fixed_point ha hz hd
  let P := fun z => (z, w z)
  have hP : AnalyticAt ℝ P 0 := analyticAt_id.prod hb
  have h0 : P 0 = 0 := Prod.ext rfl hw
  have ht : Tendsto P (𝓝 0) (𝓝 0) := h0 ▸ hP.continuousAt.tendsto
  refine ⟨w, hw, hb, ?_, ?_, ?_⟩
  · have hdc := hd
    rw [← h0] at hdc
    have h := hdc.comp 0 hP.differentiableAt.hasFDerivAt
    rw [ContinuousLinearMap.zero_comp] at h
    exact h.congr_of_eventuallyEq (show F ∘ P =ᶠ[𝓝 0] w from hs).symm
  · filter_upwards [hs, ht.eventually he] with z h' he'
    exact he'.mp h'
  · filter_upwards [hu, he] with p h' he' hp
    exact h' (he'.mpr hp)

namespace SolutionGerm
variable {c : Constants} {s : ℕ} (S : SolutionGerm c s)

theorem bounds : FieldBounds s (fun z : FreeData s => readData z)
    (fun z => readPotential (S.solve z)) :=
  fieldBounds_of_analytic (Z := id) rfl S.origin analyticAt_id S.analytic

theorem integrable : ∀ᶠ Z in 𝓝 0, Integrable (grad2 (readPotential (S.solve Z)).u) := by
  have h := ((S.bounds.scalar_source c).improved.integral (by decide)).1
  filter_upwards [h, S.equations] with Z hZ he
  have he' : grad2 (readPotential (S.solve Z)).u =
      fun x => -(readData Z).scalarSource c (readPotential (S.solve Z)) x :=
    funext fun x => by rw [he.1, neg_neg]
  rw [he']
  exact hZ.neg

theorem regular :
    ∀ᶠ Z in 𝓝 0, ∀ z : Label, includeLabel s z = Z →
      RegularPotential (readPotential (S.solve Z)) := by
  filter_upwards [S.integrable, spatial_bootstrap S.analytic S.origin S.equations S.unique]
    with Z hi hs z hz
  obtain ⟨hu, hY⟩ := hs z hz
  exact ⟨hu, hY, (sobValue_falls _ _ (S.solve Z).1).limit (by decide),
    fun i => (sobValue_falls _ _ ((S.solve Z).2 i)).limit (by decide), hi⟩

theorem constraints :
    ∀ᶠ Z in 𝓝 0, ∀ z : Label, includeLabel s z = Z →
      Constraints c z (readPotential (S.solve Z)) := by
  filter_upwards [S.equations, S.bounds.metric_small c] with Z he hm z hz
  rw [← hz, readData_include] at he hm
  rw [← hz]
  obtain ⟨hu, hY⟩ := readPotential_smooth (S.solve (includeLabel s z))
  exact (equations_label_iff hu hY (fun x => hm x
    (Matrix.ext fun i j => metric_symmetric c z _ x j i))).mp he

end SolutionGerm
end QG.Geometry
