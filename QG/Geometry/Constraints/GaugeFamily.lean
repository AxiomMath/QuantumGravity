import QG.Geometry.Constraints.GaugeOperator
import QG.Geometry.Constraints.GaugeFlat
import QG.Geometry.Constraints.GaugeBounds
import QG.Geometry.Constraints.BranchRadius

/-! One bounded inverse on the full source space, uniform over small
data. The operator is the gauge variation, including both Lie terms.
No transversality is required to invert the bracket. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

variable {s : ℕ} {c : Constants}

theorem readPotential_smul (r : ℝ) (u : Unknown s) :
    (readPotential (r • u)).u = r • (readPotential u).u ∧
    (readPotential (r • u)).Y = r • (readPotential u).Y := by
  simp only [readPotential, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, map_smul]
  exact ⟨rfl, rfl⟩

theorem gaugeBracket_smul (c : Constants) (z : Fields) (p : Potentials)
    (r : ℝ) (u : Unknown s) (i : SourceIndex) :
    gaugeBracket c z p (readPotential (r • u)).u (readPotential (r • u)).Y i =
      r * gaugeBracket c z p (readPotential u).u (readPotential u).Y i := by
  obtain ⟨hs, hv⟩ := gauge_scale c z p (readPotential u).u (readPotential u).Y r
  rw [(readPotential_smul r u).1, (readPotential_smul r u).2]
  unfold gaugeBracket
  rw [hs, hv]
  rcases i with ⟨_ | j, x⟩ <;> rfl

namespace SolutionGerm
variable (S : SolutionGerm c s)

def bracket (Z : FreeData s) (u : Unknown s) : SourceIndex → ℝ :=
  gaugeBracket c (readData Z) (readPotential (S.solve Z)) (readPotential u).u (readPotential u).Y

theorem bracket_origin (u : Unknown s) (i : SourceIndex) :
    S.bracket 0 u i = sourceEval s i (flatBracket c s u) := by
  rw [bracket, S.origin, gaugeBracket, (gauge_flat c u).1, (gauge_flat c u).2, flatBracket_eval]

theorem bracket_map :
    ∃ F : Coupled s → Sources s, AnalyticAt ℝ F 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ i, sourceEval s i (F y) = S.bracket y.1 y.2 i := by
  let Z : Coupled s → FreeData s := Prod.fst
  let W : Coupled s → Unknown s := S.solve ∘ Z
  have ha : AnalyticAt ℝ Z 0 := analyticAt_fst
  have H := fieldBounds_of_analytic (Z := Z) (P := W) rfl S.origin ha
    (S.analytic.comp_of_eq ha rfl)
  have hn := (ambient_bounds s).u.adjoin
  have hV := (ambient_bounds s).Y
  obtain ⟨F, _, hF, he, _⟩ := pack_sources
    (H.gauge_trace c hn hV) (H.gauge_shift c hn hV)
  exact ⟨F, hF, he⟩

theorem bracket_inverse :
    ∃ M : FreeData s → Unknown s ≃L[ℝ] Sources s,
      M 0 = flatBracket c s ∧
      AnalyticAt ℝ (fun Z => (M Z).toContinuousLinearMap) 0 ∧
      AnalyticAt ℝ (fun Z => (M Z).symm.toContinuousLinearMap) 0 ∧
      ∃ C : ℝ, 0 < C ∧ ∀ᶠ Z in 𝓝 0,
        ‖(M Z).symm.toContinuousLinearMap‖ ≤ C ∧ ∀ u i, sourceEval s i (M Z u) = S.bracket Z u i := by
  obtain ⟨F, ha, he⟩ := S.bracket_map
  have h0 : ∀ᶠ u in 𝓝 0, F (0, u) = flatBracket c s u := by
    let L := ContinuousLinearMap.inr ℝ (FreeData s) (Unknown s)
    filter_upwards [(L.continuous.tendsto' 0 0 (map_zero L)).eventually he] with u hu
    exact source_ext fun i => (hu i).trans (S.bracket_origin u i)
  exact analytic_family (sourceEval s) (flatBracket c s) ha h0 S.bracket he
    (.of_forall fun Z u t i => gaugeBracket_smul _ _ _ _ _ _)

end SolutionGerm
end QG.Geometry
