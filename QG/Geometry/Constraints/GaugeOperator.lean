import QG.Geometry.Constraints.GaugeExpression
import QG.Geometry.Constraints.AnalyticFamily

/-! Evaluation of weighted sources. The first slot (none) is scalar,
and the other three are vector components. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

set_option synthInstance.maxSize 1024

abbrev SourceIndex := Option Axis × Space3

def sourceEval (s : ℕ) (i : SourceIndex) : Sources s →L[ℝ] ℝ :=
  match i.1 with
  | none => sobEval s 2 i.2 ∘L ContinuousLinearMap.fst ℝ _ _
  | some j => sobEval s 2 i.2 ∘L (ContinuousLinearMap.proj j ∘L ContinuousLinearMap.snd ℝ _ _)

def sourcePair (f : Function3) (g : Vector3) (i : SourceIndex) : ℝ :=
  match i.1 with
  | none => f i.2
  | some j => g j i.2

theorem source_ext {s : ℕ} {p q : Sources s}
    (he : ∀ i, sourceEval s i p = sourceEval s i q) : p = q :=
  Prod.ext (sobValue_ext _ _ fun x => he (none, x))
    (funext fun j => sobValue_ext _ _ fun x => he (some j, x))

theorem source_pair_eq {s : ℕ} {p : Sources s} {f : Function3} {g : Vector3} :
    (∀ i, sourceEval s i p = sourcePair f g i) ↔
      f = ⇑(sobValue s 2 p.1) ∧ ∀ j, g j = ⇑(sobValue s 2 (p.2 j)) := by
  constructor
  · intro h
    exact ⟨funext fun x => (h (none, x)).symm, fun j => funext fun x => (h (some j, x)).symm⟩
  · rintro ⟨h, hg⟩ ⟨i, x⟩
    cases i with
    | none => exact (congrFun h x).symm
    | some j => exact (congrFun (hg j) x).symm

theorem pack_sources {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : ℕ} {q : Bool} {f : E → Function3} {g : E → Vector3}
    (hf : SobGerm s 2 q f) (hg : ∀ j, SobGerm s 2 q (fun y => g y j)) :
    ∃ W : E → Sources s, W 0 = 0 ∧ AnalyticAt ℝ W 0 ∧
      (∀ᶠ y in 𝓝 0, ∀ i, sourceEval s i (W y) = sourcePair (f y) (g y) i) ∧
      (q = true → HasFDerivAt W (0 : E →L[ℝ] Sources s) 0) := by
  obtain ⟨A, hA, ha, he, hd⟩ := hf
  choose B hB hb he' hd' using hg
  let V : E → SobVector (s+1) 2 := fun y j => B j y
  have hV : AnalyticAt ℝ V 0 := analyticAt_pi_iff.mpr hb
  refine ⟨fun y => (A y, V y), Prod.ext hA (funext hB), ha.prod hV, ?_, fun h => ?_⟩
  · filter_upwards [he, eventually_all.mpr he'] with y hy hy'
    exact source_pair_eq.mpr ⟨hy, hy'⟩
  · have hdV : HasFDerivAt V (0 : E →L[ℝ] SobVector (s+1) 2) 0 := by
      refine hasFDerivAt_pi'.mpr fun j => ?_
      rw [ContinuousLinearMap.comp_zero]
      exact (hd' j h).1
    exact (hd h).1.prodMk hdV

/-- The actual gauge bracket at a fixed datum and constraint solution. -/
def gaugeBracket (c : Constants) (z : Fields) (p : Potentials)
    (n : Function3) (V : Vector3) : SourceIndex → ℝ :=
  sourcePair (gaugeTrace c z p n V) (gaugeShift c z p n V)

def flatLapse (c : Constants) (s : ℕ) : Sob (s+3) 0 ≃L[ℝ] Sob (s+1) 2 :=
  ContinuousLinearEquiv.equivOfInverse ((-2 / c.gamma) • sobLap (s+1) 0)
    ((-2 / c.gamma)⁻¹ • lapInv (s+1))
    (fun u => by
      have hr : (-2 / c.gamma) ≠ 0 := div_ne_zero (by norm_num) (gamma_pos c).ne'
      simp only [smul_apply, map_smul, lapInv_sobLap, smul_inv_smul₀ hr])
    (fun v => by
      have hr : (-2 / c.gamma) ≠ 0 := div_ne_zero (by norm_num) (gamma_pos c).ne'
      simp only [smul_apply, map_smul, sobLap_lapInv, inv_smul_smul₀ hr])

def flatBracket (c : Constants) (s : ℕ) : Unknown s ≃L[ℝ] Sources s :=
  (flatLapse c s).prodCongr (vectorEquiv (s+1))

theorem flatBracket_eval (c : Constants) {s : ℕ} (u : Unknown s) :
    ∀ i, sourceEval s i (flatBracket c s u) =
      sourcePair (fun x => -2 / c.gamma * grad2 (readPotential u).u x)
        (vectorLap (readPotential u).Y) i := by
  apply source_pair_eq.mpr
  constructor
  · change _ = ⇑(sobValue s 2 ((-2 / c.gamma) • sobLap (s+1) 0 u.1))
    rw [map_smul]
    funext x
    rw [BoundedContinuousFunction.smul_apply, smul_eq_mul, sobValue_lap]
    rfl
  · exact fun i => (sobValue_vectorLap s u.2 i).symm

end QG.Geometry
