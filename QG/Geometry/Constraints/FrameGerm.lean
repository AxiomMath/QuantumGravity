import QG.Geometry.Constraints.FrameGeometry
import QG.Geometry.Constraints.FrameRoot
import QG.Geometry.Constraints.MetricGerm

/-! The symmetric coframe and its inverse on one weighted neighborhood.
The extension to general matrices is used for analytic dependence.
Only the symmetric inputs are used as Riemannian metrics. -/

noncomputable section
open Filter Matrix
open scoped Topology
namespace QG.Geometry
open ScalarModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {s : ℕ} {h F e : E → Metric3}

namespace MetricGerm

theorem delta (H : MetricGerm s h) (i j : Axis) :
    SobGerm (s+2) 0 false (fun y x => h y x i j - kr i j) :=
  (H.entry i j).subtract fun x => by rw [H.origin]; rfl

theorem inverse_germ (H : MetricGerm s h) :
    MetricGerm s (fun y x => (h y x)⁻¹) :=
  ⟨H.inverse, fun x => by simp [H.origin]⟩

theorem positive_det (H : MetricGerm s h) :
    ∀ᶠ y in 𝓝 0, ∀ x, 0 < (h y x).det :=
  (WithConstant.det H.entry).decay.positive fun x => by rw [H.origin, det_one]

theorem matSmooth (H : MetricGerm s h) : ∀ᶠ y in 𝓝 0, MatSmooth (s+2) (h y) :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (H.entry i j).smooth

theorem volume_smooth (H : MetricGerm s h) :
    ∀ᶠ y in 𝓝 0, ContDiff ℝ 1 (fun x => Real.sqrt (h y x).det) :=
  H.density.smooth.mono fun _ hy => hy.of_le (by exact_mod_cast (show 1 ≤ s + 2 by omega))

theorem christ_smooth (H : MetricGerm s h) :
    ∀ᶠ y in 𝓝 0, ∀ i, MatSmooth 1 (christ (h y) i) :=
  eventually_all.mpr fun i => eventually_all.mpr fun a => eventually_all.mpr fun j =>
    ((H.connection a i j).lower (Nat.succ_pos s)).smooth

theorem coframe (H : MetricGerm s h) :
    ∃ F : E → Metric3, MetricGerm s F ∧
      ∀ᶠ y in 𝓝 0, (∀ x, F y x * F y x = h y x) ∧
        ((∀ x, (h y x).IsSymm) → ∀ x, (F y x).IsSymm) := by
  choose A hz ha he _ using H.delta
  let B : E → SobMatrix (s+3) 0 := fun y i j => A i j y
  have hb : AnalyticAt ℝ B 0 :=
    analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr (ha i)
  have h0 : B 0 = 0 := funext fun i => funext (hz i)
  obtain ⟨R, hr, hR, hs⟩ := frame_root (s+2)
  let F : E → Metric3 := fun y x => 1 + matrixValue (s+2) 0 (R (B y)) x
  have hf : AnalyticAt ℝ (R ∘ B) 0 := hR.comp_of_eq hb h0
  refine ⟨F, ⟨fun i j => ⟨kr i j, ?_⟩, ?_⟩, ?_⟩
  · apply (SobGerm.of_analytic
      (analyticAt_pi_iff.mp (analyticAt_pi_iff.mp hf i) j) (by simp [h0, hr])).congr
    exact .of_forall fun y => funext fun x => by
      change _ = (kr i j + sobValue _ _ (R (B y) i j) x) - kr i j
      rw [add_sub_cancel_left]
      rfl
  · intro x
    ext i j
    simp [F, h0, hr, matrixValue]
  · have ht : Tendsto B (𝓝 0) (𝓝 0) := h0 ▸ hb.continuousAt.tendsto
    filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i),
      ht.eventually hs] with y hy hy'
    have hm (x : Space3) : matrixValue (s+2) 0 (B y) x = h y x - 1 := by
      ext i j
      exact (congrFun (hy i j) x).symm
    constructor
    · intro x
      unfold F
      rw [← pow_two, hy'.1, hm, add_sub_cancel]
    · intro symm x
      have hsymm (i j : Axis) : B y i j = B y j i := by
        apply sobValue_injective
        ext v
        change matrixValue (s+2) 0 (B y) v i j = matrixValue (s+2) 0 (B y) v j i
        rw [hm, (Matrix.IsSymm.sub (symm v) Matrix.isSymm_one).apply]
      apply Matrix.IsSymm.add Matrix.isSymm_one
      ext i j
      simp only [transpose_apply, matrixValue, Matrix.of_apply, hy'.2 hsymm j i]

theorem frames (H : MetricGerm s h) :
    ∃ F e : E → Metric3, MetricGerm s F ∧ MetricGerm s e ∧
      ∀ᶠ y in 𝓝 0, (∀ x, (h y x).IsSymm) →
        (∀ x, (F y x).IsSymm) ∧ OrthoFrame (h y) (F y) (e y) := by
  obtain ⟨F, hF, hs⟩ := H.coframe
  let e := fun y x => (F y x)⁻¹
  have he : MetricGerm s e := hF.inverse_germ
  refine ⟨F, e, hF, he, ?_⟩
  filter_upwards [H.smooth₂, hF.smooth₂, he.smooth₂, H.christ_smooth, H.positive_det,
    hF.positive_det, hs] with y hh hf he' hc hd hu hsq symm
  have hunit (x : Space3) := isUnit_iff_ne_zero.mpr (hu x).ne'
  exact ⟨hsq.2 symm, hh, hf, he', hc, hd, fun x => by rw [(hsq.2 symm x).eq, hsq.1],
    fun x => Matrix.mul_nonsing_inv _ (hunit x), fun x => Matrix.nonsing_inv_mul _ (hunit x)⟩

end MetricGerm

end QG.Geometry
