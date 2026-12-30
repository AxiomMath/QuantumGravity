import QG.Scalar.Geometry.Flow.ReadingHessian
import QG.Scalar.Geometry.Flow.JointFlowRegularity

/-! Discharge the finite-plane premise using the smooth solved family. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ContDiff

namespace QG.Scalar.Geometry.EinsteinFlow
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

/-- The canonical order-six second-reading clause on a signed small-data
slab. For fixed entrance size the reading bound holds uniformly over the
whole entrance ball and all dates on the stated closed interval. -/
theorem reading_second_jets (F : EinsteinFlow units) :
    ∃ d > 0, d ≤ F.size ∧ ∃ τ > 0, τ ≤ F.time ∧
    ∀ {δ : ℝ}, δ ∈ Ioc 0 d → ∃ C : Amp → ℝ, (∀ b, 0 ≤ C b) ∧
      ∀ {x : Amp} {t : ℝ}, SmoothEnergy x → xNorm 6 x ≤ δ → |t| ≤ τ / δ →
        ∀ b, Annular b → ∃ L : Bilinear, ‖L‖ ≤ C b ∧
          (∀ v, Amplitude v → SmoothEnergy (toEnergy units v) →
            let f := fun h : ℝ => ell units b (F.flow (ray x v h) t)
            ContDiffAt ℝ 2 f 0 ∧ iteratedDeriv 2 f 0 =
              L (coordinates 6 (toEnergy units v)) (coordinates 6 (toEnergy units v))) ∧
          ∀ n (v : Fin n → Amp), (∀ i, SmoothEnergy (v i)) →
            let f := fun p : Fin n → ℝ => ell units b (F.flow (x + ∑ i, p i • v i) t)
            ContDiffAt ℝ 2 f 0 ∧ ∀ q r : Fin n → ℝ,
              iteratedFDeriv ℝ 2 f 0 ![q, r] =
                L (coordinates 6 (∑ i, q i • v i)) (coordinates 6 (∑ i, r i • v i)) := by
  obtain ⟨D, hD, hDF, σ, hσ, hσF, H⟩ := F.reading_second_of_plane_c2
  obtain ⟨E, hE, _, ν, hν, _, HS⟩ := F.family_smooth
  refine ⟨min D E, lt_min hD hE, (min_le_left _ _).trans hDF,
    min σ ν, lt_min hσ hν, (min_le_left _ _).trans hσF, ?_⟩
  intro δ hδ
  obtain ⟨C, hC, H'⟩ := H ⟨hδ.1, hδ.2.trans (min_le_left _ _)⟩
  refine ⟨C, hC, ?_⟩
  intro x t hx hb ht
  apply H' hx hb (ht.trans (div_le_div_of_nonneg_right (min_le_left _ _) hδ.1.le))
  intro n v hv
  let Z (p : Fin n → ℝ) := x + ∑ i, p i • v i
  have hZ : TangentBuffer.SmoothFamily Z univ := smoothFamily_plane hx hv
  have hZ₀ : xNorm 6 (Z 0) ≤ δ := by simpa [Z] using hb
  obtain ⟨ρ, hρ, _, T, hT, _, _, _, hreg, _⟩ :=
    HS isOpen_univ (mem_univ (0 : Fin n → ℝ)) hZ hZ₀
      ⟨hδ.1, hδ.2.trans (min_le_right _ _)⟩
  have htT : |t| < T := ht.trans_lt
    ((div_le_div_of_nonneg_right (min_le_right _ _) hδ.1.le).trans_lt hT)
  have hcomp : ContDiffOn ℝ ∞ (fun p : Fin n → ℝ => coordinates 0 (F.flow (Z p) t))
      (Metric.ball (0 : Fin n → ℝ) ρ) :=
    (hreg 0).comp (f := fun p => (p,t)) (contDiffOn_id.prodMk contDiffOn_const)
      (fun _ hp => ⟨hp, abs_lt.mp htT⟩)
  exact (hcomp.of_le (by simp)).contDiffAt (Metric.ball_mem_nhds _ hρ)

end QG.Scalar.Geometry.EinsteinFlow
