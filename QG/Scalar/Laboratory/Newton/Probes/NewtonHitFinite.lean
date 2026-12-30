import QG.Scalar.Laboratory.Newton.Probes.NewtonHitArc
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitRepresentation

/-! From the low-total-output bound on a compact family of squares
to finitely many high selected-occupation tests with spectator identity. -/

noncomputable section

open Set Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- More than k legs in a finite orthonormal list in the given band. -/
def NewtonHitSelected (V : Set Space3) (k : ℕ) (R : Op completedHilbert) : Prop :=
  ∃ (d : ℕ) (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0),
    (∀ i, ∀ᵐ k ∂volume, k ∉ V → e i k = 0) ∧
    R = 1 - newton_hit_occupation_cut completedSectors e he ho k

theorem NewtonHitSelected.project {V : Set Space3} {k : ℕ} {R : Op completedHilbert}
    (hR : NewtonHitSelected V k R) : IsStarProjection R := by
  obtain ⟨_,e,he,ho,_,rfl⟩ := hR
  exact newton_hit_occupation_complement_star e he ho k

theorem NewtonHitSelected.mono {V W : Set Space3} {k : ℕ} {R : Op completedHilbert}
    (hR : NewtonHitSelected V k R) (h : V ⊆ W) : NewtonHitSelected W k R := by
  obtain ⟨d,e,he,ho,hs,hR⟩ := hR
  exact ⟨d,e,he,ho,fun i => (hs i).mono fun _ hk hp => hk (fun hv => hp (h hv)),hR⟩

private theorem hit_high_close {V : Set Space3} {n k : ℕ} (hn : k ≤ n)
    {X : Op completedHilbert} (hX : X ∈ newtonHitSpace V n) {ε : ℝ} (hε : 0 < ε) :
    ∃ R, NewtonHitSelected V k R ∧
      ‖(1-R) * X‖ ≤ ‖newtonHitQ k * X‖ + 2*ε := by
  obtain ⟨B,hB,hXB⟩ := Metric.mem_closure_iff.mp
    (show X ∈ closure (newtonHitForms V n : Set (Op completedHilbert)) from hX) ε hε
  obtain ⟨d,e,he,ho,hV,_,h⟩ := newton_hit_forms_representation hB
  let R := 1 - newton_hit_occupation_cut completedSectors e he ho k
  have hR : NewtonHitSelected V k R := ⟨d,e,he,ho,hV,rfl⟩
  refine ⟨R,hR,?_⟩
  have hBound : ‖(1-R) * B‖ ≤ ‖newtonHitQ k * B‖ := by
    rw [show 1-R = _ from sub_sub_cancel (1:Op completedHilbert)
      (newton_hit_occupation_cut completedSectors e he ho k)]
    exact h k hn
  have close (T : Op completedHilbert) (hT : ‖T‖ ≤ 1) : |‖T * X‖ - ‖T * B‖| ≤ ε := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans
      ((dist_eq_norm _ _).symm.le.trans hXB.le))
  linarith only [hBound,(abs_le.mp (close (1-R) hR.project.one_sub.norm_le)).2,
    (abs_le.mp (close (newtonHitQ k) (newtonHitQ_le k))).1]

/-- The frame may depend on the operator, before testing any column.
Only a finite set of frames is needed at this square and tolerance. -/
theorem newton_hit_finite {V : Set Space3} {n k : ℕ} (hn : k ≤ n)
    {K : Set (Op completedHilbert)} (hK : IsCompact K)
    (hSpace : ∀ X ∈ K, X ∈ newtonHitSpace V n) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : Set (Op completedHilbert), S.Finite ∧ (∀ R ∈ S, NewtonHitSelected V k R) ∧
      ∀ X ∈ K, ∃ R ∈ S, ‖(1-R)*X‖ ≤ ‖newtonHitQ k * X‖ + ε := by
  have hδ : 0 < ε / 4 := by positivity
  obtain ⟨C,hSub,hFin,hCover⟩ := hK.finite_cover_balls hδ
  have h (Y : C) := hit_high_close hn (hSpace _ (hSub Y.property)) hδ
  choose R hR hClose using h
  let : Finite C := hFin.to_subtype
  refine ⟨range R,finite_range _,?_,?_⟩
  · rintro _ ⟨Y,rfl⟩
    exact hR Y
  intro X hX
  obtain ⟨Z,hZ,hXZ⟩ := mem_iUnion₂.mp (hCover hX)
  let Y : C := ⟨Z,hZ⟩
  refine ⟨R Y,mem_range_self _,?_⟩
  have close (T : Op completedHilbert) (hT : ‖T‖ ≤ 1) :
      |‖T * X‖ - ‖T * Y.val‖| ≤ ε / 4 := by
    refine (abs_norm_sub_norm_le _ _).trans ?_
    rw [← mul_sub]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hT).trans
      ((dist_eq_norm _ _).symm.le.trans (Metric.mem_ball.mp hXZ).le))
  linarith only [hClose Y,(abs_le.mp (close (1-R Y) (hR Y).project.one_sub.norm_le)).2,
    (abs_le.mp (close (newtonHitQ k) (newtonHitQ_le k))).1]

end QG.Scalar.Laboratory
