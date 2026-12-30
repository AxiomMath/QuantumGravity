import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeGrid
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDilation
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMirror

/-! The two real constituents of each time-orthogonal signed packet
fit inside the same quantitatively sized physical lattice cell. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Shape41 Order)
open QG.Canonical.PolygonView

namespace QG.Scalar.Microscopic.PhysicalShapeGrid.Grid

open PackedShapeDigits (Packet)
open private direction norm_direction
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PackedShapeDigits

variable {ι : Type*} {U : Set Shape41} {ρ : ℝ} (G : Grid U ρ ι)

private def innerCenter (i : ι) (b : Bool) : Shape41 :=
  G.center i + (if b then ρ / 2 else -(ρ / 2)) • direction

private theorem innerCenter_dist (i : ι) (b : Bool) : dist (G.innerCenter i b) (G.center i) = ρ / 2 := by
  rw [dist_eq_norm, innerCenter, add_sub_cancel_left, norm_smul, norm_direction, mul_one, Real.norm_eq_abs]
  cases b <;> simp [abs_of_pos (half_pos G.radius_pos)]

private theorem innerBalls_subset (i : ι) (b : Bool) :
    Metric.closedBall (G.innerCenter i b) (ρ / 4) ⊆ Metric.closedBall (G.center i) ρ := by
  intro y hy
  rw [Metric.mem_closedBall] at hy ⊢
  have ht := dist_triangle y (G.innerCenter i b) (G.center i)
  rw [G.innerCenter_dist i b] at ht
  linarith [G.radius_pos]

private theorem innerCenter_separation (i : ι) : dist (G.innerCenter i false) (G.innerCenter i true) = ρ := by
  rw [dist_eq_norm]
  simp only [innerCenter, Bool.false_eq_true, ite_false, ite_true, add_sub_add_left_eq_sub, ← sub_smul,
    norm_smul, norm_direction, mul_one, Real.norm_eq_abs]
  rw [show -(ρ / 2) - ρ / 2 = -ρ by ring, abs_neg, abs_of_pos G.radius_pos]

/-- The two normalized real waves of a signed column. Each has its
own closed ball of radius `ρ/4` within the allocated cell. -/
def realPair (i : ι) (b : Bool) : Packet ℝ U :=
  (PhysicalShapeDilation.packet (G.innerCenter i b) (ρ / 4) (by linarith [G.radius_pos])).mono
    ((G.innerBalls_subset i b).trans (G.inside i))

theorem realPair_support (i : ι) (b : Bool) :
    tsupport (G.realPair i b).wave ⊆ Metric.closedBall (G.center i) ρ :=
  (PhysicalShapeDilation.packet (G.innerCenter i b) (ρ / 4) (by linarith [G.radius_pos])).supported.trans
    (G.innerBalls_subset i b)

/-- The real components have a centre-independent derivative cost on
Lebesgue shape measure. -/
theorem realPair_derivative_L2 (i : ι) (b : Bool) (k : ℕ) :
    Real.sqrt (∫ y, ‖iteratedFDeriv ℝ k (G.realPair i b).wave y‖ ^ 2) =
      PhysicalShapeDilation.derivativeCost k * (ρ / 4)⁻¹ ^ k :=
  PhysicalShapeDilation.derivative_L2 _ (by linarith [G.radius_pos]) k

private theorem realPair_small_support (i : ι) (b : Bool) :
    tsupport (G.realPair i b).wave ⊆ Metric.closedBall (G.innerCenter i b) (ρ / 4) :=
  (PhysicalShapeDilation.packet (G.innerCenter i b) (ρ / 4) (by linarith [G.radius_pos])).supported

theorem realPair_disjoint : Pairwise (fun a b : ι × Bool =>
    Disjoint (tsupport (G.realPair a.1 a.2).wave) (tsupport (G.realPair b.1 b.2).wave)) := by
  rintro ⟨i, e⟩ ⟨j, f⟩ hn
  by_cases h : i = j
  · subst j
    have hne : e ≠ f := fun he => hn (by simp only [he])
    suffices hpair : Disjoint (tsupport (G.realPair i false).wave)
        (tsupport (G.realPair i true).wave) by
      cases e <;> cases f <;> simp_all [hpair.symm]
    apply disjoint_left.mpr
    intro y hy hz
    have ht := dist_triangle_left (G.innerCenter i false) (G.innerCenter i true) y
    rw [G.innerCenter_separation i] at ht
    linarith [Metric.mem_closedBall.mp (G.realPair_small_support i false hy),
      Metric.mem_closedBall.mp (G.realPair_small_support i true hz), G.radius_pos]
  · exact (G.disjoint_closedBalls h).mono (G.realPair_support i e) (G.realPair_support j f)

/-- The canonical signed packet family uses the same cell on the
positive patch and its reflected cell on the negative patch. -/
def signedPackets {s : IdleLaw.Setting} {μ : MeasureTheory.Measure Mat3} {shape : Shape41 → Order}
    (A : Chart s μ shape) (hU : U ⊆ A.patch) (hNeg : ∀ y ∈ U, A.mirror y = -y)
    (hρ : ρ < r s.1 ^ (-1 / 2 : ℝ)) : PackedShapeDigits.SignedPackets A ι U := by
  let b (i : ι × Bool) := G.realPair i.1 i.2
  refine PackedShapeDigits.signedPacketsOfReal A hU b G.realPair_disjoint ?_ ?_
  · intro i
    exact ⟨G.center i, (union_subset (G.realPair_support i false)
      (G.realPair_support i true)).trans (Metric.closedBall_subset_ball hρ)⟩
  · intro i
    refine ⟨-G.center i, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    have hball := union_subset (G.realPair_support i false) (G.realPair_support i true) hy
    rw [hNeg y (G.inside i hball), Metric.mem_ball, dist_neg_neg]
    exact (Metric.mem_closedBall.mp hball).trans_lt hρ

end QG.Scalar.Microscopic.PhysicalShapeGrid.Grid
