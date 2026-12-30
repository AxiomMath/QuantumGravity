import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingDefectCopies
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels
import QG.Canonical.BlackHoles.EmissionCovariance

/-! Physical insertion of the full late head into its canonical defect bank. -/

noncomputable section

open ContinuousLinearMap MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges
open scoped InnerProductSpace

namespace QG.Scalar.Binding.OccupiedBank

open MovingVacancyGeometry (defectReference lateStrip oldStrip recoilRadius recoilRadius_pos)
open private r_le_pricePower defectReference_lower from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingVacancyGeometry
open private onBall from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingPhysicalLevels
open private preimage_measurable from QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMomentum

variable {b : Radius} {c : Constants} {x : Realized c}
    (p : Body.Calibration b) {Q : ℕ → Op x.H} (H : MovingPhysicalLevels.Heads x Q)

/-- The calibrated defect reference admits the prescribed recoil ball at every dyad. -/
theorem reference_lower (j : ℕ) : r j / 4 ≤ defectReference p j :=
  (div_le_div_of_nonneg_right (r_le_pricePower j) (by norm_num)).trans
    (defectReference_lower p j)

private theorem reference_recoil (j : ℕ) :
    MovingDefectCopies.window (defectReference p) j ×ˢ
      Metric.ball (0 : Space3) (recoilRadius j) ⊆
        vacancyRegion (MovingDefectCopies.window (defectReference p) j) :=
  MovingDefectCopies.atScaleRecoil (defectReference p) j (reference_lower p j)

/-- The isometry on the actual late head and all its multiplicities. -/
def embedding (j : ℕ) : (MovingPhysicalLevels.source H j).E →ₗᵢ[ℂ] x.H.E :=
  MovingDefectCopies.embedding (defectReference p) j (recoilRadius_pos j)
    (reference_recoil p j) (onBall H j)

/-- Project onto the late head before inserting into the defect bank. -/
def reserve (j : ℕ) : Op x.H :=
  (embedding p H j).toContinuousLinearMap.comp (Q j).rangeRestrict

theorem reserve_apply (j : ℕ) (v : x.H.E) :
    reserve p H j v = embedding p H j ⟨Q j v, ⟨v, rfl⟩⟩ :=
  rfl

/-- The initial projection is exactly the original late head. -/
theorem reserveSource (j : ℕ) : (reserve p H j).adjoint * reserve p H j = Q j := by
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro w
  change ⟪w, (reserve p H j).adjoint (reserve p H j v)⟫_ℂ = ⟪w, Q j v⟫_ℂ
  rw [adjoint_inner_right, reserve_apply, reserve_apply, LinearIsometry.inner_map_map]
  change ⟪Q j w, Q j v⟫_ℂ = _
  rw [← adjoint_inner_right, show (Q j).adjoint = Q j from (H.project j).1.star_eq]
  exact congrArg (fun z : Op x.H => ⟪w, z v⟫_ℂ) (H.project j).2

/-- All components read in the exact closed defect slot at the reference price. -/
theorem reads (j : ℕ) (v : x.H.E) :
    (MovingVacancyBanks.bank x (oldStrip p) lateStrip (defectReference p) (.defect j)).reads
      (reserve p H j v) :=
  MovingDefectCopies.reads (defectReference p) j (recoilRadius_pos j) (reference_recoil p j)
    (onBall H j) (oldStrip p) lateStrip ⟨Q j v, ⟨v, rfl⟩⟩

/-- Both physical parities lie above the low-occupation restriction of the binding source. -/
theorem mem_source (j : ℕ) (v : x.H.E) : reserve p H j v ∈ BindingFixedSource.source x :=
  (BindingFixedSource.mem_source_iff x _).mpr fun n hn =>
    (reads p H j v).1 n (by omega) (by omega)

theorem recoil (j : ℕ) (v : x.H.E) :
    RowMomentum.cut x (Metric.ball 0 (recoilRadius j)) (reserve p H j v) = reserve p H j v :=
  MovingDefectCopies.recoil (defectReference p) j (recoilRadius_pos j)
    (reference_recoil p j) (onBall H j) ⟨Q j v, ⟨v, rfl⟩⟩

/-- The same output also belongs to the closed recoil ball at its stated radius. -/
theorem closed_recoil (j : ℕ) (v : x.H.E) :
    RowMomentum.cut x (Metric.closedBall 0 (recoilRadius j)) (reserve p H j v) =
      reserve p H j v := by
  let B := (fun z : Four => (c.length / c.hbar) • z.2) ⁻¹' Metric.ball (0 : Space3) (recoilRadius j)
  let C := (fun z : Four => (c.length / c.hbar) • z.2) ⁻¹'
    Metric.closedBall (0 : Space3) (recoilRadius j)
  have hB : MeasurableSet B := preimage_measurable (c := c) Metric.isOpen_ball.measurableSet
  have hC : MeasurableSet C := preimage_measurable (c := c) Metric.isClosed_closedBall.measurableSet
  have hBC : B ⊆ C := preimage_mono Metric.ball_subset_closedBall
  have hmul : x.F.charge.P C * x.F.charge.P B = x.F.charge.P B := by
    rw [← x.F.charge.inter C B hC hB, inter_eq_right.mpr hBC]
  have hv : x.F.charge.P B (reserve p H j v) = reserve p H j v := recoil p H j v
  change x.F.charge.P C (reserve p H j v) = reserve p H j v
  calc
    _ = (x.F.charge.P C * x.F.charge.P B) (reserve p H j v) := by rw [mul_apply_eq_comp, hv]
    _ = _ := by rw [hmul, hv]

/-- The ambient reserve intertwines the four actual Fock actions. -/
theorem covariance (hQ : ∀ j, QG.Canonical.EmissionCovariance.Data (x := x) (Q j)) (j : ℕ) :
    QG.Canonical.EmissionCovariance.Data (x := x) (reserve p H j) where
  momentum U hU := by
    let W := (fun k : Space3 => (c.hbar / c.length) • k) ⁻¹' U
    have hW : MeasurableSet W :=
      ((measurable_const (a := c.hbar / c.length)).smul measurable_id) hU
    have hw : RowMomentum.cut x W = x.F.charge.P (Prod.snd ⁻¹' U) :=
      BindingFirstCopies.momentum_cut_eq x U
    have hc := BindingPhysicalSource.commute_apply ((hQ j).momentum U hU)
    rw [← hw] at hc ⊢
    apply show reserve p H j * RowMomentum.cut x W =
      RowMomentum.cut x W * reserve p H j from ?_
    apply ContinuousLinearMap.ext
    intro v
    change reserve p H j (RowMomentum.cut x W v) = RowMomentum.cut x W (reserve p H j v)
    rw [reserve_apply, reserve_apply]
    refine Eq.trans ?_ ((MovingDefectCopies.momentum (defectReference p) j (recoilRadius_pos j)
      (reference_recoil p j) (onBall H j) hW ⟨Q j v, ⟨v, rfl⟩⟩).symm)
    exact (congrArg (embedding p H j) (Subtype.ext (hc v)))
  scalar v := by
    rw [reserve_apply, reserve_apply]
    refine Eq.trans ?_ ((MovingDefectCopies.sign (defectReference p) j (recoilRadius_pos j)
      (reference_recoil p j) (onBall H j) ⟨Q j v, ⟨v, rfl⟩⟩).symm)
    exact (congrArg (embedding p H j) (Subtype.ext ((hQ j).scalar v)))
  mate v := by
    rw [reserve_apply, reserve_apply]
    refine Eq.trans ?_ ((MovingDefectCopies.mate (defectReference p) j (recoilRadius_pos j)
      (reference_recoil p j) (onBall H j) ⟨Q j v, ⟨v, rfl⟩⟩).symm)
    exact (congrArg (embedding p H j) (Subtype.ext ((hQ j).mate v)))
  rotation A hA v := by
    rw [reserve_apply, reserve_apply]
    refine Eq.trans ?_ ((MovingDefectCopies.rotation (defectReference p) j (recoilRadius_pos j)
      (reference_recoil p j) (onBall H j) A hA ⟨Q j v, ⟨v, rfl⟩⟩).symm)
    exact (congrArg (embedding p H j) (Subtype.ext ((hQ j).rotation A hA v)))

end QG.Scalar.Binding.OccupiedBank
