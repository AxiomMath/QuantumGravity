import QG.Canonical.Stations
import QG.Scalar.Fields.Reconstruction.CausalStripRestriction
import QG.Scalar.Laboratory.Dials.ClockFourierBumps

/-! A single station geometry on the common regular family of seed diamonds. -/

noncomputable section
open Set QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Scalar.Fields
open scoped Topology

namespace QG.Scalar.Laboratory

set_option autoImplicit false
set_option maxHeartbeats 1000000

open private norm_axis axis_apply from QG.Scalar.Laboratory.Dials.ClockFourierBumps

private def stationSignedAxis (i : Axis × Bool) : Space3 :=
  (if i.2 then (1 : ℝ) else -1) • axis i.1

private theorem stationSignedAxis_dist {i j : Axis × Bool} (h : i ≠ j) :
    1 ≤ dist (stationSignedAxis i) (stationSignedAxis j) := by
  have hNorm := PiLp.norm_apply_le (stationSignedAxis i - stationSignedAxis j) i.1
  rw [dist_eq_norm]
  refine le_trans ?_ hNorm
  rcases i with ⟨i,s⟩
  rcases j with ⟨j,t⟩
  by_cases hij : i = j
  · subst j
    cases s <;> cases t <;>
      simp_all [stationSignedAxis,PiLp.sub_apply,axis_apply,Real.norm_eq_abs] <;> norm_num
  · cases s <;> cases t <;>
      simp [stationSignedAxis,PiLp.sub_apply,axis_apply,hij]

private def stationDiskIndex : Fin 5 ↪ Axis × Bool :=
  (Fin.castLEEmb (show 5 ≤ Fintype.card (Axis × Bool) by decide)).trans
    (Fintype.equivFin (Axis × Bool)).symm.toEmbedding

/-- Five distinct unit directions with a common angular ball of radius
one quarter. The balls have a positive gap on the same sphere. -/
def stationPrior_disks (i : Fin 5) : QG.ScalarModel.Null.Disk where
  center := stationSignedAxis (stationDiskIndex i)
  unit := by
    unfold stationSignedAxis
    split <;> simp [norm_axis]
  radius := 1/4
  small := by norm_num

theorem stationPrior_disks_separated :
    Pairwise fun i j => Disjoint (closure (stationPrior_disks i).region)
      (closure (stationPrior_disks j).region) := by
  intro i j hij
  have hd := stationSignedAxis_dist (stationDiskIndex.injective.ne hij)
  have hBall {k : Fin 5} : closure (stationPrior_disks k).region ⊆
      Metric.ball (stationSignedAxis (stationDiskIndex k)) (1/3) :=
    Metric.closure_ball_subset_closedBall.trans (Metric.closedBall_subset_ball (by
      change (1/4 : ℝ) < 1/3
      norm_num))
  refine (Metric.ball_disjoint_ball ?_).mono hBall hBall
  linarith

/-- The domain closure stays between the two original tip dates. -/
theorem stationPrior_domain_dates {c : Constants} {x : Realized c}
    {e : QG.Canonical.Background x} {z : Label} {b : ℝ} (D : QG.Canonical.Null.Diamond e b z) :
    closure D.domain ⊆ Prod.fst ⁻¹' Icc D.past D.future := by
  apply closure_minimal _ (isClosed_Icc.preimage continuous_fst)
  rw [D.diamond]
  intro w hw
  obtain ⟨hPast,hFuture⟩ := interior_subset hw
  exact ⟨reaches_time_le hPast,reaches_time_le hFuture⟩

/-- This builds the canonical station prior on one supplied family, using
its original right face inverses and full rank. The open causal collar
and reserved time come from the common slab. A lower bound on the
original affine rim clocks fixes the entire radial band before slots. -/
def stationPrior_of_signedSlab {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
    {χ : Test} {b : ℝ} {H : Harmonics} {center : Param} {r C τ B₀ : ℝ}
    (hr : 0 < r ∧ r < center.1 ∧ r < center.2) (hC : 1 ≤ C) (hτ : 0 < τ) (hB₀ : 0 < B₀)
    (z : Param → Label) (D : ∀ θ, QG.Canonical.Null.Diamond e b (z θ))
    (hSeed : ∀ θ ∈ Metric.closedBall center r, Seed c χ θ (z θ))
    (hSlab : ∀ θ ∈ Metric.closedBall center r, (D θ).slab = Ioo (-τ) τ)
    (hBand : ∀ θ ∈ Metric.closedBall center r, B₀ ≤ (D θ).B)
    (hInverse : ∀ θ ∈ Metric.closedBall center r, QG.Canonical.Null.Inverse H (D θ) true C)
    (hRank : ∀ θ ∈ Metric.closedBall center r,
      let f := fun y => QG.ScalarModel.Stations.faceSlopes (D y).g b
      DifferentiableAt ℝ f θ ∧ (fderiv ℝ f θ).ker = ⊥) : Prior e χ b H where
  center := center
  radius := r
  positive := hr
  C := C
  lower := hC
  z := z
  seed := hSeed
  D := D
  common := by
    let I := Ioo (-τ) τ
    let U : Set Four := I ×ˢ univ
    refine ⟨I,U,isOpen_Ioo,isOpen_Ioo.prod isOpen_univ,?_⟩
    intro θ hθ
    let d := D θ
    have hdSlab : d.slab = I := hSlab θ hθ
    have hTips : Icc d.past d.future ⊆ I := hdSlab ▸ d.regular.2.1
    refine ⟨hTips,hdSlab ▸ Subset.rfl,?_,?_,?_⟩
    · intro w hw
      exact ⟨hTips (stationPrior_domain_dates d hw),mem_univ _⟩
    · refine ⟨fun w hw => hw.1,?_⟩
      intro p hp q hq w hpw hwq
      have h₁ := reaches_time_le hpw
      have h₂ := reaches_time_le hwq
      exact ⟨⟨hp.1.1.trans_le h₁,h₂.trans_lt hq.1.2⟩,mem_univ _⟩
    · intro a ha n _
      exact ⟨hdSlab ▸ (d.upper.oriented a ha).1,mem_univ _⟩
  right := hInverse
  fullRank := hRank
  layer := ⟨B₀/2,B₀/4,by constructor <;> linarith⟩
  interior := by
    intro θ hθ
    refine (closure_minimal Ioo_subset_Icc_self isClosed_Icc).trans ?_
    intro u hu
    change B₀/2 - B₀/4 ≤ u ∧ u ≤ B₀/2 + B₀/4 at hu
    exact ⟨by linarith [hu.1],lt_of_lt_of_le (by linarith [hu.2]) (hBand θ hθ)⟩
  disks := stationPrior_disks
  apart := fun _ _ h => (stationPrior_disks_separated h).mono subset_closure subset_closure
  time := τ/2
  future := by
    refine ⟨half_pos hτ,?_⟩
    intro θ hθ u hu
    rw [hSlab θ hθ]
    exact ⟨(neg_lt_zero.mpr hτ).trans_le hu.1,hu.2.trans_lt (half_lt_self hτ)⟩

end QG.Scalar.Laboratory
