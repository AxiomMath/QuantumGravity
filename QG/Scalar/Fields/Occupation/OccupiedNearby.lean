import QG.Scalar.Fields.Occupation.OccupiedAnchorSandwich
import QG.Scalar.Scattering.Delay.FieldPositionClose

/-! The whole-list sixteen-leg position test, compressed through the
original Fourier and physical Fock coordinates on each retained count. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields.OccupiedSandwich

open ScalarModel Boson Recognition Canonical.RadialDelay Scattering

open private fieldPositionPairArgument fieldPositionPairArgument_measurable
  fieldPositionMultiplier fieldPositionMultiplier_ae
  from QG.Scalar.Scattering.Delay.FieldPositionClose
open private positionCoord momentumCoord from QG.Canonical.RadialDelay
open private momentumCoord_ae from QG.Scalar.Scattering.Delay.DelayFockTransfer

variable {c : Constants} {x : Realized c} {n : ℕ}

private def pairs16 (A : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  (A ×ˢ A).filter fun p => p.1 < p.2

private def cluster16 (c : Constants) (g : Bump) (D : ℝ) (A : Finset (Fin n)) (z : Position n) : ℝ :=
  ∏ p ∈ pairs16 A, g.g (fieldPositionPairArgument c D p.1 p.2 z)

/-- Literal product over all sixteen-element subsets of the whole list. -/
def nearby16Weight (c : Constants) (g : Bump) (D : ℝ) (z : Position n) : ℝ :=
  1 - ∏ A ∈ (Finset.univ : Finset (Fin n)).powersetCard 16, (1-cluster16 c g D A z)

private theorem cluster16_bounds (c : Constants) (g : Bump) (D : ℝ)
    (A : Finset (Fin n)) (z : Position n) : cluster16 c g D A z ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun _ _ => (g.bounds _).1),
    Finset.prod_le_one₀ (fun _ _ => (g.bounds _).1) (fun _ _ => (g.bounds _).2)⟩

theorem nearby16Weight_bounds (c : Constants) (g : Bump) (D : ℝ) (z : Position n) :
    nearby16Weight c g D z ∈ Icc (0 : ℝ) 1 := by
  exact ⟨sub_nonneg.mpr (Finset.prod_le_one₀
    (fun A _ => sub_nonneg.mpr (cluster16_bounds c g D A z).2)
    (fun A _ => sub_le_self _ (cluster16_bounds c g D A z).1)),
    sub_le_self _ (Finset.prod_nonneg fun A _ => sub_nonneg.mpr (cluster16_bounds c g D A z).2)⟩

theorem nearby16Weight_measurable (c : Constants) (g : Bump) (D : ℝ) :
    Measurable (nearby16Weight (n := n) c g D) := by
  apply measurable_const.sub
  apply Finset.measurable_prod
  intro A _
  apply measurable_const.sub
  apply Finset.measurable_prod
  intro p _
  exact g.g.continuous.measurable.comp (fieldPositionPairArgument_measurable c D p.1 p.2)

theorem nearby16Weight_lowCount (c : Constants) (g : Bump) (D : ℝ) (z : Position n)
    (hn : n < 16) : nearby16Weight c g D z = 0 := by
  have hempty : (Finset.univ : Finset (Fin n)).powersetCard 16 = ∅ :=
    Finset.powersetCard_eq_empty.mpr (by simpa only [Finset.card_univ, Fintype.card_fin] using hn)
  rw [nearby16Weight, hempty, Finset.prod_empty, sub_self]

private def nearby16Multiplier (c : Constants) (g : Bump) (n : ℕ) (D : ℝ) :
    Lp ℂ 2 (volume : Measure (Position n)) →L[ℂ] Lp ℂ 2 (volume : Measure (Position n)) :=
  fieldPositionMultiplier (nearby16Weight c g D) (nearby16Weight_measurable c g D)
    (nearby16Weight_bounds c g D)

private theorem nearby16Multiplier_inner (c : Constants) (g : Bump) (n : ℕ) (D : ℝ)
    (u v : Lp ℂ 2 (volume : Measure (Position n))) :
    ⟪u, nearby16Multiplier c g n D v⟫_ℂ = ⟪nearby16Multiplier c g n D u, v⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldPositionMultiplier_ae (nearby16Weight_measurable c g D)
    (nearby16Weight_bounds c g D) u, fieldPositionMultiplier_ae (nearby16Weight_measurable c g D)
    (nearby16Weight_bounds c g D) v] with z hu hv
  change ((nearby16Multiplier c g n D u) z) = _ at hu
  change ((nearby16Multiplier c g n D v) z) = _ at hv
  rw [RCLike.inner_apply', RCLike.inner_apply', hu, hv, map_mul, Complex.conj_ofReal]
  ring

/-- Test on a single exact occupation, compressed back to the screened
Fock sector by the same adjoint coordinates as the old pair mask. -/
def nearby16Sector (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) : Op x.H :=
  ∑ σ : Spins n, (delayPositionCoordinate x σ).adjoint.comp
    ((nearby16Multiplier c g n D).comp (delayPositionCoordinate x σ))

theorem nearby16Sector_inner (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) (u v : x.H.E) :
    ⟪u, nearby16Sector x g n D v⟫_ℂ = ∑ σ : Spins n, ∫ z,
      (nearby16Weight c g D z : ℂ) * (conj (delayPositionCoordinate x σ u z) *
        delayPositionCoordinate x σ v z) := by
  simp only [nearby16Sector, sum_apply, inner_sum, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right]
  apply Finset.sum_congr rfl
  intro σ _
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [fieldPositionMultiplier_ae (nearby16Weight_measurable c g D)
    (nearby16Weight_bounds c g D) (delayPositionCoordinate x σ v)] with z hv
  change (nearby16Multiplier c g n D (delayPositionCoordinate x σ v)) z = _ at hv
  rw [RCLike.inner_apply', hv]
  ring

theorem nearby16Sector_selfAdjoint (x : Realized c) (g : Bump) (n : ℕ) (D : ℝ) :
    IsSelfAdjoint (nearby16Sector x g n D) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff']
  apply ContinuousLinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  rw [ContinuousLinearMap.adjoint_inner_right]
  simp only [nearby16Sector, sum_apply, inner_sum, sum_inner, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_congr rfl fun σ _ => (nearby16Multiplier_inner c g n D _ _).symm

/-- Whole-list position test through a given maximum occupation. Its
matrix entries on those sectors use the sixteen-leg product itself. -/
def nearby16 (x : Realized c) (g : Bump) (N : ℕ) (D : ℝ) : Op x.H :=
  ∑ n ∈ Finset.range (N+1), nearby16Sector x g n D

theorem nearby16_selfAdjoint (x : Realized c) (g : Bump) (N : ℕ) (D : ℝ) :
    IsSelfAdjoint (nearby16 x g N D) := by
  unfold IsSelfAdjoint nearby16
  rw [star_sum]
  exact Finset.sum_congr rfl fun n _ => (nearby16Sector_selfAdjoint x g n D).star_eq

theorem nearby16Sector_offCount (x : Realized c) (g : Bump) {N n : ℕ} (hn : N < n)
    (D : ℝ) {v : x.H.E} (hv : finiteCount x N v) : nearby16Sector x g n D v = 0 := by
  have hCoord (σ : Spins n) : momentumCoord x σ v = 0 := by
    apply Lp.ext
    filter_upwards [momentumCoord_ae x σ v, (finiteCount_iff N v).mp hv n hn,
      Lp.coeFn_zero ℂ 2 (volume : Measure (Shell n))] with k hc hzero hz
    rw [hc, hz]
    exact congrFun hzero σ
  have hPos (σ : Spins n) : delayPositionCoordinate x σ v = 0 := by
    simp only [delayPositionCoordinate, positionCoord, ContinuousLinearMap.comp_apply, hCoord, map_zero]
  simp only [nearby16Sector, sum_apply, ContinuousLinearMap.comp_apply, hPos, map_zero,
    Finset.sum_const_zero]

end QG.Scalar.Fields.OccupiedSandwich
