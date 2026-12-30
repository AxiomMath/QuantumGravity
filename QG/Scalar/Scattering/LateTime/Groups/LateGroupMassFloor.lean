import QG.Scalar.Scattering.LateTime.Groups.LateGroupSum
import QG.Scalar.Scattering.LateTime.Groups.LateGroupTrim
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSupport
import QG.Scalar.Scattering.LateTime.Groups.LateGroupSpin

/-! An active mass floor in the Cartesian measure. The trim is before
the first radial or angular operator and is independent of the band. -/

noncomputable section
open Filter Set MeasureTheory
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass

open private LowerClockCartesianL2 from QG.Scalar.Scattering.LowerClock.LowerClockAppliedForm
open private lowerClock_cartesianMeasure from QG.Scalar.Scattering.LowerClock.LowerClockCartesianReturn

variable {c : Constants} {m n : ℕ} {δ : ℝ} {u : LowerClockCartesianL2 m n}

def LateGroupMassFloor (c : Constants) (δ : ℝ) (u : LowerClockCartesianL2 m n) : Prop :=
  ∀ᵐ k ∂lowerClock_cartesianMeasure m n, u k ≠ 0 →
    δ ≤ invariantMass (total (c.hbar • k.2))

theorem LateGroupMassFloor.zero (c : Constants) (δ : ℝ) :
    LateGroupMassFloor c δ (0 : LowerClockCartesianL2 m n) := by
  filter_upwards [Lp.coeFn_zero ℂ 2 (lowerClock_cartesianMeasure m n)] with k hk hne
  exact (hne hk).elim

theorem LateGroupMassFloor.mono (hu : LateGroupMassFloor c δ u) {ε : ℝ} (he : ε ≤ δ) :
    LateGroupMassFloor c ε u := Filter.Eventually.mono hu fun _ h hne => he.trans (h hne)

theorem LateGroupMassFloor.sum {ι : Type} [Fintype ι] (v : ι → LowerClockCartesianL2 m n)
    (h : ∀ i, LateGroupMassFloor c δ (v i)) : LateGroupMassFloor c δ (∑ i, v i) := by
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ v,ae_all_iff.mpr h] with k hsum hk hn
  rw [hsum] at hn
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  exact hk i hi

theorem LateGroupMassFloor.spin (hu : LateGroupMassFloor c δ u)
    (out : Bool) (i j : Spins (2+m)) : LateGroupMassFloor c δ (lateGroupSpin c out m n i j u) := by
  filter_upwards [hu,lateGroupSpin_ae c out m n i j u] with k hk he hn
  rw [he] at hn
  exact hk (right_ne_zero_of_mul hn)

theorem LateGroupMassFloor.scalar (hu : LateGroupMassFloor c δ u)
    (ϑ : Cutoff) {w : ℝ} (hw : WidthValid (some w)) :
    LateGroupMassFloor c (Real.exp (-1)*δ) (lateGroupScalar c ϑ w m n u) :=
  late_group_scalar_support c ϑ hw u hu

theorem late_group_floor_trim (c : Constants) (m n : ℕ) :
    ∃ C ≥ (0:ℝ), ∀ᶠ η in 𝓝[>] (0:ℝ), ∀ {t E D L : ℝ} {u : LowerClockCartesianL2 m n},
    0 ≤ D → 0 ≤ L → LateGroupSum c m n t E D L u →
    ∃ v, ‖u-v‖ ≤ C*D*η ∧ LateGroupMassFloor c (η^24) v := by
  let I := SignedPhasePartition (2+m+n)
  obtain ⟨r,hr⟩ := late_group_trim c m n
  refine ⟨Fintype.card I,Nat.cast_nonneg _,?_⟩
  filter_upwards [hr,Ioc_mem_nhdsGT one_pos,Ioc_mem_nhdsGT c.quantum]
    with η htrim he hℏ t E D L u hD hL hu
  obtain ⟨z,hz,hm⟩ := hu.decompose hL
  have hδ : η^8 ≤ η := pow_le_of_le_one he.1.le he.2 (by decide)
  have h (π : I) : ∃ v, ‖z π-v‖ ≤ D*η ∧ LateGroupMassFloor c (η^24) v := by
    rcases hm π with hzero | ⟨σ,hσ,f,hf,hf'⟩
    · refine ⟨0,?_,LateGroupMassFloor.zero _ _⟩
      rw [hzero,sub_zero,norm_zero]
      exact mul_nonneg hD he.1.le
    obtain ⟨v,g,hv,hg,hgood,hv'⟩ := htrim hD hL hσ hf hf'
    refine ⟨v,hv,?_⟩
    change ∀ᵐ k ∂(volume : Measure (Shell n)).prod volume,
      v k ≠ 0 → η^24 ≤ invariantMass (total (c.hbar • k.2))
    filter_upwards [hv'] with k hk hn
    rw [hk] at hn
    have hne : g k ≠ 0 := right_ne_zero_of_mul hn
    have hreg := late_group_margin (hgood k hne).1 ⟨pow_pos he.1 _,hδ.trans he.2⟩
      (hδ.trans hℏ.2) (hg.support k hne).2
    rw [show 24 = 8*3 by decide,pow_mul]
    exact hreg.mass
  choose v hv hv' using h
  refine ⟨∑ π, v π,?_,LateGroupMassFloor.sum v hv'⟩
  rw [hz,← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun π _ => hv π).trans_eq ?_)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_assoc]

end QG.Scalar.Scattering
