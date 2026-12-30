import QG.Scalar.Measurements.Survey.Apparatus.PilotSixArmAllowance

/-! A compact smooth signed train and its physical offset profile.
The order in the book and in probeShape is C-infinity. In the locked
calculus library the top element of ℕ∞ω instead requires analyticity. -/

noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace QG.Scalar.Measurements.Stations

open ScalarModel Canonical.Stations QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false

/-- The positive unit pieces of the rim pulse, with the smoothness used
by the switch and the moment conditions of III. -/
structure StationRimTrain (h₀ : ℝ → ℝ) where
  size : ℕ
  bump : Fin size → ℝ → ℝ
  weight : Fin size → ℝ
  smooth : ∀ j, ContDiff ℝ ∞ (bump j)
  nonneg : ∀ j t, 0 ≤ bump j t
  integral_eq_one : ∀ j, (∫ t in (0 : ℝ)..1, bump j t) = 1
  support_subset : ∀ j, tsupport (bump j) ⊆ Ioo 0 1
  disjoint_support : Pairwise (fun j k => Disjoint (tsupport (bump j)) (tsupport (bump k)))
  pulse_eq : h₀ = fun t => ∑ j, weight j * bump j t

namespace StationRimTrain

variable {h₀ : ℝ → ℝ} (train : StationRimTrain h₀)

def offsetProfile (k : ℝ) : ℝ → ℝ := fun t => k * ∑ j, train.bump j t

theorem offsetProfile_smooth (k : ℝ) : ContDiff ℝ 1 (train.offsetProfile k) :=
  contDiff_const.mul (ContDiff.sum fun j _ => (train.smooth j).of_le (by simp))

theorem offsetProfile_support (k : ℝ) : tsupport (train.offsetProfile k) ⊆ Ioo 0 1 := by
  have hSubset : Function.support (train.offsetProfile k) ⊆ ⋃ j, tsupport (train.bump j) := by
    intro t ht
    by_contra hu
    have hz (j : Fin train.size) : train.bump j t = 0 :=
      image_eq_zero_of_notMem_tsupport (fun hj => hu (mem_iUnion.mpr ⟨j,hj⟩))
    exact ht (by simp [offsetProfile,hz])
  exact (closure_minimal hSubset (isClosed_iUnion_of_finite fun _ => isClosed_closure)).trans
    (iUnion_subset fun j => train.support_subset j)

theorem dominates {B k : ℝ} (hB : 0 ≤ B) (hk : ∀ j, B * |train.weight j| ≤ k) (u : ℝ) :
    |h₀ u| * B ≤ train.offsetProfile k u := by
  rw [congrFun train.pulse_eq u, offsetProfile, Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hB).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (train.nonneg _ _),mul_comm _ B,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hk j) (train.nonneg j u)

end StationRimTrain

variable {c : Constants} {x : Realized c} {w : Field x} {L : ℝ} {h₀ : ℝ → ℝ}

def stationRimOffset (a : Arm w L) (train : StationRimTrain h₀) (k : ℝ) : Prop :=
  let τ := a.stop - a.start
  a.offset = fun t => (c.hbar / L * ((a.P : ℝ) / τ)) *
    train.offsetProfile k ((t / L - a.start) / τ)

/-- The installed scalar offset gives the precise rescaling used in the
occupied price bound. -/
theorem stationRimOffset.toProfile (hL : 0 < L) {a : Arm w L}
    {train : StationRimTrain h₀} {k : ℝ} (h : stationRimOffset a train k) :
    RimOffsetProfile a (train.offsetProfile k) := by
  refine ⟨train.offsetProfile_smooth k, train.offsetProfile_support k, ?_⟩
  rw [show a.offset = _ from h]
  funext t
  have hτ := (sub_pos.mpr a.forward).ne'
  have he : (t / L - a.start) / (a.stop - a.start) =
      (t - L * a.start) / (L * (a.stop - a.start)) := by field_simp
  rw [he]
  ring

end QG.Scalar.Measurements.Stations
