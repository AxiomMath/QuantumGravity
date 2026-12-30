import QG.Scalar.Scattering.LateTime.Groups.LateGroupOffBand
import QG.Scalar.Scattering.LateTime.Waves.LateManySeries
import QG.Scalar.Scattering.LateTime.Groups.LateTableStep

/-! The infinite insertion series on positive split columns.
The price of the omitted bands is paid in the summable norm
estimate. The cardinality cost enters only in the retained sum. -/

noncomputable section
open Filter Set ContinuousLinearMap
open scoped Topology

namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}
    {d : Data} {ϑ : Cutoff} {B R : ℝ} {m l n N : ℕ}

private theorem late_group_remainder {H : Hilbert} {T : ℕ → Op H}
    (ht : Summable T) (u : H.E) (S : Finset ℕ) {f : ℕ → ℝ} (hf : Summable f)
    (hp : ∀ j, 0 ≤ f j) (h : ∀ j ∉ S, ‖T j u‖ ≤ f j) :
    ‖(∑' j, T j) u - ∑ j ∈ S, T j u‖ ≤ ∑' j, f j := by
  let g (j : ℕ) := if j ∈ S then T j u else 0
  have hg : HasSum g (∑ j ∈ S, T j u) := by
    have he : HasSum g (∑ j ∈ S, g j) := hasSum_sum_of_ne_finset_zero (s:=S) (f:=g) (fun j hj => ite_eq_right hj)
    rwa [show (∑ j ∈ S, g j) = ∑ j ∈ S, T j u from
      Finset.sum_congr rfl (fun _ hj => ite_eq_left hj)] at he
  have ht' : HasSum (fun j => T j u) ((∑' j, T j) u) :=
    (ContinuousLinearMap.apply ℂ H.E u).hasSum ht.hasSum
  have hnorm (j) : ‖T j u - g j‖ ≤ f j := by
    by_cases hj : j ∈ S
    · simpa only [g,ite_eq_left hj,sub_self,norm_zero] using hp j
    simpa only [g,ite_eq_right hj,sub_zero] using h j hj
  have hs := hf.of_nonneg_of_le (fun j => norm_nonneg (T j u - g j)) hnorm
  rw [← (ht'.sub hg).tsum_eq]
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hnorm hf)

/-- The conserving row is tested on one labelled phase. Its image may
contain several partitions, as at the two quartic poles. -/
def LateAngularPass (p : Packets x) (A : CollisionData) (d : Data) (m l n : ℕ) : Prop :=
  ∀ B > (0:ℝ), ∀ H : ∀ k, LateLift p (block d A c k (2+m) (2+l)) B n,
    Summable (fun k => (H k).price) → ∀ i j,
    LatePass (lateGroupModes c m n) (LateGroupSum c l n) (fun k => (H k).angular i j)

set_option maxHeartbeats 670000 in
private theorem late_group_active_series (T : LateTable p A ϑ d N B R)
    (hB : 0 < B) (hm : 2+m+n ≤ N) (hl : 2+l+n ≤ N)
    (hang : LateAngularPass p A d m l n) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ᶠ η in 𝓝[>] (0:ℝ), ∃ S : Finset ℕ, (S.card : ℝ) ≤ C/η^100 ∧
      ∀ j ∉ S, LateInactive (block d A c j (2+m) (2+l)) B (Real.exp (-1)*η^24)) :
    LateManyAction x N N (∑' j, (T.lift m l n j).active ϑ (width d j) N) := by
  let H := T.lift m l n
  have hs := T.summable m l n
  have hp := LateLift.active_pass H ϑ (width d) (width_bounds d) hB hm hl (hang B hB H hs)
  apply late_many_series hp
  let E := min (B/2) (c.mass * Real.exp (-(((2+m+n : ℕ) : ℝ)^2)))
  have hE : E < B := (min_le_left _ _).trans_lt (half_lt_self hB)
  have he : 0 < E := lt_min (half_pos hB) (mul_pos (planck_pos c) (Real.exp_pos _))
  obtain ⟨K,hK,hcost⟩ := late_group_off_band x ϑ m l n
  let P := ∑' j, (H j).price
  have hP : 0 ≤ P := tsum_nonneg fun j => (H j).nonneg
  refine ⟨E,he,C+P*K,by positivity,100,?_⟩
  filter_upwards [h,hcost,Ioc_mem_nhdsGT one_pos] with η hη hsmall hpos
  obtain ⟨S,hS,hin⟩ := hη
  refine ⟨S,hS.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right
    (mul_nonneg hP hK)) (pow_nonneg hpos.1.le _)),?_⟩
  intro t D L u hD hL hu
  have hmay (j : ℕ) (hj : j ∉ S) :
      ‖(H j).active ϑ (width d j) N u‖ ≤ (H j).price * (K*D*η) :=
    hsmall hD hL hE (min_le_right _ _) hm hu (width_bounds d j) (hin j hj) (H j)
  refine (late_group_remainder (T.active_series m l n N).1 u S
    (hs.mul_right (K*D*η)) (fun j => mul_nonneg (H j).nonneg (by positivity [hpos.1])) hmay).trans ?_
  rw [tsum_mul_right]
  change P*(K*D*η) ≤ _
  rw [← mul_assoc,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hD) hpos.1.le

/-- Both radial orders of the full small-gate insertion at the same
finite occupation window as the input. -/
theorem late_group_insertion (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data)
    (ha : A.ratio = ratio) (hr : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A)
    (hang : ∀ m l n, LateAngularPass p A d m l n) (N : ℕ) :
    ∀ᶠ B in 𝓝[>] (0:ℝ), ∀ G : LowerClockGatedOperator p A ϑ d B,
      LateManyAction x N N (lateCompression G N) := by
  obtain ⟨_,_,_,ht⟩ := late_table p A ϑ d ha hr hrows N
  obtain ⟨e,he,C,hC,hS⟩ := late_group_inactive A c d
  filter_upwards [ht,Ioc_mem_nhdsGT he] with B hT hB G
  obtain ⟨T⟩ := hT
  rw [late_band_expansion ϑ N T.lift (fun m l n => (T.active_series m l n N).1)
    (lateCompression G N) (lateCompression_bands G N)]
  apply LateManyAction.sum
  rintro ⟨m,l,n⟩ hz
  obtain ⟨hm,hl⟩ := mem_lateIndices.mp hz
  refine late_group_active_series T hB.1 hm hl (hang m l n) hC ?_
  filter_upwards [hS] with η h
  obtain ⟨S,hcard,hin⟩ := h
  exact ⟨S,hcard,hin hB.2⟩

end QG.Scalar.Scattering
