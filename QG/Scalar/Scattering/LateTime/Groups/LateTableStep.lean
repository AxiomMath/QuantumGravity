import QG.Scalar.Scattering.LateTime.Groups.LateTable
import QG.Scalar.Scattering.LateTime.Waves.LateInsertTaylor

/-! Reindex every physical insertion step on the same finite set of triples.
Only the occupancy gate depends on the chronological step. -/

noncomputable section
open ContinuousLinearMap
namespace QG.Scalar.Scattering.LateTable
open ScalarModel Canonical LogMass ActiveBands

open private delayFreeConjugate_bound from QG.Scalar.Scattering.Delay.DelayGeneratorSandwich

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData} {ϑ : Cutoff}
    {d : Data} {L : ℕ} {B R : ℝ} (T : LateTable p A ϑ d L B R)

def step (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) : Op x.H :=
  if z.val ∈ lateIndices N then
    delayFreeConjugate x (∑' j, (T.lift z.val.1 z.val.2.1 z.val.2.2 j).active ϑ (width d j) N) t
  else 0

theorem active_series (m l n N : ℕ) :
    let X := fun j => (T.lift m l n j).active ϑ (width d j) N
    Summable X ∧ ((m,l,n) ∈ lateIndices L → ‖∑' j, X j‖ ≤ R * B^(lateExcess (m,l,n)+2)) :=
  T.series m l n _ fun j => (T.lift m l n j).active_norm ϑ (width_bounds d j) N

theorem step_norm (hB : 0 < B) (hR : 0 ≤ R) (N : ℕ) (t : ℝ) (z : ↥(lateIndices L)) :
    ‖T.step N t z‖ ≤ R * B^(lateExcess z.val + 2) := by
  unfold step
  split
  · exact (opNorm_le_bound _ (norm_nonneg _) (delayFreeConjugate_bound x _ _)).trans
      ((T.active_series z.val.1 z.val.2.1 z.val.2.2 N).2 z.property)
  · rw [norm_zero]
    positivity

theorem sum_step (G : LowerClockGatedOperator p A ϑ d B) (N : ℕ) (hN : N ≤ L) (t : ℝ) :
    delayFreeConjugate x (lateCompression G N) t = ∑ z, T.step N t z := by
  let f (z : ℕ × ℕ × ℕ) := ∑' j, (T.lift z.1 z.2.1 z.2.2 j).active ϑ (width d j) N
  have he := late_band_expansion ϑ N T.lift (fun m l n => (T.active_series m l n N).1)
    (lateCompression G N) (lateCompression_bands G N)
  have hfilter : (lateIndices L).filter (fun z => z ∈ lateIndices N) = lateIndices N := by
    ext z
    simp only [Finset.mem_filter, mem_lateIndices]
    omega
  let g (z : ℕ × ℕ × ℕ) := if z ∈ lateIndices N then delayFreeConjugate x (f z) t else 0
  have hs : (∑ z, T.step N t z) = ∑ z ∈ lateIndices N, delayFreeConjugate x (f z) t := by
    calc
      _ = ∑ z ∈ lateIndices L, g z := (Finset.sum_subtype _ (fun _ => Iff.rfl) g).symm
      _ = _ := by unfold g; rw [← Finset.sum_filter,hfilter]
  rw [he,hs]
  change delayFreeConjugate x (∑ z ∈ lateIndices N, f z) t = _
  simp only [delayFreeConjugate, Finset.mul_sum, Finset.sum_mul]

/-- Use one finite alphabet for all orders up to k at either date. -/
theorem product (G : LowerClockGatedOperator p A ϑ d B) (N k : ℕ)
    (hL : N+k*(k+2) ≤ L) (t : ℝ) (i : ℕ) (hi : i ≤ k) :
    lateProduct G N k t i = orderedEndProduct id
      (fun j : Fin i => ∑ z, T.step (N+(j.val+1)*(k+2)) t z) := by
  unfold lateProduct
  congr 1
  funext j
  exact T.sum_step G _ (le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right (k+2)
    (show j.val+1 ≤ k by omega)) N) hL) t

end QG.Scalar.Scattering.LateTable
