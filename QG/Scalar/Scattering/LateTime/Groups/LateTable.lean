import QG.Scalar.Scattering.LateTime.Groups.LateBandIndex
import QG.Scalar.Scattering.LateTime.Groups.LateSharpLift
import QG.Scalar.Scattering.LateTime.Groups.LateLiftPrice

/-! Choose the angular estimates once at the largest occupation cutoff.
The power and logarithm losses are independent of packet supports and dates. -/

noncomputable section
open Filter Set
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical LogMass ActiveBands

variable {c : Constants} {x : Realized c}

def lateExcess (z : ℕ × ℕ × ℕ) : ℕ := z.1 + z.2.1

private def latePriceFactor (ϑ : Cutoff) (m l n : ℕ) :=
  lateSpinCost (2+m) (2+l) n * (occupationRadialBound ϑ / 2)

private theorem latePriceFactor_nonneg (ϑ : Cutoff) (m l n : ℕ) :
    0 ≤ latePriceFactor ϑ m l n := by
  have := occupationRadialBound_nonneg ϑ
  unfold latePriceFactor lateSpinCost
  positivity

/-- The same lift is used at all steps of both Taylor polynomials.
Outside the finite set only summability is needed for reindexing. -/
structure LateTable (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data)
    (L : ℕ) (B R : ℝ) where
  lift : ∀ m l n j, LateLift p (block d A c j (2+m) (2+l)) B n
  summable : ∀ m l n, Summable (fun j => (lift m l n j).price)
  bound : ∀ z ∈ lateIndices L, latePriceFactor ϑ z.1 z.2.1 z.2.2 *
    (∑' j, (lift z.1 z.2.1 z.2.2 j).price) ≤ R * B^(lateExcess z + 2)

set_option maxHeartbeats 600000 in
theorem late_table (p : Packets x) (A : CollisionData) (ϑ : Cutoff) (d : Data)
    (hA : A.ratio = ratio) (hS : A.Rs ≤ 1/2) (hrows : LowerOrdinaryRows p A) (L : ℕ) :
    ∃ C ≥ (0 : ℝ), ∃ q : ℕ, ∀ᶠ B in 𝓝[>] (0 : ℝ),
      Nonempty (LateTable p A ϑ d L B (C * (1+|Real.log B|)^q)) := by
  obtain ⟨E,hE,hoff⟩ := late_lifts p A d hA hS hrows
  choose D hD b hprice using fun z : ℕ × ℕ × ℕ =>
    late_sharp_sum p d A hA hS z.1 z.2.1 z.2.2
  let F (z : ℕ × ℕ × ℕ) := latePriceFactor ϑ z.1 z.2.1 z.2.2 * D z
  have hF (z) : 0 ≤ F z := mul_nonneg (latePriceFactor_nonneg _ _ _ _) (hD z)
  let C := ∑ z ∈ lateIndices L, F z
  let q := (lateIndices L).sup b
  refine ⟨C,Finset.sum_nonneg (fun z _ => hF z),q,?_⟩
  filter_upwards [Ioo_mem_nhdsGT hE,(eventually_all_finset (lateIndices L)).mpr
    (fun z _ => hprice z)] with B hB hon
  have h (m l n : ℕ) :
      ∃ H : ∀ j, LateLift p (block d A c j (2+m) (2+l)) B n,
        Summable (fun j => (H j).price) ∧ ((m,l,n) ∈ lateIndices L →
          latePriceFactor ϑ m l n * (∑' j, (H j).price) ≤
            C * (1+|Real.log B|)^q * B^(lateExcess (m,l,n)+2)) := by
    let z := (m,l,n)
    by_cases hz : z ∈ lateIndices L
    · obtain ⟨H,hs,hp⟩ := hon z hz
      refine ⟨H,hs,fun _ => ?_⟩
      have hC : F z ≤ C := Finset.single_le_sum (fun i _ => hF i) hz
      have hq : b z ≤ q := Finset.le_sup hz
      have he : lateExcess (m,l,n)+2 = 2+m+l := by unfold lateExcess; dsimp; omega
      rw [he]
      calc
        _ ≤ latePriceFactor ϑ m l n * (D z * (B^(2+m+l) * (1+|Real.log B|)^(b z))) :=
          mul_le_mul_of_nonneg_left hp (latePriceFactor_nonneg _ _ _ _)
        _ = F z * (1+|Real.log B|)^(b z) * B^(2+m+l) := by dsimp only [F,z]; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul hC
          (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) hq)
          (by positivity) ((hF z).trans hC)) (pow_nonneg hB.1.le _)
    · obtain ⟨H,hs⟩ := hoff B ⟨hB.1,hB.2.le⟩ m l n
      exact ⟨H,hs,fun hz' => (hz hz').elim⟩
  choose H hs hb using h
  exact ⟨⟨H,hs,fun z hz => hb z.1 z.2.1 z.2.2 hz⟩⟩

private theorem late_norm_series {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    (X : ℕ → E) {f : ℕ → ℝ} (hf : Summable f) (C : ℝ) (h : ∀ j, ‖X j‖ ≤ C * f j) :
    Summable X ∧ ‖∑' j, X j‖ ≤ C * (∑' j, f j) := by
  have hs : Summable (fun j => C * f j) := hf.mul_left C
  have hx : Summable (fun j => ‖X j‖) := hs.of_nonneg_of_le (fun j => norm_nonneg (X j)) h
  refine ⟨Summable.of_norm_bounded hs h, (norm_tsum_le_tsum_norm hx).trans ?_⟩
  rw [← tsum_mul_left]
  exact hx.tsum_le_tsum h hs

namespace LateTable
variable {p : Packets x} {A : CollisionData} {ϑ : Cutoff} {d : Data} {L : ℕ} {B R : ℝ}
    (T : LateTable p A ϑ d L B R)

set_option maxHeartbeats 500000 in
/-- Both radial orders are estimated by this same summation. -/
theorem series (m l n : ℕ) (X : ℕ → Op x.H)
    (h : ∀ j, ‖X j‖ ≤ lateSpinCost (2+m) (2+l) n * (T.lift m l n j).price *
      (occupationRadialBound ϑ / 2)) :
    Summable X ∧ ((m,l,n) ∈ lateIndices L → ‖∑' j, X j‖ ≤ R * B^(lateExcess (m,l,n)+2)) := by
  have h' (j : ℕ) : ‖X j‖ ≤ latePriceFactor ϑ m l n * (T.lift m l n j).price :=
    (h j).trans_eq (by unfold latePriceFactor; ring)
  have hx := late_norm_series X (T.summable m l n) (latePriceFactor ϑ m l n) h'
  exact ⟨hx.1,fun hz => hx.2.trans (T.bound (m,l,n) hz)⟩

end LateTable
end QG.Scalar.Scattering
