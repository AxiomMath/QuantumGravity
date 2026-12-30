import QG.Scalar.Integration.Splitting.RegisteredCountTransport
import QG.Scalar.Integration.Splitting.RegisteredGroups
import QG.Scalar.Scattering.Delay.DelayQuarticFree

/-! Transport the group action through a bounded extension of compatible
finite-count rows. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Scattering
open Scattering.RadialRegistration (base)
open private delay_number_free_commute from QG.Scalar.Scattering.Delay.DelayQuarticFree

set_option autoImplicit false

variable {c : Constants} {F : ℕ → Op completedHilbert} {L : Op completedHilbert}

/-- A finite-count row acts exactly on each split family. Free families
follow by approximating their initial vectors in the dense count core. -/
theorem count_extension_group
    (hL : ∀ n (v : completedHilbert.E), finiteCount (base c) n v → L v = F n v)
    (out : Bool)
    (hF : ∀ n, FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) (F n)) :
    FieldAction out (groupFamilies (base c)) (groupFamilies (base c)) L := by
  apply groupFamilies_action
  · intro u hu
    obtain ⟨n, hn⟩ := fieldFamilies_count (x := base c) hu
    have hEq : (fun t => F n (u t)) = fun t => L (u t) :=
      funext fun t => (hL n (u t) (hn t)).symm
    exact hEq ▸ hF n u (groupFamilies_field (base c) hu)
  · intro v ε hε
    change completedHilbert.E at v
    let free (t : ℝ) : Op completedHilbert := (base c).F.free t
    have hNorm (t : ℝ) (z : completedHilbert.E) : ‖free t z‖ = ‖z‖ := free_norm (x := base c) t z
    have hPos : 0 < ‖L‖ + 1 := by positivity
    obtain ⟨w, ⟨n, _, _, hw⟩, hNear⟩ :=
      Metric.mem_closure_iff.mp (dense_collisionCore (base c) v)
        (ε / 2 / (‖L‖ + 1)) (div_pos (half_pos hε) hPos)
    change completedHilbert.E at w
    change @dist completedHilbert.E _ v w < ε / 2 / (‖L‖ + 1) at hNear
    have hCount (t : ℝ) : finiteCount (base c) n ((base c).F.free t w) := by
      unfold finiteCount at hw ⊢
      exact (delay_number_free_commute (x := base c) _ measurableSet_Iic t w).trans
        (congrArg (free t) hw)
    have hEq : (fun t => F n ((base c).F.free t w)) = fun t => L ((base c).F.free t w) :=
      funext fun t => (hL n ((base c).F.free t w) (hCount t)).symm
    have hApprox : (fun t => L ((base c).F.free t w)) ∈ fieldClose out (groupFamilies (base c)) :=
      hEq ▸ hF n _ (groupFamilies_free (base c) w)
    obtain ⟨g, hg, hClose⟩ := hApprox (ε / 2) (half_pos hε)
    refine ⟨g, hg, ?_⟩
    filter_upwards [hClose] with t ht
    have hDist : ‖L (free t v) - L (free t w)‖ ≤ ε / 2 := by
      rw [← map_sub, ← map_sub]
      apply (L.le_opNorm _).trans
      rw [hNorm]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _)).trans
        ((le_div_iff₀' hPos).mp (by simpa only [dist_eq_norm] using hNear.le))
    exact (norm_sub_le_norm_sub_add_norm_sub _ (L ((base c).F.free t w)) _).trans
      ((add_le_add hDist ht).trans_eq (add_halves ε))

end QG.Scalar.Integration.RegisteredSplitting
