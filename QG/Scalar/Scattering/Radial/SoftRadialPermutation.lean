import QG.Scalar.Scattering.Radial.RadialMotionActive
import QG.Scalar.Scattering.Trees.Expansion.FastTreeCross
import QG.Scalar.Scattering.SoftLimits.Packets.FastTimedNorm
import QG.Scalar.Scattering.SoftLimits.Packets.SoftOutputPermutation
import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandPermutation

/-! Pull the outgoing Bose average through both principal-value orders.
Only the ordered readings are needed for the compact soft test. -/

noncomputable section
open Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel hiding block transform
open Canonical.ActiveBands Canonical.LogMass Canonical.RadialForms

open private transform_sum from QG.Scalar.Scattering.Radial.RadialMotionActive
open private fastTreeCross_perm_ordered from QG.Scalar.Scattering.Trees.Expansion.FastTreeCross
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale

variable {c : Constants} {x : Realized c} {B : KernelRS 2 3} {w : Option ℝ} {v : Sector 3}

theorem softBand_permutation (A : CollisionData) (c : Constants) (d : Canonical.ActiveBands.Data)
    (n : ℕ) : SoftOutputPermutation (block d A c n 2 3) := by
  intro p q hp hq he σ i j
  cases n with
  | zero => exact ordinaryBlock_perm A c 2 3 (Equiv.refl _) σ p q i j
  | succ n =>
    rw [block]
    split
    · exact softWeightedMark_perm A c true (d.angular (n/2)) hp hq he σ i j
    exact softWeightedMark_perm A c false (d.angular (n/2)) hp hq he σ i j

private theorem softRadial_sym (ϑ : Cutoff) (hw : WidthValid w)
    (hv : Ordered (cartesian c v)) :
    Ordered (cartesian c (symmetrize v)) ∧
      transform ϑ w (symmetrize v) =ᵐ[volume] symmetrize (transform ϑ w v) := by
  let d (_ : Equiv.Perm (Fin 3)) : ℂ := ((3:ℕ).factorial : ℂ)⁻¹
  have hperm (σ : Equiv.Perm (Fin 3)) : Ordered (cartesian c (fastTreePerm σ v)) := by
    have he : cartesian c (fastTreePerm σ v) = fastTreePerm σ (cartesian c v) := by
      funext p i
      have hJac : jac c ((c.hbar • p) ∘ σ) = jac c (c.hbar • p) :=
        Equiv.prod_comp σ (fun j => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖(c.hbar • p) j‖ / c.hbar^3))
      simp only [cartesian,fastTreePerm,show c.hbar • (p ∘ σ) = (c.hbar • p) ∘ σ from rfl,hJac]
    rw [he]
    exact fastTreeCross_perm_ordered hv σ
  have hsum (u : Sector 3) : symmetrize u = ∑ σ, d σ • fastTreePerm σ u := by
    funext p i
    simp only [symmetrize,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,fastTreePerm,d,
      div_eq_inv_mul,Finset.mul_sum]
  have ht (σ : Equiv.Perm (Fin 3)) : transform ϑ w (fastTreePerm σ v) =
      fastTreePerm σ (transform ϑ w v) := funext fun p => funext fun i =>
    (transform_perm ϑ w σ p v i).symm
  rw [hsum,hsum]
  simpa only [ht] using transform_sum (n := 1) ϑ hw (fun σ => fastTreePerm σ v) hperm d Finset.univ

private theorem softLab_sym (t : ℝ) (v : Sector 3) :
    labTimedSector t (symmetrize v) = symmetrize (labTimedSector t v) := by
  funext q i
  simp only [labTimedSector,symmetrize,total_perm,← Finset.mul_sum,mul_div_assoc]

theorem softRadial_timed_sym (ϑ : Cutoff) (hw : WidthValid w) (hv : Ordered (cartesian c v))
    (t : ℝ) :
    Ordered (cartesian c (labTimedSector t (symmetrize v))) ∧
    transform ϑ w (labTimedSector t (symmetrize v)) =ᵐ[volume]
      symmetrize (transform ϑ w (labTimedSector t v)) := by
  rw [softLab_sym]
  exact softRadial_sym ϑ hw (ordered_cartesian_labTimed c t hv)

theorem SoftOutputPermutation.active (hB : SoftOutputPermutation B) (p : Packets x)
    (ϑ : Cutoff) (hw : WidthValid w) (u : Sector 2) (hv : Ordered (cartesian c v)) (t : ℝ)
    (hl : readable p B u (transform ϑ w (labTimedSector t v)))
    (hr : readable p B (transform ϑ w u) (labTimedSector t v)) :
    Canonical.RadialForms.active p ϑ w B u (labTimedSector t (symmetrize v)) =
      Canonical.RadialForms.active p ϑ w B u (labTimedSector t v) := by
  have ht := (softRadial_timed_sym ϑ hw hv t).2
  have hμ := p.coarea 2 3 le_rfl (by decide)
  have hπ := (ae_shell_projections hμ (local_marginals hμ)).2
  have he : Canonical.RadialForms.entry p B u (transform ϑ w (labTimedSector t (symmetrize v))) =
      Canonical.RadialForms.entry p B u (symmetrize (transform ϑ w (labTimedSector t v))) := by
    apply integral_congr_ae
    filter_upwards [hπ.ae ht] with z hz
    simp only [contraction,hz]
  rw [Canonical.RadialForms.active,he,(hB.entry p hl).2,softLab_sym,(hB.entry p hr).2]
  rfl

end QG.Scalar.Scattering
