import QG.Scalar.Scattering.Radial.FastRadialRescale
import QG.Scalar.Scattering.Collision.Generators.FullDatedHard
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.Radial.OccupationRadialSector
import QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

/-! Uniform Cartesian norms for the timed hard families and integrability
of their fixed-width radial residuals. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel hiding transform
open Canonical.LogMass

open private smoothPackets_cartesian_norm_le from QG.Scalar.Scattering.Collision.Generators.FullDatedHard
open private ordered_cartesian_labTimed from QG.Scalar.Scattering.Radial.FastRadialRescale
open private symmetrize_rescalePacket from QG.Scalar.Scattering.SoftLimits.Packets.BracketScale

private theorem fastTimed_cartesian_symmetrize (c : Constants) {n : ℕ} (u : Sector n) :
    cartesian c (symmetrize u) = symmetrize (cartesian c u) := by
  funext k i
  have hJac (σ : Equiv.Perm (Fin n)) : jac c ((c.hbar • k) ∘ σ) = jac c (c.hbar • k) :=
    Equiv.prod_comp σ (fun j => Real.sqrt ((2 * Real.pi)^3 * 2 * ‖(c.hbar • k) j‖ / c.hbar^3))
  have hScale (σ : Equiv.Perm (Fin n)) : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
  simp only [cartesian, symmetrize, hScale, hJac, ← Finset.sum_div, div_div, mul_comm]

private theorem fastTimed_norm_labTimed (c : Constants) {n : ℕ} (u : Sector n) (t : ℝ) :
    normSector (cartesian c (labTimedSector t u)) = normSector (cartesian c u) := by
  rw [normSector, normSector, sectorInner_diag_re, sectorInner_diag_re]
  congr 1
  apply integral_congr_ae
  exact Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => by
    simp only [cartesian, labTimedSector, mul_div_assoc, norm_mul, cis,
      Complex.norm_exp_I_mul_ofReal, one_mul]

/-- The same Cartesian norm bound works after symmetrization, every positive
packet dilation, and every laboratory time modulation. -/
theorem fastTimed_uniform_norm {c : Constants} {x : Realized c} (p : Packets x)
    {n : ℕ} {P : Set (Shell n)} {F : Set (Sector n)} (hP : IsCompact P) {δ : ℝ} (hδ : 0 < δ)
    (hlegs : ∀ k ∈ P, ∀ j, δ ≤ ‖k j‖) (hF : SmoothPackets c F P) :
    ∃ B : ℝ, 0 < B ∧ ∀ a : ℝ, 0 < a → ∀ u ∈ F,
      let U := rescalePacket a (symmetrize u)
      Ordered (cartesian c U) ∧ ∀ t, Ordered (cartesian c (labTimedSector t U)) ∧
        normSector (cartesian c (labTimedSector t U)) ≤ B := by
  obtain ⟨C, hC, hBound⟩ := smoothPackets_cartesian_norm_le hP hδ hlegs hF
  refine ⟨C + 1, by linarith, ?_⟩
  intro a ha u hu U
  have hOrd := (hF.1 u hu).2.1
  have hCommute : symmetrize (rescalePacket a u) = U :=
    funext fun k => funext (symmetrize_rescalePacket a u k)
  have hCartesian : cartesian c U = symmetrize (cartesian c (rescalePacket a u)) := by
    rw [← hCommute, fastTimed_cartesian_symmetrize]
  have hPrepared : Ordered (cartesian c U) := by
    rw [hCartesian]
    have hS := ordered_symmetrize (ordered_rescale c a ha u hOrd)
    exact ⟨hS.1, hS.2.2⟩
  refine ⟨hPrepared, fun t => ⟨ordered_cartesian_labTimed c t hPrepared, ?_⟩⟩
  calc
    _ = normSector (cartesian c U) := fastTimed_norm_labTimed c U t
    _ = normSector (symmetrize (cartesian c u)) := by
      rw [normSector, hCartesian, sectorInner_rescale c a ha u]
      rfl
    _ = ‖p.inject n u‖ := by
      rw [normSector, ← inject_inner p hOrd hOrd]
      exact (norm_eq_sqrt_re_inner (𝕜 := ℂ) _).symm
    _ ≤ normSector (cartesian c u) := inject_norm_le_normSector p hOrd
    _ ≤ C := hBound u hu
    _ ≤ C + 1 := le_add_of_nonneg_right zero_le_one

/-- Each Cartesian spin component of the signed residual is square
integrable on the original volume measure. -/
theorem fastTimed_residual_memLp (c : Constants) (ϑ : Cutoff)
    {w : Option ℝ} (hw : WidthValid w) {n : ℕ} (hn : 2 ≤ n)
    {u : Sector n} (hu : Ordered (cartesian c u)) (t : ℝ) (z : ℂ) :
    ∀ i, MemLp (fun k => cartesian c (timedActiveRadialResidual ϑ w t z u) k i) 2 volume := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  let U := labTimedSector t u
  have hTimed : Ordered (cartesian c U) := ordered_cartesian_labTimed c t hu
  have hTransform := (occupationRadialTransform_memLp_norm c ϑ hw hTimed).1
  intro i
  have hComp : (fun k => cartesian c (timedActiveRadialResidual ϑ w t z u) k i) =
      fun k => cartesian c (transform ϑ w U) k i - z * cartesian c U k i := by
    funext k
    simp only [timedActiveRadialResidual, U, cartesian, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, sub_div, mul_div_assoc]
  rw [hComp]
  exact (hTransform i).sub ((hTimed.1 i).const_mul z)

end QG.Scalar.Scattering
