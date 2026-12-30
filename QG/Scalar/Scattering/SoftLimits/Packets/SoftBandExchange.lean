import QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
import QG.Scalar.Scattering.Collision.Angular.PairHardLeading
import QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots

/-! Averaging an observed section with the exchange of the two hard
labels contracts the Cartesian sector norm. -/

noncomputable section
open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Boson

open private AmbientSector sectorRep sectorRep_memLp from QG.Boson.Completion
open private ambientWave ambientWave_rep sectorRep_smul
  from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private softBand_rep from QG.Scalar.Scattering.SoftLimits.Packets.SoftBandTriangle
open private jac_perm from QG.Scalar.Scattering.Collision.Occupation.OriginalMarkAllSlots

private theorem softBand_perm_norm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Sector n) :
    normSector (fun k j => w (k ∘ σ) (j ∘ σ)) = normSector w := by
  rw [normSector, normSector, sectorInner_diag_re, sectorInner_diag_re]
  have hσ : MeasurePreserving (shellPermHomeomorph σ) volume volume := by
    rw [show (shellPermHomeomorph σ : Shell n → Shell n) = fun k => k ∘ σ from
      funext (shellPermHomeomorph_apply σ)]
    exact shell_perm_preserving σ
  congr 1
  rw [← hσ.integral_comp (shellPermHomeomorph σ).measurableEmbedding
    (fun k => ∑ i, ‖w k i‖^2)]
  apply integral_congr_ae
  refine Eventually.of_forall fun k => ?_
  simp only [shellPermHomeomorph_apply]
  exact Equiv.sum_comp (Equiv.arrowCongr σ.symm (Equiv.refl _)) (fun i => ‖w (k ∘ σ) i‖^2)

private theorem softBand_average {n : ℕ} (σ : Equiv.Perm (Fin n)) {w z : Sector n}
    (hw : ∀ j, MemLp (fun k => w k j) 2 volume)
    (h : ∀ k j, z k j = (w k j + w (k ∘ σ) (j ∘ σ))/2) :
    (∀ j, MemLp (fun k => z k j) 2 volume) ∧ normSector z ≤ normSector w := by
  let v : Sector n := fun k j => w (k ∘ σ) (j ∘ σ)
  have hv (j) : MemLp (fun k => v k j) 2 volume :=
    (hw (j ∘ σ)).comp_measurePreserving (shell_perm_preserving σ)
  let W := ambientWave w hw
  let V := ambientWave v hv
  have hW : sectorRep W =ᵐ[volume] w := ambientWave_rep _ _
  have hV : sectorRep V =ᵐ[volume] v := ambientWave_rep _ _
  let Z := (2:ℂ)⁻¹ • (W + V)
  have hZ : sectorRep Z =ᵐ[volume] z := by
    filter_upwards [hW,hV,Lp.coeFn_add W V,sectorRep_smul (2:ℂ)⁻¹ (W+V)] with k hk hl ha hs
    have hadd : sectorRep (W + V) k = w k + v k := by
      rw [← hk, ← hl]
      exact congrArg WithLp.ofLp ha
    funext j
    rw [show sectorRep Z k = _ from hs, Pi.smul_apply, Pi.smul_apply, hadd,
      Pi.add_apply, smul_eq_mul, h, div_eq_mul_inv, mul_comm]
  refine ⟨fun j => MemLp.ae_eq (hZ.mono fun k hk => congrFun hk j) (sectorRep_memLp Z j), ?_⟩
  have hEq : ‖V‖ = ‖W‖ := by
    rw [← softBand_rep _ hV, ← softBand_rep _ hW]
    exact softBand_perm_norm σ w
  rw [softBand_rep _ hZ, softBand_rep _ hW]
  unfold Z
  rw [norm_smul]
  have hadd := norm_add_le W V
  rw [hEq] at hadd
  norm_num
  linarith

/-- On an exchange-invariant band the two hard orders may be averaged
after passing to Cartesian coordinates. -/
theorem softBand_exchange (c : Constants) {n : ℕ} (σ : Equiv.Perm (Fin n))
    {P : Set (Shell n)} (hP : ∀ k : Shell n, k ∘ σ ∈ P ↔ k ∈ P)
    {w z : Sector n} (hw : ∀ j, MemLp (fun k => cartesian c (P.indicator w) k j) 2 volume)
    (h : ∀ k ∈ P, ∀ j, z k j = (w k j + w (k ∘ σ) (j ∘ σ))/2) :
    (∀ j, MemLp (fun k => cartesian c (P.indicator z) k j) 2 volume) ∧
    normSector (cartesian c (P.indicator z)) ≤ normSector (cartesian c (P.indicator w)) := by
  apply softBand_average σ hw
  intro k j
  have he : c.hbar • (k ∘ σ) = (c.hbar • k) ∘ σ := rfl
  by_cases hk : c.hbar • k ∈ P
  · simp only [cartesian, he, jac_perm, indicator_of_mem hk, indicator_of_mem ((hP _).mpr hk),
      h _ hk]
    ring
  · simp only [cartesian, he, indicator_of_notMem hk, indicator_of_notMem (mt (hP _).mp hk),
      Pi.zero_apply, zero_div, add_zero]

end QG.Scalar.Scattering
