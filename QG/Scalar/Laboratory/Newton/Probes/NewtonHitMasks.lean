import QG.Scalar.Laboratory.Newton.Probes.NewtonHitBands
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitNarrow
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitResidual
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitSpectral

/-! Both placements of the narrow square preserve the selected legs
on all closed energy windows, uniformly in the centre of the window. -/

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredConversionWindow (narrow)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

variable {ι : Type} {V : Set Space3} {k n : ℕ} {X : ι → Op completedHilbert}

private theorem hit_signed_columns (hX : NewtonHitColumns V n k X) (c : Constants)
    {σ : ℝ} (hσ : σ ≠ 0) (a : ι → ℝ) :
    NewtonHitColumns V n k (fun i =>
      ((newtonHitSignedEnergy c σ).spectral completedSectors).P (Iic (a i)) * X i) := by
  obtain ⟨h,hh,add,levels⟩ := newton_hit_signed_energy_profile c hσ
  exact hX.ray _ h hh add (Or.inr fun t => (levels t).mono fun _ ht _ => ht) a

/-- Closed upper and lower endpoints are retained, including at an atom. -/
theorem NewtonHitColumns.band (hX : NewtonHitColumns V n k X) (c : Constants)
    (d : ι → ℝ) (w : ℝ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    NewtonHitColumns V n k (fun i => E.P (newtonColourBand (d i) w) * X i) := by
  intro E
  have factor (a : ℝ) : E.P (newtonColourBand a w) =
      ((newtonHitSignedEnergy c 1).spectral completedSectors).P (Iic (a + w * (a/1000))) *
        ((newtonHitSignedEnergy c (-1)).spectral completedSectors).P (Iic (-(a - w * (a/1000)))) :=
    newton_hit_colour_band_rays c a w
  simp only [factor, mul_assoc]
  exact hit_signed_columns
    (hit_signed_columns hX c (σ := -1) (by norm_num) (fun i => -(d i - w * (d i / 1000))))
    c one_ne_zero (fun i => d i + w * (d i / 1000))

private theorem hit_narrow_uniform (hX : NewtonHitColumns V n k X)
    (c : Constants) (s : Schedule) (j : ℕ) :
    let E : Spectrum completedHilbert := (base c).F.energy
    NewtonHitUniform V k (fun i =>
      E.bounded (fun e => narrow c s j e * narrow c s j e) * X i) := by
  intro E
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  obtain ⟨B,hB,bound⟩ := hX.bounded
  apply NewtonHitUniform.approx
  intro ε hε
  obtain ⟨l,a,z,hClose⟩ := newton_hit_narrow_approx c s j (div_pos hε hB)
  let A (u : Fin l) := E.P (Iic (a u))
  let Y (u : Fin l) (i : ι) := z u • (A u * X i)
  refine ⟨fun i => ∑ u, Y u i, NewtonHitUniform.sum Finset.univ Y ?_,?_⟩
  · intro u _
    have hA : NewtonHitColumns V n k (fun i => A u * X i) := by
      dsimp only [A,E]
      rw [newton_hit_energy_lower_ray]
      exact hit_signed_columns hX c one_ne_zero (fun _ => a u)
    exact hA.uniform.smul (z u)
  · intro i
    calc
      _ = ‖(N - ∑ u, z u • A u) * X i‖ := by
        simp only [Y, sub_mul, Finset.sum_mul, smul_mul_assoc, N]
      _ ≤ ε / B * B :=
        (norm_mul_le _ _).trans (mul_le_mul hClose.le (bound i) (norm_nonneg _) (by positivity))
      _ = ε := div_mul_cancel₀ _ hB.ne'

/-- The physical placement on the count cut. The same formula applies
before and after the narrow square, at every real central energy. -/
def newtonHitPlacement (c : Constants) (s : Schedule) (j : ℕ) (b : Bool) (d : ℝ) :
    Op completedHilbert :=
  let E : Spectrum completedHilbert := (base c).F.energy
  let N := E.bounded (fun e => narrow c s j e * narrow c s j e)
  (if b then N else 1) * E.P (newtonColourBand d 3)

theorem NewtonHitSelected.placement {R : Op completedHilbert} (hR : NewtonHitSelected V k R)
    (c : Constants) (s : Schedule) (j n : ℕ) (b : Bool) :
    NewtonHitColumns V n k (fun d => newtonHitPlacement c s j b d * (R * newtonHitQ n)) := by
  let A := R * newtonHitQ n
  let M := newtonHitPlacement c s j b
  have hA : NewtonHitColumns V n k (fun _ : ℝ => A) := hR.columns n
  obtain ⟨B,hB,bound⟩ := hA.bounded
  refine ⟨⟨B,hB,fun d => ?_⟩,fun d => ?_,?_⟩
  · have hM : ‖M d‖ ≤ 1 := (newton_hit_residual_placements c s j n d b).1
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hM).trans (bound d))
  · have hM : Commute (M d) (newtonHitQ n) := (newton_hit_residual_placements c s j n d b).2.1
    change newtonHitQ n * (M d * A) = M d * A
    rw [← mul_assoc, hM.symm.eq, mul_assoc, hA.count d]
  · have band := hA.band c id 3
    cases b
    · simp only [newtonHitPlacement, Bool.false_eq_true, ite_false, one_mul]
      exact band.uniform
    · simp only [newtonHitPlacement, ite_true, mul_assoc]
      exact hit_narrow_uniform band c s j

end QG.Scalar.Laboratory
