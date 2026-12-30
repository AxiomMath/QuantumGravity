import QG.Scalar.Scattering.Trees.Expansion.FastTreeRealization
import QG.Scalar.Scattering.Trees.Expansion.FastTreeShearWave
import QG.Scalar.Scattering.Trees.Expansion.FastTreeGapRow
import QG.Scalar.Scattering.DatedPackets.DatedGapProjected

/-! Physical shear and scheduled gap realizations on the upward one-to-two block. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields QG.Scalar.Integration.RegisteredSplitting
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower
open private symmetrize_ae_congr from QG.Scalar.Scattering.PairComparison.PairLossSupport
open private pairTotal_pullback singleShell_preserving
  from QG.Scalar.Fields.Returns.Closing.RareReturnClosingSingleSymmetry

private theorem fastTreePhysical_symmetrize_smul {m : ℕ} (a : ℂ) (f : Sector m) :
    symmetrize (a • f) = a • symmetrize f := by
  funext k b
  simp only [symmetrize, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, mul_div_assoc]

private theorem fastTreePhysical_symmetrize_sum {m : ℕ} {ι : Type} (J : Finset ι)
    (f : ι → Sector m) :
    symmetrize (∑ n ∈ J, f n) = ∑ n ∈ J, symmetrize (f n) := by
  funext k b
  simp only [symmetrize, Finset.sum_apply, ← Finset.sum_div]
  exact congrArg (· / (m.factorial : ℂ)) Finset.sum_comm

variable {c : Constants} {x : Realized c} {S : Sectors x.H}

theorem fastTreePhysical_shear (p : Packets x) {A : Shear c} {T : Op x.H}
    (hT : OrderedVertex S A T) (hF : x.F = S.fock c.hbar) (D : RareGapCut) (j : ℕ) :
    FastTreeVertex.shear.Realizes S c A.cut D j 1 T := by
  intro v
  have hRow : fastTreeShearRow c A.cut (S.wave 1 v) =
      (Real.sqrt 2 : ℂ) • FastTreeVertex.shear.row c A.cut D j (S.wave 1 v) := by
    funext k b
    simp only [fastTreeShearRow, FastTreeVertex.row, FastTreeVertex.value, rareShearFilter,
      inv_one, one_smul, Pi.smul_apply, smul_eq_mul]
  have hRoot : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  have hw := fastTreeShear_wave p hT hF v
  rw [hRow, fastTreePhysical_symmetrize_smul, smul_smul, inv_mul_cancel₀ hRoot] at hw
  rw [hT.input]
  exact hw

theorem fastTreePhysical_gap {N : ℕ} {w : SplittingWindows N c} {W : Canonical.RadialDelay.Windows}
    {j₀ : ℕ} {C : WickVertexCubeFamily N} {U : ℕ → Op x.H}
    (p : Packets x) (h : Scheduled W j₀ w) (hd : 25 ≤ w.d) (hF : x.F = S.fock c.hbar)
    (hU : w.DatedWindow C (ramp c) (profile c) S U) (I : ℕ → Finset ℕ) (j : ℕ) :
    (FastTreeVertex.gap I).Realizes S c (lateShear c).cut (datedGapCut c W j₀ w.d) j
      (Complex.I * (c.hbar : ℂ) * Real.sqrt 2) (∑ n ∈ I j, w.datedShell S U n) := by
  intro v
  let v₁ := orderedCount S 1 v
  let cut := (lateShear c).cut
  let D := datedGapCut c W j₀ w.d
  let α : ℂ := Complex.I * (c.hbar : ℂ)
  let r : ℂ := Real.sqrt 2
  let Q (n : ℕ) (k : Shell 2) (b : Spins 2) :=
    ∑ d : Component,
      ((rareReturn_gapShell cut D n (k 0, k 1) : ℂ) * fastTreeGap c (b 0) (b 1) d (k 0, k 1)) *
        S.wave 1 v (fun _ => k 0 + k 1) (fun _ => d)
  have hv : orderedCount S 1 v₁ = v₁ := by
    change orderedCount S 1 (orderedCount S 1 v) = orderedCount S 1 v
    rw [orderedCount_count, ite_eq_left rfl]
  have hParent :=
    (singleShell_preserving.quasiMeasurePreserving.comp pairTotal_pullback).ae
      (orderedCount_wave_same S 1 v)
  have hDaughter (n : ℕ) :
      S.wave 2 (w.datedShell S U n v₁) =ᵐ[volume] (α * r) • symmetrize (Q n) := by
    have hRow : datedGapRow c cut D n (S.wave 1 v₁) =ᵐ[volume] r • Q n := by
      filter_upwards [fastTreeGap_row S c cut D n v₁, hParent] with k hk hV
      change S.wave 1 v₁ (fun _ => k 0 + k 1) = S.wave 1 v (fun _ => k 0 + k 1) at hV
      funext b
      simpa only [r, Q, Pi.smul_apply, smul_eq_mul, hV] using hk b
    rw [datedGap_projected p h hd hF hU n hv]
    have hWave := (((datedGapDaughters_wave p hF cut D n v₁).1).trans
      (symmetrize_ae_congr hRow)).const_smul α
    rw [fastTreePhysical_symmetrize_smul, smul_smul] at hWave
    exact (S.wave_smul 2 α _).trans hWave
  have hRowSum : (∑ n ∈ I j, Q n) = (FastTreeVertex.gap I).row c cut D j (S.wave 1 v) := by
    funext k b
    simp only [Q, FastTreeVertex.row, FastTreeVertex.value, fastTreeFilter, one_smul,
      Complex.ofReal_sum, Finset.sum_mul, Finset.sum_apply]
    exact Finset.sum_comm
  have hSum :
      (∑ n ∈ I j, S.wave 2 (w.datedShell S U n v₁)) =ᵐ[volume]
        ∑ n ∈ I j, (α * r) • symmetrize (Q n) := by
    filter_upwards [ae_all_iff.mpr hDaughter] with k hk
    simp only [Finset.sum_apply, hk]
  change S.wave 2 ((∑ n ∈ I j, w.datedShell S U n) v₁) =ᵐ[volume]
    (α * r) • symmetrize ((FastTreeVertex.gap I).row c cut D j (S.wave 1 v))
  rw [sum_apply]
  refine (Fields.wave_sum S (I j) (fun n => w.datedShell S U n v₁) 2).trans (hSum.trans ?_)
  rw [← Finset.smul_sum, ← fastTreePhysical_symmetrize_sum, hRowSum]

end QG.Scalar.Scattering
