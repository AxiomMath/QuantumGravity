import QG.Scalar.Scattering.Products.ResidueInverse
import QG.Scalar.Scattering.Products.PoleSingleTest
import QG.Recognition.Events

/-! Inversion laws for the canonical residue on physical amplitudes. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Scattering

open ScalarModel Boson Recognition
open private amplitude_bounded_smul from QG.Scalar.Scattering.Products.PoleSingleTest

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x} {w : Field x}

private theorem residue_norm_bounds (r : Residues p f w) (j : MarkKind)
    {g : Amp} (hg : Amplitude g) :
    normAmp g ≤ 2 * normAmp (r.z j g) ∧ normAmp (r.z j g) ≤ (3/2 : ℝ) * normAmp g := by
  have hz := (r.positive j g hg).1
  obtain ⟨δ, hδ, hgap⟩ := r.gap
  have hhalf := (hgap j g hg).trans
    (mul_le_mul_of_nonneg_right hδ.le (Real.sqrt_nonneg _))
  have htri : |normAmp (r.z j g) - normAmp g| ≤ normAmp (r.z j g - g) := by
    rw [← single_norm p hz, ← single_norm p hg, ← single_norm p (amplitude_sub hz hg),
      single_sub p hz hg]
    exact abs_norm_sub_norm_le _ _
  obtain ⟨hl, hu⟩ := abs_le.mp (htri.trans hhalf)
  exact ⟨by linarith, by linarith⟩

private theorem residue_sub (r : Residues p f w) (j : MarkKind)
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) :
    r.z j (g - h) =ᵐ[volume] r.z j g - r.z j h := by
  simpa only [neg_one_smul, sub_eq_neg_add] using r.linear j h g hh hg (-1)

private theorem normAmp_ae_eq {g h : Amp} (he : g =ᵐ[volume] h) :
    normAmp g = normAmp h := by
  unfold normAmp
  rw [realFrame_pair_congr he he]

private theorem normAmp_sub_eq_zero (p : Packets x) {g h : Amp}
    (hg : Amplitude g) (hh : Amplitude h) :
    normAmp (g - h) = 0 ↔ g =ᵐ[volume] h := by
  rw [← single_norm p (amplitude_sub hg hh), single_sub p hg hh, norm_eq_zero, sub_eq_zero,
    single_eq_iff p hg hh]

theorem residue_injective (r : Residues p f w) (j : MarkKind)
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h)
    (he : r.z j g =ᵐ[volume] r.z j h) : g =ᵐ[volume] h := by
  have hz := (normAmp_sub_eq_zero p (r.positive j g hg).1 (r.positive j h hh).1).mpr he
  have hb := (residue_norm_bounds r j (amplitude_sub hg hh)).1
  rw [normAmp_ae_eq (residue_sub r j hg hh), hz, mul_zero] at hb
  exact (normAmp_sub_eq_zero p hg hh).mp (le_antisymm hb (Real.sqrt_nonneg _))

theorem residue_congr (r : Residues p f w) (j : MarkKind)
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (he : g =ᵐ[volume] h) :
    r.z j g =ᵐ[volume] r.z j h := by
  have hzero := (normAmp_sub_eq_zero p hg hh).mpr he
  have hb := (residue_norm_bounds r j (amplitude_sub hg hh)).2
  rw [normAmp_ae_eq (residue_sub r j hg hh), hzero, mul_zero] at hb
  exact (normAmp_sub_eq_zero p (r.positive j g hg).1 (r.positive j h hh).1).mp
    (le_antisymm hb (Real.sqrt_nonneg _))

theorem undo_left (r : Residues p f w) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    r.undo j (r.z j g) =ᵐ[volume] g := by
  have hz := (r.positive j g hg).1
  exact residue_injective r j (r.positive j (r.z j g) hz).2.1 hg
    (r.positive j (r.z j g) hz).2.2.1

theorem undo_linear (r : Residues p f w) (j : MarkKind)
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (a : ℂ) :
    r.undo j (a • g + h) =ᵐ[volume] a • r.undo j g + r.undo j h := by
  have hgu := (r.positive j g hg).2.1
  have hhu := (r.positive j h hh).2.1
  have hsum := r.positive j (a • g + h) (amplitude_add (amplitude_smul a hg) hh)
  refine residue_injective r j hsum.2.1 (amplitude_add (amplitude_smul a hgu) hhu) ?_
  refine hsum.2.2.1.trans ?_
  exact ((r.linear j _ _ hgu hhu a).trans
    (((r.positive j g hg).2.2.1.const_smul a).add (r.positive j h hh).2.2.1)).symm

theorem undo_multiplier (r : Residues p f w) (j : MarkKind)
    {g : Amp} (hg : Amplitude g) (χ : Space3 → ℂ) (hχ : IsBoundedBorel χ) :
    r.undo j (fun k => χ k • g k) =ᵐ[volume] fun k => χ k • r.undo j g k := by
  have hgu := (r.positive j g hg).2.1
  have hc := r.positive j (fun k => χ k • g k) (amplitude_bounded_smul hχ hg)
  refine residue_injective r j hc.2.1 (amplitude_bounded_smul hχ hgu) ?_
  refine hc.2.2.1.trans ((r.multiplier j _ hgu χ hχ).trans ?_).symm
  filter_upwards [(r.positive j g hg).2.2.1] with k hk
  rw [hk]

theorem undo_congr (r : Residues p f w) (j : MarkKind)
    {g h : Amp} (hg : Amplitude g) (hh : Amplitude h) (he : g =ᵐ[volume] h) :
    r.undo j g =ᵐ[volume] r.undo j h :=
  residue_injective r j (r.positive j g hg).2.1 (r.positive j h hh).2.1
    ((r.positive j g hg).2.2.1.trans (he.trans (r.positive j h hh).2.2.1.symm))

theorem undo_bound (r : Residues p f w) (j : MarkKind) {g : Amp} (hg : Amplitude g) :
    normAmp (r.undo j g) ≤ 2 * normAmp g := by
  have hb := (residue_norm_bounds r j (r.positive j g hg).2.1).1
  rwa [normAmp_ae_eq (r.positive j g hg).2.2.1] at hb

theorem undo_inBand (r : Residues p f w) (j : MarkKind)
    {g : Amp} {a b : ℝ} (hg : Amplitude g) (hband : inBand a b g) :
    inBand a b (r.undo j g) := by
  let s : Set Space3 := {k | ‖k‖ ∈ Icc a b}
  have hχ : IsBoundedBorel (ind s) := indBB (measurableSet_Icc.preimage measurable_norm)
  have hmask : (fun k => ind s k • g k) =ᵐ[volume] g := by
    filter_upwards [hband] with k hk
    by_cases hs : k ∈ s
    · simp [ind, hs]
    · simp [ind, hs, hk hs]
  have he := (undo_congr r j (amplitude_bounded_smul hχ hg) hg hmask).symm.trans
    (undo_multiplier r j hg _ hχ)
  filter_upwards [he] with k hk hout
  have hs : k ∉ s := hout
  simpa only [ind, indicator_of_notMem hs, zero_smul] using hk

end QG.Scalar.Scattering
