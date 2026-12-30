import QG.Scalar.Fields.Newton.Profiles.NewtonMeetingSeries

/-! Energy support and exact compression of the masked Newton row. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.RadialDelay QG.Scalar.Laboratory
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

/-- The energy transfer for a dated shell uses the two window widths and
the separation of the energy bands. -/
private theorem datedShell_energy_band (w : SplittingWindows N c) {d : ℝ}
    (hd : 2 * w.C₁ * 1000 ≤ d) (U : ℕ → Op completedHilbert) (i : ℕ)
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d 3) v = v) :
    let T := w.datedShell completedSectors U i
    (base c).F.energy.P (newtonColourBand d 4) (T v) = T v := by
  intro T
  let E : Spectrum completedHilbert := (base c).F.energy
  change E.P (newtonColourBand d 4) (T v) = T v
  let s := (2 : ℝ) ^ (w.d + i)
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hGap : 2 * w.C₁ ≤ d / 1000 := (le_div_iff₀ (by norm_num)).mpr hd
  have hSep : ∀ x ∈ (newtonColourBand d 4)ᶜ, ∀ z ∈ newtonColourBand d 3,
      d / 1000 ≤ |x - z| := by
    intro x hx z hz
    simp only [newtonColourBand, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx hz
    rcases hx with hx | hx
    · exact (show d / 1000 ≤ -(x - z) by linarith [hz.1]).trans (neg_le_abs _)
    · exact (show d / 1000 ≤ x - z by linarith [hz.2]).trans (le_abs_self _)
  have hWidth : 2 * (w.C₁ / s) ≤ 2 * w.C₁ :=
    mul_le_mul_of_nonneg_left (div_le_self hC₁.le hs) (by norm_num)
  have hWide : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
  have hNarrow : MeasurableSet (newtonColourBand d 3) := measurableSet_Icc
  have hTransfer := (wickVertexShellOrdered_transfer completedSectors c.hbar
    (div_pos hC₁ hs₀) (div_pos hC₂ (sq_pos_of_pos hs₀))
    (wickVertexDyadic_physicalSymmetry completedSectors (U i + (U i).adjoint))).1
    hWide.compl hNarrow (fun x hx z hz => hWidth.trans (hGap.trans (hSep x hx z hz)))
  have hZero := DFunLike.congr_fun hTransfer v
  change E.P (newtonColourBand d 4)ᶜ (T (E.P (newtonColourBand d 3) v)) = 0 at hZero
  rw [show E.P (newtonColourBand d 3) v = v from hv] at hZero
  simpa only [hZero, add_zero] using outer_projection_compl E hWide (T v)

/-- The floor `2 * w.C₁ * 1000` works uniformly for all window operators,
masks, retained shells and count cuts. A band-three finite-count input
gives a band-four output, so the entire row agrees with its `2 * d` compression. -/
theorem newton_global_energy (w : SplittingWindows N c) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
      {keep : ℕ → Prop} [DecidablePred keep] {H : ℕ → Op completedHilbert},
      (∀ i, NewtonColourMask c (B i)) → NewtonColourAt w U B keep H →
      ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
        E.P (newtonColourBand d 3) v = v →
        E.P (newtonColourBand d 4) (H n v) = H n v ∧
        E.P (newtonColourBand d 10) (H n v) = H n v ∧
        (E.P (Iic (2 * d)) * H n * E.P (Iic (2 * d))) v = H n v := by
  intro E
  filter_upwards [eventually_ge_atTop (2 * w.C₁ * 1000)] with d hd
  intro U B keep inst H masks row n v hv hBand
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hd₀ : 0 < d := (show 0 < 2 * w.C₁ * 1000 by positivity).trans_le hd
  let cut : Op completedHilbert := (base c).F.number.P (Iic (n : ℝ))
  have hCut : cut v = v := hv
  let P (l : ℕ) := E.P (Iic (l : ℝ))
  let value (l : ℕ) := (P l * H n * P l) v
  let term (l i : ℕ) :=
    if keep i then B i (w.datedShell completedSectors (U l) i (B i v)) else 0
  have hSum (l : ℕ) : HasSum (term l) (value l) := by
    have h := row.window l (Nat.cast_nonneg _) n
    unfold NewtonColourWindowSum at h
    have applied := (ContinuousLinearMap.apply ℂ completedHilbert.E v).hasSum h
    refine applied.congr_fun fun i => ?_
    change term l i = (if keep i then
      B i * w.datedShell completedSectors (U l) i * B i * cut else 0) v
    by_cases hi : keep i
    · simp only [term, ite_eq_left hi, mul_apply_eq_comp, hCut]
    · simp only [term, ite_eq_right hi, zero_apply]
  have hMask (i : ℕ) {b : ℝ} {u : completedHilbert.E}
      (hu : E.P (newtonColourBand d b) u = u) :
      E.P (newtonColourBand d b) (B i u) = B i u :=
    (DFunLike.congr_fun ((masks i).energy (show MeasurableSet (newtonColourBand d b)
      from measurableSet_Icc)).eq.symm u).trans (congrArg (B i) hu)
  let Q := E.P (newtonColourBand d 4)
  have hTerm (l i : ℕ) : Q (term l i) = term l i := by
    by_cases hi : keep i
    · simpa only [term, ite_eq_left hi] using
        hMask i (datedShell_energy_band w hd (U l) i (hMask i hBand))
    · simp only [term, ite_eq_right hi, map_zero]
  have hLim : Tendsto value atTop (𝓝 (H n v)) := row.strong n v
  have hFour : Q (H n v) = H n v := by
    apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp hLim)
    refine hLim.congr fun l => ?_
    exact (hSum l).unique ((Q.hasSum (hSum l)).congr_fun fun i => (hTerm l i).symm)
  have hFix {I J : Set ℝ} (hI : MeasurableSet I) (hJ : MeasurableSet J) (hSub : I ⊆ J)
      {u : completedHilbert.E} (hu : E.P I u = u) : E.P J u = u :=
    (congrArg (E.P J) hu.symm).trans ((outer_projection_of_subset E hI hJ hSub u).trans hu)
  have hTen : E.P (newtonColourBand d 10) (H n v) = H n v :=
    hFix measurableSet_Icc measurableSet_Icc (newton_colour_mono hd₀ (by norm_num)) hFour
  have hCeiling : newtonColourBand d 10 ⊆ Iic (2 * d) := by
    intro x hx
    exact hx.2.trans (by linarith)
  have hIn : E.P (Iic (2 * d)) v = v :=
    hFix measurableSet_Icc measurableSet_Iic
      ((newton_colour_mono hd₀ (by norm_num : (3 : ℝ) ≤ 10)).trans hCeiling) hBand
  have hOut : E.P (Iic (2 * d)) (H n v) = H n v :=
    hFix measurableSet_Icc measurableSet_Iic hCeiling hTen
  exact ⟨hFour, hTen, by simpa only [mul_apply_eq_comp, hIn] using hOut⟩

end QG.Scalar.Fields
