import QG.Scalar.Fields.Newton.Profiles.NewtonGlobalEnergy

/-! A common energy margin for all retained shells of a Newton row. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open QG.Scalar.Laboratory (newtonColourBand)
open Scattering.RadialRegistration (base)
open private outer_projection_compl from QG.Scalar.Fields.Returns.Closing.RareReturnOuterBoundaryStone

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 800000

variable {c : Constants} {N : ℕ}

private theorem broad_dated_energy_transfer (w : SplittingWindows N c) {d p : ℝ}
    (hd : 2 * w.C₁ * 16000 ≤ d) (U : ℕ → Op completedHilbert) (i : ℕ)
    {v : completedHilbert.E} (hv : (base c).F.energy.P (newtonColourBand d p) v = v) :
    let T := w.datedShell completedSectors U i
    (base c).F.energy.P (newtonColourBand d (p+1/16)) (T v) = T v := by
  intro T
  let E : Spectrum completedHilbert := (base c).F.energy
  let I := newtonColourBand d p
  let J := newtonColourBand d (p+1/16)
  let s := (2 : ℝ)^(w.d+i)
  have hs : 1 ≤ s := one_le_pow₀ (by norm_num)
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hC₁ : 0 < w.C₁ := (mul_pos (by norm_num) c.quantum).trans_le w.energy
  have hC₂ : 0 < w.C₂ := (mul_pos (by norm_num) (sq_pos_of_pos c.quantum)).trans_le w.square
  have hWidth : 2 * (w.C₁ / s) ≤ d/16000 :=
    (mul_le_mul_of_nonneg_left (div_le_self hC₁.le hs) (by norm_num : (0:ℝ) ≤ 2)).trans
      ((le_div_iff₀ (by norm_num : (0:ℝ) < 16000)).mpr hd)
  have hSep (x : ℝ) (hx : x ∈ Jᶜ) (z : ℝ) (hz : z ∈ I) :
      2 * (w.C₁ / s) ≤ |x-z| := by
    simp only [J, I, newtonColourBand, mem_compl_iff, mem_Icc, not_and_or, not_le] at hx hz
    apply hWidth.trans
    rcases hx with hx | hx
    · exact (show d/16000 ≤ -(x-z) by linarith only [hx, hz.1]).trans (neg_le_abs _)
    · exact (show d/16000 ≤ x-z by linarith only [hx, hz.2]).trans (le_abs_self _)
  have hJ : MeasurableSet J := measurableSet_Icc
  have hI : MeasurableSet I := measurableSet_Icc
  have hTransfer : (E.P Jᶜ).comp (T.comp (E.P I)) = 0 :=
    (wickVertexShellOrdered_transfer completedSectors c.hbar
      (div_pos hC₁ hs₀) (div_pos hC₂ (sq_pos_of_pos hs₀))
      (wickVertexDyadic_physicalSymmetry completedSectors (U i + (U i).adjoint))).1
      hJ.compl hI hSep
  have hZero := DFunLike.congr_fun hTransfer v
  change E.P Jᶜ (T (E.P I v)) = 0 at hZero
  rw [show E.P I v = v from hv] at hZero
  change E.P J (T v) = T v
  simpa only [hZero, add_zero] using outer_projection_compl E hJ (T v)

/-- Past the common window threshold, every finite-count input in band
`p` returns from the Newton row in band `p + 1/16`. -/
theorem broad_energy_transfer (w : SplittingWindows N c) :
    let E : Spectrum completedHilbert := (base c).F.energy
    ∀ᶠ d : ℝ in atTop, ∀ p : ℝ, 0 ≤ p →
      ∀ {U : ℝ → ℕ → Op completedHilbert} {B : ℕ → Op completedHilbert}
        {keep : ℕ → Prop} [DecidablePred keep] {H : ℕ → Op completedHilbert},
        (∀ i, NewtonColourMask c (B i)) → NewtonColourAt w U B keep H →
        ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          E.P (newtonColourBand d p) v = v →
          E.P (newtonColourBand d (p+1/16)) (H n v) = H n v := by
  intro E
  filter_upwards [eventually_ge_atTop (2 * w.C₁ * 16000)] with d hd
  intro p _hp U B keep inst H masks row n v hv hBand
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
  let Q := E.P (newtonColourBand d (p+1/16))
  have hTerm (l i : ℕ) : Q (term l i) = term l i := by
    by_cases hi : keep i
    · simpa only [term, ite_eq_left hi] using
        hMask i (broad_dated_energy_transfer w hd (U l) i (hMask i hBand))
    · simp only [term, ite_eq_right hi, map_zero]
  have hLim : Tendsto value atTop (𝓝 (H n v)) := row.strong n v
  apply tendsto_nhds_unique ((Q.continuous.tendsto _).comp hLim)
  refine hLim.congr fun l => ?_
  exact (hSum l).unique ((Q.hasSum (hSum l)).congr_fun fun i => (hTerm l i).symm)

end QG.Scalar.Dynamics.Radiation
