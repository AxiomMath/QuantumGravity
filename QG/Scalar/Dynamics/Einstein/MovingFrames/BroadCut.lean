import QG.Scalar.Fields.Operators.MarkedCentering
import QG.Scalar.Fields.Probes.Moments.ResponseClassical
import QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
import QG.Scalar.Dynamics.Einstein.MarkedWords.BroadProbe
import QG.Scalar.Dynamics.Einstein.MovingFrames.BroadValue

/-! The ordered response on columns approximated by comoving cut frames. -/

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Canonical.BH.RegularFlow (coordinates)
open QG.Scalar.Integration.RegisteredQuiet (scaleCost)
open QG.Scalar.Dynamics.Einstein (cutFrame)
open private scaleCost_pow_eventually_le from QG.Scalar.Integration.Propagation.RegisteredComovingAbsorption
open private cis_norm from QG.Scalar.Fields.Reconstruction.ReadingTransfer

set_option autoImplicit false
set_option maxHeartbeats 1000000

/-- First free-energy control in the fitted frames and norm approximation at
the actual reached vectors yield a uniform macroscopic response bound. -/
theorem response_broad_cut_value {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar) (s : TestsAtMarks) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ (b : ℝ) (Y : History → Amp) (v : x.H.E) (M : ℝ),
      0 ≤ M →
      (∀ a ∈ s, X 0 (Y a.1) ∧ Amplitude (toAmp c (Y a.1)) ∧
        ∃ u, x.F.energy.graphBound 1 u (M * ‖v‖) ∧
          ‖run w L (scaled b a.1) (x.F.scaling L v) - cutFrame w L (Y a.1) u‖ ≤ M/L * ‖v‖) →
      ‖quantumResponse w s L b v -
        cis ((s.map fun a => ellPhase c a.2 (coordinates 0 (Y a.1))).sum) • v‖ ≤ C*M/L * ‖v‖ := by
  choose K hK hProbe using fun z : Label => response_comoving_probe_price w hx hF z
  let N := (s.map fun a => K a.2).sum
  have hList (k : ℝ) (hk : k ∈ s.map (fun a => K a.2)) : 0 ≤ k := by
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hk
    exact hK a.2
  have hN : 0 ≤ N := List.sum_nonneg hList
  have hNmem (a : History × Label) (ha : a ∈ s) : K a.2 ≤ N :=
    List.single_le_sum hList (K a.2) (List.mem_map_of_mem ha)
  let C := max 1 ((s.length : ℝ) * (2*N + 2))
  refine ⟨C, le_max_left _ _, ?_⟩
  have hLog : ∀ᶠ L : ℝ in atTop, scaleCost L ^ 4 ≤ L := by
    simpa only [mul_one, one_mul, Real.rpow_one] using
      scaleCost_pow_eventually_le one_pos one_pos one_pos 4
  filter_upwards [eventually_ge_atTop (1 : ℝ), hLog] with L hL hLogL
  intro b Y v M hM hFrame
  have hL₀ := zero_lt_one.trans_le hL
  have hFactor : 1 + scaleCost L ^ 4 / L ≤ 2 := by
    have hDiv : scaleCost L ^ 4 / L ≤ 1 := (div_le_iff₀ hL₀).mpr (by simpa only [one_mul] using hLogL)
    linarith only [hDiv]
  let p (a : History × Label) := ellPhase c a.2 (coordinates 0 (Y a.1))
  have hLetter (a : History × Label) (ha : a ∈ s) :
      let r := run w L (scaled b a.1) (x.F.scaling L v)
      ‖w.W (responseProbe L (amplitude c.hbar a.2)) r - cis (p a) • r‖ ≤
        ((2*N + 2)*M/L) * ‖v‖ := by
    intro r
    obtain ⟨hY, hYamp, u, ⟨y, hy, hyN⟩, hClose⟩ := hFrame a ha
    let f := amplitude c.hbar a.2
    let D := w.W (L • dilate L (toAmp c (Y a.1)))
    let U := cutFrame w L (Y a.1) u
    let W := w.W (responseProbe L f)
    have hf : Amplitude f := amplitude_valid c.quantum a.2
    obtain ⟨q, hq, hqN⟩ := hProbe a.2 hL hy
    let g := D q
    have hShift : Graph (shifted (w.Φ (dilate L f)) (L * p a)) U g := by
      rw [show p a = ell c f (Y a.1) from ellPhase_coordinates c a.2 hY]
      exact marked_physical_displaced_graph w A S B hx hL₀ hf hYamp hq
    have hgN : ‖g‖ ≤ 2*N * (M * ‖v‖) := calc
      _ = ‖q‖ := D.norm_map q
      _ ≤ _ := hqN
      _ ≤ _ := by
        rw [mul_comm (2 : ℝ) N]
        exact mul_le_mul
          (mul_le_mul (hNmem a ha) hFactor (by positivity) hN) hyN (norm_nonneg _) (by positivity)
    let z := L⁻¹ • g + p a • U
    have hRestore : L • z + -(L * p a) • U = g := by
      dsimp only [z]
      rw [smul_add, smul_smul, mul_inv_cancel₀ hL₀.ne', one_smul, smul_smul,
        neg_smul, add_neg_cancel_right]
    have hDil : Graph (w.Φ (dilate L f)).operator U (L • z) := by
      apply (shiftGraph _ (-(L * p a)) U (L • z)).mp
      rw [hRestore]
      simpa only [shifted, sub_eq_add_neg] using hShift
    have hGraph := (marked_dilated_graph w hL₀ hf U z).mp hDil
    have hPhase : ‖W U - cis (p a) • U‖ ≤ (2*N*M/L) * ‖v‖ := by
      have hValid : Amplitude (responseProbe L f) := line_valid (dilate_valid hL₀ hf) _
      have hWave := (w.physical _ hValid).1 1 U
      simp only [one_smul] at hWave
      change W U = (w.Φ (responseProbe L f)).bounded (wave 1) U at hWave
      rw [hWave]
      refine (spectral_phase_error _ hGraph (p a)).trans ?_
      rw [show z - p a • U = L⁻¹ • g from add_sub_cancel_right _ _,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL₀.le)]
      exact (mul_le_mul_of_nonneg_left hgN (inv_nonneg.mpr hL₀.le)).trans_eq (by ring)
    change ‖W r - cis (p a) • r‖ ≤ _
    have hDecompose : W r - cis (p a) • r =
        (W (r - U) + (W U - cis (p a) • U)) - cis (p a) • (r - U) := by
      rw [map_sub, smul_sub]
      abel
    rw [hDecompose]
    refine (norm_sub_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    rw [LinearIsometryEquiv.norm_map, norm_smul, cis_norm, one_mul]
    exact (add_le_add (add_le_add hClose hPhase) hClose).trans_eq (by ring)
  exact (response_broad_value w s L b v p hLetter).trans (by
    calc
      _ = ((s.length : ℝ) * (2*N + 2)) * M/L * ‖v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) hM) hL₀.le)
        (norm_nonneg _))

end QG.Scalar.Fields
