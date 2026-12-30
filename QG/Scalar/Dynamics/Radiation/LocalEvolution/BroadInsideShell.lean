import QG.Scalar.Dynamics.Radiation.LocalEvolution.BroadInside
import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadShellGuard
import QG.Scalar.Dynamics.Radiation.LocalEvolution.SharpBroadRowGuard
import QG.Scalar.Dynamics.Radiation.Profiles.BroadMissed
import QG.Scalar.Dynamics.Radiation.LocalEvolution.ClosingListBroadExteriorScales

/-! Interior fixation through a retained dated shell. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Witness Boson Fields Scattering Recognition QG.Spectral
open QG.Scalar.Laboratory QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open Canonical.RadialDelay (Windows Bump)
open QG.Scalar.Integration.RegisteredSplitting

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open QG.Scalar.Integration.RegisteredNearby (NewtonRows)
open QG.Scalar.Integration.RegisteredSubtraction (middle middle_energy)
open Canonical.RadialDelay (legEnergy)

variable {c : Constants} {N j₀ visible : ℕ} {η Ec δ a : ℝ} {W : Windows}
    {C : WickVertexCubeFamily N} {Z : Choice c C 25 η j₀ W}

open private radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

/-- Retained shells at small radius annihilate the inner column. The
other shells preserve the exterior energy and square margins. A global
grid is used only after the first mask of the dated shell. -/
theorem broad_inside_shell (c : Constants) (C : WickVertexCubeFamily N) :
    ∀ᶠ j₀ in atTop, ∀ {W : Windows} {η : ℝ} (Z : Choice c C 25 η j₀ W)
      {visible : ℕ} {Ec δ a : ℝ} (Y : NewtonRows Z visible Ec δ a), 0 < δ → 0 < a →
    ∀ᶠ l : ℝ in atTop, ∀ {d : ℝ}, l^(99/100:ℝ)/4 ≤ d → d ≤ 2*l →
      ∀ (t : Bool) (j : ℕ), (t = true → d/8 ≤ c.mass*r j) →
      ∀ {I}, BroadWindowTest c W Ec l d t I →
      ∀ n v, finiteCount (base c) n v → BroadInside c W l d I v →
      ∀ i, r j^(2/3:ℝ) ≤ r (Z.window.d+i) →
        let q := (W.stage (l^5):ℝ)^(-(23/32):ℝ)
        let M := if t then Y.mask j i else 1
        let S := Z.window.datedShell completedSectors (Y.U (2*d)) i
        ∀ m, ∀ᵐ k ∂volume, completedSectors.wave m (S (M v)) k ≠ 0 →
          BroadExterior c l d q (21*broadGridLevel c l d/20) I m k := by
  filter_upwards [broad_exterior_visible c C] with j₀ visible
  intro W η Z visible₀ Ec δ a Y hδ ha
  let w := Z.window
  obtain ⟨_,_,cap⟩ := broad_dated_cap Y.windows (profile_spec c).1
    (profile_edges c).1 (profile_edges c).2
  filter_upwards [broad_exterior_scales c W w.C₂,broad_exterior_grid_scale c,
    broad_meeting_late c (broad_grid_dated Y hδ ha) (eventually_ge_atTop (2*w.C₁*1000)),
    eventually_ge_atTop (1:ℝ)] with l scale slack late hl
  intro d hd hd' t j hj I test n v hv inside i hi q M S
  have hl₀ := zero_lt_one.trans_le hl
  have hd₀ := (show 0 < l^(99/100:ℝ)/4 by positivity).trans_le hd
  have hD : 0 ≤ 2*d := by positivity
  have hq : 0 < q := by
    have hs : 0 < 4*l*(l^2)⁻¹ := by positivity
    exact pos_of_mul_pos_right (hs.trans_le scale.1) (sq_nonneg _)
  have hIn : BroadInside c W l d I (M v) := by
    cases t
    · exact inside
    · exact inside.restrict (broad_mask_support Y j i v)
  obtain ⟨_,hEarly,hLate⟩ := scale.2 (radialDyad_one_le (w.d+i)) (w.stage i).1 (w.stage i).2
  rcases le_total (r (w.d+i)) (l^(55/100:ℝ)) with hSmall | hLarge
  · have hz : BroadHighCap (base c) (l^(-(56/100):ℝ)) 0 (M v) := by
      intro m
      filter_upwards [hIn m] with k hk σ hσ
      have hn : completedSectors.wave m (M v) k ≠ 0 := fun h => hσ (congrFun h σ)
      have hLeg := (hk hn).2.1
      apply le_of_eq
      exact Finset.sum_eq_zero fun a _ => ite_eq_right (not_lt_of_ge (hLeg a))
    have hZero : S (M v) = 0 := by
      apply norm_le_zero_iff.mp
      simpa only [zero_div,Real.zero_rpow (by norm_num : (3/2:ℝ) ≠ 0),mul_zero,zero_mul] using
        cap hD (le_refl (0:ℝ)) i (hEarly hSmall) hz
    intro m
    rw [hZero]
    filter_upwards [wave_zero completedSectors m] with k hz hne
    exact (hne hz).elim
  obtain ⟨hCost,hLeg,hSep⟩ := hLate hLarge
  obtain ⟨hWidth,hDate⟩ := late hd
  have hE := broad_shell_energy w (Y.U (2*d)) i (v := M v) hWidth
    (fun m => (hIn m).mono fun _ hk hne =>
      newton_colour_mono hd₀ (by norm_num : (1/2:ℝ) ≤ 3) (hk hne).1)
  have hV := visible Z.scheduled Z.start Y.windows hD i hl hd₀.le hLeg hSep (v := M v)
    (fun m => (hIn m).mono fun _ hk hne =>
      ⟨(hk hne).1,(hk hne).2.1,(hk hne).2.2.1⟩) hE
  have hS := broad_shell_square w (Y.U (2*d)) i (v := M v) (q := 4*q) hCost
    (fun m => (hIn m).mono fun _ hk hne => by
      rw [show 8*(4*q) = 32*q by ring]
      exact (hk hne).2.2.2.1)
  have hGrid (m : ℕ) : ∀ᵐ k ∂volume, completedSectors.wave m (S (M v)) k ≠ 0 →
      ∀ V ∈ I, (∑ a, V.indicator id (legEnergy c (l • k a))) ≤ 21*broadGridLevel c l d/20 := by
    cases t
    · exact Eventually.of_forall fun _ _ V hV => (Finset.notMem_empty V (test.2.1 rfl ▸ hV)).elim
    · have hGrid₀ := hDate j (hj rfl) hl₀ I test.1 n v hv
        (fun m => (inside m).mono fun _ hk hne => (hk hne).2.2.2.2) i hi hD m
      have hSlack := slack (e := d+d/4000) hd (by rw [add_sub_cancel_left,abs_of_pos (by positivity)])
      exact hGrid₀.mono fun _ hk hne V hV => (hk hne V hV).trans hSlack
  intro m
  filter_upwards [hV m,hS m,hE m,hGrid m] with k hVis hSquare hEnergy hG hne
  have hCap : (freeTotal c.hbar k).1 ≤ 4*l := by
    have h := (hEnergy hne).2
    change (freeTotal c.hbar k).1 ≤ d+4*(d/1000) at h
    linarith only [hd',hd₀,h]
  exact ⟨(hVis hne).1,(hVis hne).2,
    broad_exterior_square c hl₀ hq scale.1 k hCap
      (by rw [show 16*q = 4*(4*q) by ring]; exact hSquare hne),
    broad_grid_exterior c hl₀ I k (hG hne)⟩

end QG.Scalar.Dynamics.Radiation
