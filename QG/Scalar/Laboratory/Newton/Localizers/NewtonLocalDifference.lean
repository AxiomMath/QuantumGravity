import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourLeak
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRaw
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRecover
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalDomain

/-! Comparison of the local and interval generators on a moving column. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}

set_option maxHeartbeats 1600000 in
/-- Recover both generator values from the same finite-count column.
Only the central energy projection of the raw row difference is tested. -/
theorem newton_local_difference (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) {B₀ : ℝ} (hB₀ : 0 ≤ B₀)
    (G : Spectrum completedHilbert) (F : ℕ → Op completedHilbert)
    (hStep : ∀ n (v : completedHilbert.E), finiteCount (base c) n v →
      Graph G.operator v (F n v) ∧ ‖F n v‖ ≤ B₀*((n : ℝ)+1)*‖v‖) :
    ∀ᶠ d : ℝ in atTop,
      let E : Spectrum completedHilbert := (base c).F.energy
      ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
      ∀ {i : Bool} (D : Interval c s visible first stage (K i) near (T i) (2*C) A),
        NewtonColourForm c D.generator d →
      ∀ {n : ℕ} {δ ε : ℝ}, (n : ℝ) ≤ d^5 → 0 ≤ δ →
      ∀ v w : completedHilbert.E, E.P (newtonColourBand d 3) w = w →
        finiteCount (base c) n w → ‖v - w‖ ≤ δ →
        (let N : Spectrum completedHilbert := (base c).F.number
         ∀ k : ℕ, ‖v - N.P (Iic ((2^k * n : ℕ) : ℝ)) v‖ ≤ δ * (1/4 : ℝ)^k) →
        E.P (newtonColourBand d 4) (F n w) = F n w →
        ‖E.P (newtonColourBand d 10)
          (newtonColourRaw c s visible first stage (K i) (H i) near n w - F n w)‖ ≤ ε →
        ∃ y z, Graph G.operator v y ∧ Graph D.generator.operator v z ∧
          ‖y - z‖ ≤ 40 * (B₀ + 2*C) * ((n : ℝ)+1) * δ + (d^4)⁻¹ * ‖w‖ + ε := by
  have hC' : 0 ≤ 2*C := by positivity
  have hDomain (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      ∃ y, Graph G.operator v y ∧ ‖y‖ ≤ B₀*((n : ℝ)+1)*‖v‖ :=
    ⟨F n v, hStep n v hv⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ), newton_colour_leak c hC'] with d hd hLeak
  intro E A hA hInside i D form n δ ε hn hδ v w hw₃ hCount hErr hTail hF hResidual
  let Q := E.P (newtonColourBand d 4)
  let P := E.P (newtonColourBand d 10)
  let R := newtonColourRaw c s visible first stage (K i) (H i) near n w
  have hw : E.P A w = w := (congrArg (E.P A) hw₃.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc hA
      ((newton_colour_mono hd (by norm_num : (3 : ℝ) ≤ 4)).trans hInside) w).trans hw₃)
  obtain ⟨m, hm, _⟩ := D.cutoffs
  obtain ⟨z, hz, hRecover⟩ := newton_colour_recover D hC' hA hm hδ v w hw hCount hErr hTail
  rw [newton_colour_read installed pos i hCount] at hRecover
  obtain ⟨y, hy, hLocal⟩ := newton_local_domain c G hB₀ hDomain hδ v w hCount hErr hTail
  have hLocalErr := hLocal (F n w) (hStep n w hCount).1
  have hwEnergy : boundedEnergy (base c) m w := (congrArg (E.P (Iic m)) hw.symm).trans
    ((outer_projection_of_subset E hA measurableSet_Iic hm w).trans hw)
  have hRow : Graph D.generator.operator w (E.P A R) := by
    have h := D.series ⌈m⌉₊ n w (boundedEnergy_mono (Nat.le_ceil m) hwEnergy) hCount
    change Graph D.generator.operator w
      (E.P A (newtonColourSeries c s visible first stage (K i) near (T i) n (E.P A w))) at h
    rw [hw, newton_colour_read installed pos i hCount] at h
    exact h
  have hOff : ‖E.P A R - Q (E.P A R)‖ ≤ (d^4)⁻¹ * ‖w‖ :=
    hLeak D hA form hn hw₃ hCount hRow
  have hSmall (u : completedHilbert.E) {X : Set ℝ} (hX : MeasurableSet X)
      (hSub : newtonColourBand d 4 ⊆ X) : Q (E.P X u) = Q u := by
    change (Q * E.P X) u = _
    dsimp only [Q]
    have hBand : MeasurableSet (newtonColourBand d 4) := measurableSet_Icc
    rw [← E.inter _ _ hBand hX, inter_eq_left.mpr hSub]
  have hMid : ‖Q (E.P A R) - F n w‖ ≤ ε := by
    calc
      _ = ‖Q (R - F n w)‖ := by
        rw [hSmall R hA hInside, map_sub, show Q (F n w) = F n w from hF]
      _ = ‖Q (P (R - F n w))‖ := congrArg norm
        (hSmall (R - F n w) measurableSet_Icc (newton_colour_mono hd (by norm_num : (4 : ℝ) ≤ 10))).symm
      _ ≤ ‖P (R - F n w)‖ := (fromSpectral E).toEvents.contract measurableSet_Icc _
      _ ≤ ε := hResidual
  have hFinite : ‖E.P A R - F n w‖ ≤ (d^4)⁻¹ * ‖w‖ + ε :=
    (norm_sub_le_norm_sub_add_norm_sub _ (Q (E.P A R)) _).trans (add_le_add hOff hMid)
  have hInterval : ‖z - F n w‖ ≤ 40 * (2*C) * ((n : ℝ)+1) * δ + ((d^4)⁻¹ * ‖w‖ + ε) :=
    (norm_sub_le_norm_sub_add_norm_sub _ (E.P A R) _).trans (add_le_add hRecover hFinite)
  refine ⟨y, z, hy, hz, ?_⟩
  calc
    ‖y - z‖ ≤ ‖y - F n w‖ + ‖z - F n w‖ := by
      rw [norm_sub_rev z (F n w)]
      exact norm_sub_le_norm_sub_add_norm_sub _ (F n w) _
    _ ≤ 40 * B₀ * ((n : ℝ)+1) * δ + (40 * (2*C) * ((n : ℝ)+1) * δ + ((d^4)⁻¹ * ‖w‖ + ε)) :=
      add_le_add hLocalErr hInterval
    _ = _ := by ring

end QG.Scalar.Laboratory
