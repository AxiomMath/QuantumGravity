import QG.Scalar.Dynamics.Einstein.Opening.OpeningLoadEnergy
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGraph
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRestoration
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalDomain

/-! Comparison of the local and interval generators at the moving energy floor. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Recognition Scattering QG.Spectral
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open Scattering.RadialRegistration (base)
open QG.Scalar.Laboratory
open private colour_recovery_cost from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourGraph
open private ceil_price from QG.Scalar.Laboratory.Newton.Localizers.NewtonColourRates
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {T : Bool → ℕ → Op completedHilbert} {C B : ℝ}
    {V : Unitary completedHilbert completedHilbert}

set_option maxHeartbeats 1600000 in
/-- The energy threshold for the finite-count comparison is uniform
over the local generator and row family. -/
private theorem opening_local_difference (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ d : ℝ in atTop, ∀ (G : Spectrum completedHilbert) (F : ℕ → Op completedHilbert),
      (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
        Graph G.operator v (F n v) ∧ ‖F n v‖ ≤ B₀*((n : ℝ)+1)*‖v‖) →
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
  filter_upwards [eventually_gt_atTop (0 : ℝ), newton_colour_leak c hC'] with d hd hLeak
  intro G F hStep E A hA hInside i D form n δ ε hn hδ v w hw₃ hCount hErr hTail hF hResidual
  have hDomain (n : ℕ) (v : completedHilbert.E) (hv : finiteCount (base c) n v) :
      ∃ y, Graph G.operator v y ∧ ‖y‖ ≤ B₀*((n : ℝ)+1)*‖v‖ :=
    ⟨F n v, hStep n v hv⟩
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


set_option maxHeartbeats 1800000 in
/-- The corrected finite column from a nearby incident vector controls the
difference of the generator values on the full displaced input. -/
theorem opening_generator_difference (installed : FromRows c s visible first stage K H near T C B V)
    (pos : Position c first near) (hC : 0 ≤ C) {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {f : Amp}, Amplitude f →
      (∀ j, Amplitude (weightAmp (labelWeight j) f)) →
      Amplitude (toEnergy c f) → L^(-1/100 : ℝ) ≤ normAmp (toEnergy c f)^2 →
      normAmp (weightAmp (labelWeight 17) f) ≤ L^(1/4 : ℝ) →
      ∀ {d : ℝ}, L^(99/100 : ℝ) ≤ d → |L * normAmp (toEnergy c f)^2 - d| ≤ d/1000 →
      ∀ {A : Set ℝ}, MeasurableSet A → newtonColourBand d 4 ⊆ A →
      ∀ {i : Bool} (D : Interval c s visible first stage (K i) near (T i) (2*C) A),
        NewtonColourForm c D.generator d →
      ∀ (G : Spectrum completedHilbert) (F : ℕ → Op completedHilbert),
        (∀ n (v : completedHilbert.E), finiteCount (base c) n v →
          Graph G.operator v (F n v) ∧ ‖F n v‖ ≤ B₀*((n : ℝ)+1)*‖v‖) →
      ∀ {v : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v (L^(1/4 : ℝ)) →
      ∀ {v' : completedHilbert.E},
        (completedSectors.jointEnergy c.hbar 1).graphBound 16 v' (L^(1/4 : ℝ)) →
        ‖v - v'‖ ≤ (L^8)⁻¹ →
      let w := newtonColourInput c L f v'
      let U := (completedSectors.displacement (L • f)).trans (completedSectors.scaling L)
      let E : Spectrum completedHilbert := (base c).F.energy
      E.P (newtonColourBand d 4) (F ⌈L^4⌉₊ w) = F ⌈L^4⌉₊ w →
      NewtonColourCorrection c s visible stage (K i) (H i) near d ⌈L^4⌉₊ w (F ⌈L^4⌉₊)
        (L^(-31/32 : ℝ)/8) →
      ∃ y z, Graph G.operator (U v) y ∧ Graph D.generator.operator (U v) z ∧
        ‖y - z‖ ≤ 3 * L^(-31/32 : ℝ) := by
  obtain ⟨d₀, hLocal⟩ := eventually_atTop.mp (opening_local_difference installed pos hC hB₀)
  obtain ⟨r₀, hRestore⟩ := eventually_atTop.mp (newton_colour_restore c s first)
  filter_upwards [opening_colour_input (c := c), eventually_ge_atTop (1 : ℝ),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 99/100)).eventually_ge_atTop (max d₀ r₀),
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 19/20)).eventually_ge_atTop 3,
    eventually_ge_atTop (240 * ((3/2) * (B₀ + 2*C)))] with L hCut hL hStart hCountScale hRecoverScale
  intro f hf hWeights hfEnergy he h₁₇ d hLower hDrift A hA hInside i D form G F hStep
    v hv v' hv' hNear w U E hF hCorrection
  have hL₀ := zero_lt_one.trans_le hL
  have hd₀ : 0 < d := (Real.rpow_pos_of_pos hL₀ _).trans_le hLower
  obtain ⟨_, _, _, _, hTail⟩ := hCut hf hWeights hfEnergy he h₁₇ hv
  obtain ⟨hFixed, hCount, hNorm, hErr, _⟩ := hCut hf hWeights hfEnergy he h₁₇ hv'
  have hInputError : ‖U v - w‖ ≤ 3 * (L^8)⁻¹ := calc
    _ ≤ ‖U v - U v'‖ + ‖U v' - w‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖v - v'‖ + ‖U v' - w‖ := by rw [← map_sub, LinearIsometryEquiv.norm_map]
    _ ≤ (L^8)⁻¹ + 2 * (L^8)⁻¹ := add_le_add hNear hErr
    _ = _ := by ring
  have hTailPrice (k : ℕ) : 2 * (L^8)⁻¹ * (1/4 : ℝ)^k ≤ 3 * (L^8)⁻¹ * (1/4 : ℝ)^k := by
    gcongr
    norm_num
  have hSub : newtonColourBand (L * normAmp (toEnergy c f)^2) 1 ⊆ newtonColourBand d 3 := by
    obtain ⟨hLo, hHi⟩ := abs_le.mp hDrift
    exact Icc_subset_Icc (by linarith only [hLo, hd₀]) (by linarith only [hHi, hd₀])
  have hw₃ : E.P (newtonColourBand d 3) w = w := (congrArg (E.P (newtonColourBand d 3)) hFixed.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc hSub w).trans hFixed)
  let P := E.P (newtonColourBand d 10)
  have hw₁₀ : P w = w := (congrArg P hw₃.symm).trans
    ((outer_projection_of_subset E measurableSet_Icc measurableSet_Icc
      (newton_colour_mono hd₀ (by norm_num : (3 : ℝ) ≤ 10)) w).trans hw₃)
  have hResidual := hRestore d ((le_max_right d₀ r₀).trans (hStart.trans hLower))
    (by positivity : 0 ≤ L^(-31/32 : ℝ)/8) hw₁₀ hCorrection
  have hCountPrice : (⌈L^4⌉₊ : ℝ) ≤ d^5 := calc
    _ ≤ 3 * L^4 := (le_add_of_nonneg_right zero_le_one).trans (ceil_price (one_le_pow₀ hL))
    _ ≤ L^(19/20 : ℝ) * L^4 := mul_le_mul_of_nonneg_right hCountScale (by positivity)
    _ = (L^(99/100 : ℝ))^5 := by
      rw [← Real.rpow_natCast L 4, ← Real.rpow_add hL₀, ← Real.rpow_mul_natCast hL₀.le]
      norm_num
    _ ≤ d^5 := pow_le_pow_left₀ (by positivity) hLower 5
  obtain ⟨y, z, hy, hz, hDiff⟩ :=
    hLocal d ((le_max_left d₀ r₀).trans (hStart.trans hLower)) G F hStep hA hInside D form
      hCountPrice (by positivity : 0 ≤ 3 * (L^8)⁻¹) (U v) w hw₃ hCount hInputError
      (fun k => (hTail k).trans (hTailPrice k)) hF hResidual
  have hwN : ‖w‖ ≤ L := by
    obtain ⟨z₀, hz₀, hz₀N⟩ := hv'
    obtain ⟨u, hu, huN⟩ := powerMono (completedSectors.joint_nonnegative c.quantum zero_le_one)
      (by norm_num : (0 : ℝ) ≤ 16) hz₀
    rw [← (powerZero _ _ _).mp hu] at huN
    exact hNorm.trans (huN.trans (hz₀N.trans
      ((Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (1/4 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one L))))
  have hd4 : L^2 ≤ d^4 := calc
    L^2 = L^(2 : ℝ) := (Real.rpow_two _).symm
    _ ≤ L^((99/100 : ℝ)*(4 : ℕ)) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
    _ = (L^(99/100 : ℝ))^4 := Real.rpow_mul_natCast hL₀.le _ _
    _ ≤ d^4 := pow_le_pow_left₀ (by positivity) hLower 4
  have hLeakCost : (d^4)⁻¹ * ‖w‖ ≤ L⁻¹ := calc
    _ ≤ (L^2)⁻¹ * L :=
      mul_le_mul (inv_anti₀ (by positivity) hd4) hwN (norm_nonneg _) (by positivity)
    _ = _ := by field_simp
  have hRecoverCost : 40 * (B₀ + 2*C) * ((⌈L^4⌉₊ : ℝ) + 1) * (3 * (L^8)⁻¹) ≤ L⁻¹ := by
    convert colour_recovery_cost (by positivity : 0 ≤ (3/2) * (B₀ + 2*C)) hL hRecoverScale using 1
    ring
  have hDecay : L⁻¹ ≤ L^(-31/32 : ℝ) := by
    have hInv : L^(-1 : ℝ) = L⁻¹ := by rw [Real.rpow_neg hL₀.le, Real.rpow_one]
    exact hInv.ge.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  refine ⟨y, z, hy, hz, hDiff.trans ?_⟩
  linarith only [hRecoverCost, hLeakCost, hDecay, Real.rpow_nonneg hL₀.le (-31/32 : ℝ)]

end QG.Scalar.Dynamics.Einstein
