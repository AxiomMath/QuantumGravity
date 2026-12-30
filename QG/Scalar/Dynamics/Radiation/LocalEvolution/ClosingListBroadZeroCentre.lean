import QG.Scalar.Dynamics.Radiation.Profiles.BroadColourUniform
import QG.Scalar.Dynamics.Radiation.LocalEvolution.LargeBroadContactZero

/-! The vacuum centre and its label estimates along arbitrary signed dates. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel ScalarModel.BH Boson Fields Scattering QG.Spectral
open QG.Canonical.RadialDelay (Windows legEnergy)
open QG.Scalar.Geometry (x_zero xNorm_zero)

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ}

set_option quotPrecheck false in
local notation "EnergyCore" => movingEnergyCore (completedSectors.fock c.hbar).energy

private theorem broad_toAmp_zero (c : Constants) : toAmp c 0 = 0 := by
  funext k
  simp [toAmp, weightedAmp]

private theorem broad_weightAmp_zero (w : Space3 → ℝ) : weightAmp w (0 : Amp) = 0 := by
  funext k
  exact smul_zero _

private theorem broad_linear_zero {Q : Module.End ℂ EnergyCore} {g : Amp}
    (h : BroadLinearPart c 0 Q 0 g) (hg : g =ᵐ[volume] 0) : Q = 0 := by
  let S := completedSectors
  have hDisp (s : ℝ) : S.displacement (s • g) = S.displacement 0 := by
    refine S.displacement_congr (line_valid h.1 s) zero_amplitude (hg.mono ?_)
    intro k hk
    simp only [Pi.smul_apply, hk, Pi.zero_apply, smul_zero]
  apply LinearMap.ext
  intro v
  apply Subtype.ext
  change (Q v).1 = 0
  obtain ⟨G, u, hG, hu, hEq⟩ := h.2 v
  have hZero : Graph G.operator v.1 0 := by
    apply (hG.2 v.1 0).mp
    change HasDerivAt (fun s => S.displacement (s • g) v.1) _ _
    simpa only [hDisp, S.displacement_zero, smul_zero] using hasDerivAt_const (0 : ℝ) v.1
  have hu0 := graphUnique hu hZero
  have hScale : (-1 / c.hbar : ℝ) ≠ 0 := div_ne_zero (by norm_num) c.quantum.ne'
  simp only [LinearMap.zero_apply, ZeroMemClass.coe_zero, zero_sub, hu0, zero_smul,
    add_zero] at hEq
  exact neg_eq_zero.mp ((smul_eq_zero.mp hEq).resolve_left hScale)

theorem broad_zero_centre (C : WickVertexCubeFamily N) (w : SplittingWindows N c)
    (δ a : ℝ) (j : ℕ) (b : Bool) {l : ℝ} (hl : 1 ≤ l) (t : ℝ) :
    ∃ g : ℝ → Amp, BroadColourCentre C w δ a j b l t 0 g 0 ∧
      ∀ s, BroadQuadratic C w δ a j b hl (f := 0) zero_amplitude 0 (g s) 0 := by
  have hf : Amplitude (toAmp c (0 : Amp)) := by
    simpa only [broad_toAmp_zero] using zero_amplitude
  have hExists : ∃ α g Q, BroadQuadratic C w δ a j b hl (f := 0) zero_amplitude α g Q := by
    simpa only [broad_toAmp_zero] using broad_quadratic C w δ a j b hl x_zero hf
  obtain ⟨α, g, Q, hSymbol, P, hContact, hLinear⟩ := hExists
  obtain ⟨rfl, hg⟩ := broad_symbol_zero C w δ a j b hl hSymbol
  have hP := broad_contact_zero C w δ a j b hl hContact
  subst P
  have hQ := broad_linear_zero hLinear hg
  subst Q
  have hWeightedSymbol : BroadSymbol C w δ a j b hl hf 0 g := by
    simpa only [broad_toAmp_zero] using hSymbol
  have hgW := (hWeightedSymbol.weight x_zero 1).2
  have hgLp : ampLp g = 0 := (ampLp_congr hLinear.1 zero_amplitude hg).trans ampLp_zero
  have hgWLp : ampLp (weightAmp (labelWeight 1) g) = 0 := by
    refine (ampLp_congr hgW zero_amplitude (hg.mono ?_)).trans ampLp_zero
    intro k hk
    simp only [weightAmp, hk, Pi.zero_apply, smul_zero]
  have hLabel (s : ℝ) : broadLabel c l 0 s = 0 := by
    simp only [broadLabel, Pi.zero_apply, broad_toAmp_zero, smul_zero]
  refine ⟨fun _ => g, ?_, fun _ => ⟨hSymbol, 0, hContact, hLinear⟩⟩
  refine ⟨fun _ => hf, fun _ _ => ⟨x_zero, hl, hWeightedSymbol⟩,
    continuous_const.continuousOn, continuous_const.continuousOn, ?_, ?_, ?_⟩
  · intro s _
    simp only [hLabel, ampLp_zero, hgLp]
    exact hasDerivAt_const s 0
  · intro s _ q
    simpa only [hLabel, sub_self, broad_weightAmp_zero] using zero_amplitude
  · intro s _
    simp only [hLabel, sub_self, broad_weightAmp_zero, ampLp_zero, hgWLp]
    exact hasDerivAt_const s 0

theorem broad_zero_labels (c : Constants) (W : Windows) {L : ℕ → ℝ}
    (hL : Tendsto L atTop atTop) (t : ℝ) : BroadColourLabels c W L t 0 := by
  intro φ hφ s _
  change BroadLabels c (L ∘ φ) 0 ∧ BroadIntervals c W (L ∘ φ) 0 ∧
    ∀ᶠ n in atTop, BroadInfrared (L (φ n)) (toAmp c 0)
  have hNonneg := (hL.comp hφ).eventually_ge_atTop (0 : ℝ)
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · exact .of_forall fun _ => ⟨x_zero, by simpa only [Pi.zero_apply, broad_toAmp_zero]
        using zero_amplitude⟩
    · exact ⟨0, fun _ => le_rfl, .of_forall fun _ m => (xNorm_zero m).le⟩
    · simpa only [Pi.zero_apply, xNorm_zero] using
        (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0))
    · filter_upwards [hNonneg] with n hn
      simpa only [Pi.zero_apply, broad_toAmp_zero, normAmp_zero] using
        Real.rpow_nonneg hn (1/20000 : ℝ)
  · refine .of_forall fun n lo hi _ _ _ _ => ?_
    change normAmp (((legEnergy c) ⁻¹' Icc lo hi).indicator (0 : Amp)) ≤
      1 / (1 + (W.stage (L (φ n)) : ℝ)) ^ 4
    have hIndicator : ((legEnergy c) ⁻¹' Icc lo hi).indicator (0 : Amp) = 0 := by
      funext k
      simp [Set.indicator]
    rw [hIndicator, normAmp_zero]
    positivity
  · filter_upwards [hNonneg] with n hn
    simpa only [BroadInfrared, broad_toAmp_zero, broad_weightAmp_zero, normAmp_zero,
      Function.comp_apply] using
      And.intro zero_amplitude (Real.rpow_nonneg hn (1/2 : ℝ))

end QG.Scalar.Dynamics.Radiation
