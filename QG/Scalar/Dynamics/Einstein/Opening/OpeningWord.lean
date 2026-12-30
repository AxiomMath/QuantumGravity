import QG.Scalar.Dynamics.Einstein.Opening.OpeningTail
import QG.Scalar.Dynamics.Einstein.Opening.OpeningFlat
import QG.Scalar.Fields.Newton.Activation.NewtonSelectedRadial
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial

/-! The inverse occupied pair, conversion and the two physical
roundings on the same entry of the selected regular word. -/

noncomputable section
open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Witness Scattering Fields QG.Spectral QG.Approximation
open QG.Scalar.Integration.RegisteredNearby QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredContinuation
open QG.Geometry (freeEnergy einsteinChart)
open Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2900000

/-- The opening just after the two colours and their local correction. -/
def turnLaunch (c : Constants) (V : Unitary completedHilbert completedHilbert)
    (L : ℝ) (z : Label) : completedHilbert.E :=
  V ((lateShear c).W completedSectors whiteBasis (L • dilate L (amplitude c.hbar z))
    (completedSectors.scaling L completedSectors.vac))

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {U : Canonical.UpperClock.Data S.design
      (physicalReserveData S.core.fullSignedRealization S.blocks (trialPhysicalLogCutoff c) S.reserve)}
    {n j₀ visible : ℕ} {η δ : ℝ} {cube : WickVertexCubeFamily n}
    {Z : Choice c cube 25 η j₀ S.design.windows}
    {Y : NewtonRows Z visible S.fit.region.carrierStart δ S.blocks.a}
    {motion : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {s : Schedule} {first : ℕ}
    {D₀ D₁ : ℕ → ℝ} {shell : ℕ → Op completedHilbert}
    (word : PhysicalWord S Y motion s first D₀ D₁ shell)
    {q : ℕ → ℕ} {ℓ : ℕ → ℝ} {C : ℝ}
    (trial : ChosenTrial S.fit completedSectors q ℓ C)
    (rad : PhysicalRadialBounds S.low U)

set_option quotPrecheck false in
local notation "Zg" => (Z.regular (word.U₀.inverse.trans word.Ug)).map
local notation "Q" => outerWord word.U₀ word.Ug word.Sa word.Ss word.R
set_option quotPrecheck false in
local notation "E₀" => (completedSectors.fock c.hbar).energy

include trial in
/-- Uniform small-strength comparison for the actual calibrated clock.
The regular comparison is used once, before the three final factors.
No information on the change of the clock gradient is required. -/
theorem opening_word_graph (F : FactorFamily (elementaryBoundary c))
    (hf : F.radial = RadialRegistration.factor S.core rad) (o : OperatingData completedHilbert)
    (ha : S.blocks.a ≤ openingScaleCap c) (hU : U.fit = S.fit)
    {m : ℕ} (z : Fin m → Label) {ε : ℝ} (hε : 0 < ε) :
    let pulse : Unitary completedHilbert completedHilbert := (delayCanonicalPulse S.core.fullSignedPackets A S.design
      (trialPhysicalLogCutoff c)).apply
    ∃ τ > (0:ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ Submodule.span ℝ (range z),
      freeEnergy u = 1 → ∀ {b : ℝ}, 0 < b → b ≤ τ → L^(-1/10000:ℝ) ≤ (b/2)^2 →
      ∀ {g : Amp}, Amplitude g → (∀ j, Amplitude (weightAmp (labelWeight j) g)) →
      2/b * normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/10000:ℝ) →
      xNorm 2 (toEnergy c g) ≤ τ → normAmp (toEnergy c g - energyData c (b • u)) ≤ τ*b →
      ∀ {v : completedHilbert.E}, (E₀).graphBound 16 v (L^(1/8:ℝ)) →
        ‖turnLaunch c Zg L (b • u) -
          completedSectors.scaling L (completedSectors.displacement (L • g) v)‖ ≤ L^(-4/5:ℝ) →
        ∃ (d : ℝ) (w y : completedHilbert.E), |d - (einsteinChart c).energy (b • u)| ≤ ε*b^2 ∧
          ‖pulse (turnLaunch c (Z.regular Q).map L (b • u)) - w‖ ≤ L^(-3/4:ℝ) ∧
          Graph (U.fit.flat.mult fun p => ((p.1 - L*d : ℝ) : ℂ)) w y ∧ ‖y‖ ≤ L^(1/4:ℝ) := by
  intro pulse
  let R := Canonical.RadialProduct.assemble S.low U rad.mass rad.above rad.outside rad.shift
    (f := RadialRegistration.factors F (RadialRegistration.operating S.core o)) (congrArg FactorMap.map hf)
  have hFlat : U.fit.flat = trial.trial.joint := by rw [hU,trial.resolution]
  obtain ⟨τ,hτ,price⟩ := opening_flat R trial.stages trial.trial completedSectors ha
    trial.controls trial.positive trial.unbounded trial.width rfl hFlat trial.cost z hε
  refine ⟨min τ 1,lt_min hτ zero_lt_one,?_⟩
  filter_upwards [price,opening_physical_soft_tail word,eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/20)).eventually_ge_atTop (2:ℝ)]
    with L graph tail hL hTwo
  intro u hu hUnit b hb hSmall hFloor g hg hw h₁₇ hSize hNear v hv hChange
  have hL₀ := zero_lt_one.trans_le hL
  have hPrice := graph u hu hUnit hb (hSmall.trans (min_le_left _ _)) hFloor hg hw h₁₇
    (hSize.trans (min_le_left _ _)) (hNear.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hb.le))
  obtain ⟨he,d,hd,read⟩ := hPrice
  obtain ⟨off,y,hy,hCost⟩ := read hv
  let w := completedSectors.scaling L (completedSectors.displacement (L • g) v)
  let V : Unitary completedHilbert completedHilbert :=
    (word.Sa.map.trans word.Ss.map).symm.trans word.R.map.symm
  have hv' : (E₀).graphBound 16 v (L^(1/4:ℝ)) :=
    ⟨hv.choose,hv.choose_spec.1,hv.choose_spec.2.trans
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))⟩
  have hg' := (amplitude_norm_of_X (QG.Scalar.Laboratory.newton_energy_label c 2 hg (hw 3)).1).1
  have hW : normAmp (weightAmp (labelWeight 17) g) ≤ L^(1/4:ℝ) := calc
    _ ≤ 2/b * normAmp (weightAmp (labelWeight 17) g) := le_mul_of_one_le_left
      (Real.sqrt_nonneg _) ((one_le_div hb).mpr ((hSmall.trans (min_le_right _ _)).trans (by norm_num)))
    _ ≤ _ := h₁₇.trans (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
  have hV : ‖V w - w‖ ≤ L⁻¹ := tail hg hw hg' he hW hv' off
  refine ⟨d,pulse w,y,hd,?_,hy,hCost⟩
  change ‖pulse (V (turnLaunch c Zg L (b • u))) - pulse w‖ ≤ _
  rw [← map_sub, pulse.norm_map]
  have hInv : L⁻¹ ≤ L^(-4/5:ℝ) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V w) _).trans ?_
  rw [← map_sub, V.norm_map]
  exact (add_le_add hChange (hV.trans hInv)).trans (by
    rw [← two_mul]
    exact (mul_le_mul_of_nonneg_right hTwo (Real.rpow_nonneg hL₀.le _)).trans_eq
      (by rw [← Real.rpow_add hL₀]; norm_num))

end QG.Scalar.Dynamics.Einstein
