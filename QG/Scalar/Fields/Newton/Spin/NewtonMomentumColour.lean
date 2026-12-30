import QG.Scalar.Fields.Newton.Spin.NewtonWickCentre
import QG.Scalar.Fields.Newton.Spin.NewtonMomentumSmall
import QG.Scalar.Laboratory.Newton.Localizers.NewtonRayOpening
import QG.Scalar.Scattering.Radial.RadialSelection

/-! The signed Wick centre and the fitted tail of the very same opening. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Boson Recognition Scattering Canonical Witness
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Geometry.Dirichlet (amplitude_norm_of_X)

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private theorem energy_X_two (c : Constants) {f : Amp}
    (hE : Amplitude (toEnergy c f)) (h₃ : Amplitude (weightAmp (labelWeight 3) f)) :
    X 2 (toEnergy c f) := by
  have hWeight : Continuous (fun k : Space3 => bracket k ^ 2) := by
    unfold bracket
    fun_prop
  refine ⟨fun i => (((h₃.1 i).norm).const_mul (Real.sqrt c.hbar)).mono' ?_ ?_, ?_⟩
  · exact hWeight.aestronglyMeasurable.smul (hE.1 i).aestronglyMeasurable
  · filter_upwards with k
    change ‖bracket k ^ 2 • (Real.sqrt (c.hbar * ‖k‖) • f k i)‖ ≤
      Real.sqrt c.hbar * ‖(labelWeight 3 k : ℂ) • f k i‖
    rw [norm_smul, norm_smul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _),
      Real.norm_of_nonneg (Real.sqrt_nonneg _),
      Real.norm_of_nonneg (show 0 ≤ labelWeight 3 k by unfold labelWeight; positivity),
      ← mul_assoc _ _ ‖f k i‖, ← mul_assoc _ _ ‖f k i‖]
    exact mul_le_mul_of_nonneg_right (CarrierLabels.phaseBound c 2 k) (norm_nonneg _)
  · filter_upwards [hE.2] with k hk
    exact screen_smul (bracket k ^ 2 : ℝ) hk

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}

private theorem endpoint {b L p A D : ℝ} {x y : Amp}
    (pair : QG.Scalar.Laboratory.NewtonColourPair c s visible stage K H near false b L p A D x y) :
    Amplitude y ∧ (∀ j, Amplitude (weightAmp (labelWeight j) y)) ∧
      X 2 (toEnergy c y) ∧ normAmp (weightAmp (labelWeight 17) y) ≤ L^(1/4:ℝ) := by
  obtain ⟨_,g,_,_,_,_,hy,_,_,_,_,hg⟩ := pair
  obtain ⟨hw,hE,_,h₁₇,_⟩ := hg.2.2 1 right_mem_uIcc
  rw [← hy]
  exact ⟨hg.1 1,hw,energy_X_two c hE (hw 3),h₁₇⟩

/-- The global motion on each nonzero momentum load. The final fitted
label is used in both the projected column and the physical energy. -/
def NewtonMomentumColour (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) : Prop :=
  ∀ a : Test, HasCompactSupport a → a ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    let z := α • momentumPulse a
    ∃ (f : ℝ → Amp) (p θ b : ℝ), 320 ≤ p ∧ 0 < θ ∧ 0 < b ∧
      Tendsto (fun L => xNorm 2 (toEnergy c (f L) - energyData c z)) atTop (𝓝 0) ∧
      ∀ᶠ L : ℝ in atTop,
        normAmp (weightAmp (labelWeight 2) (f L)) ≤ L^(1/1024:ℝ) ∧
        QG.Scalar.Laboratory.NewtonColourPair c s visible stage K H near false b L p
          ((1+L^θ)^p) (L^(1/4:ℝ)) (amplitude c.hbar z) (f L)

/-- The actual three-factor product meets the opening test on the selected upper fit. Both
the scalar and the graph projection use the endpoint of the second global arc. -/
theorem newton_momentum_colour {A : CollisionData} (S : RadialRegistration.Selection c A)
    {β ℓ : ℕ → ℝ} {C₀ : ℝ} (P : EinsteinStages S.fit.region β ℓ C₀)
    (hP : P.controls) (hC₀ : 0 < C₀) (hβ : Tendsto β atTop atTop) (hℓ : Tendsto ℓ atTop atTop)
    (hCost : ∀ᶠ r in atTop,
      newtonWickCost c S.blocks.a β ℓ (S.design.windows.stage r) ≤ r)
    (hSmall : newtonOpeningBudget c * Real.sqrt S.blocks.a ≤ min 1 P.b₀)
    {D : Bool → QG.Scalar.Laboratory.NewtonLocalGroup c} {Zg : Unitary completedHilbert completedHilbert}
    (opening : ∀ {b : ℝ}, 0 < b → ∀ x : Amp, ∀ᶠ L : ℝ in atTop, ∀ {p θ : ℝ} {y : Amp}, 320 ≤ p →
      let E := completedSectors.jointEnergy c.hbar 1
      let U (z : Amp) := (completedSectors.displacement (L • z)).trans (completedSectors.scaling L)
      QG.Scalar.Laboratory.NewtonColourPair c s visible stage K H near false b L p
        ((1+L^θ)^p) (L^(1/4:ℝ)) x y →
      ∀ v, E.P (Iic (L^θ)) v = v → ‖v‖ ≤ 1 →
        QG.Scalar.Laboratory.NewtonRayPosition c s visible first stage K near D L x v →
        let u := (U y).symm (Zg (U x v))
        ‖u - E.P (Iic (L^(1/256:ℝ))) u‖ ≤ L^(-(7/8):ℝ))
    (paths : NewtonMomentumColour c s visible stage K H near)
    (position : ∀ a : Test, HasCompactSupport a → a ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
      let z := α • momentumPulse a
      ∀ᶠ L : ℝ in atTop,
        let E := completedSectors.jointEnergy c.hbar 1
        ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 → E.graphBound 16 v (L^(1/4:ℝ)) →
          QG.Scalar.Laboratory.NewtonRayPosition c s visible first stage K
            near D L (amplitude c.hbar z) v) :
    QG.Scalar.Laboratory.NewtonMomentumWick S.design P completedSectors Zg
      (QG.Geometry.einsteinChart c).energy := by
  intro a ha hn
  filter_upwards [newton_momentum_small c S.fit.region.a_pos hn, paths a ha hn,
    position a ha hn] with α hα path localTest
  intro z
  obtain ⟨f,p,θ,b,hp,hθ,hb,hl,hF⟩ := path
  obtain ⟨hz,hSmallZ,hpos,hY⟩ := hα
  have hf := hF.mono fun _ h => endpoint h.2
  have hX := CarrierLabels.smoothLabels c z 2
  have hCentre := newton_wick_centre S.design P completedSectors rfl hP hC₀ hβ hℓ
    hCost hSmall hz hSmallZ hpos hY f hf hl
  have hNear := (newton_centre_limit c hX hY f (hf.mono fun _ h => h.2.2.1) hl).1
  refine ⟨{energyData c z},?_,by rw [image_singleton]; exact isCompact_singleton,θ,hθ,?_⟩
  · rintro q hq
    rw [mem_singleton_iff.mp hq]
    exact ⟨(amplitude_norm_of_X hX).1,hpos⟩
  intro η hη
  filter_upwards [hF,hf,hCentre η hη,hNear.eventually_le_const hη,localTest,
    eventually_ge_atTop (1:ℝ),
    opening hb (amplitude c.hbar z)] with L hArc hEnd hW he test hL hMove
  refine ⟨f L,hEnd.1,hEnd.2.1,(amplitude_norm_of_X hEnd.2.2.1).1,
    ⟨_,mem_singleton _,he⟩,hEnd.2.2.2,hArc.1,hW,?_⟩
  intro U W E v hv hvN
  have hInput := QG.Scalar.Laboratory.newton_ray_incident hL
    (by linarith only [hp] : 17 ≤ p) le_rfl hArc.2
  obtain ⟨hv',hvG⟩ := hInput.2.2.2.2 hv hvN
  exact hMove hp hArc.2 v hv hvN (test v hv' hvN hvG)

end QG.Scalar.Fields
