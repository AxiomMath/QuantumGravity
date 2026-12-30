import QG.Scalar.Fields.Newton.Spin.NewtonMomentumColour
import QG.Scalar.Laboratory.Newton.Flow.NewtonBandValue
import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourFloor
import QG.Scalar.Laboratory.Newton.Shear.NewtonInfraredLabel

/-! The incident momentum ray fixes the energy floor for the whole
opening. Choose one actual endpoint for each large real scale, with
the graph order and opening band fixed before the tolerance. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields
open QG.Scalar.Geometry (xNorm_nonneg)
open private endpoint from QG.Scalar.Fields.Newton.Spin.NewtonMomentumColour

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000

/-- At fixed graph order and incident exponent it suffices to find
a pair separately for each accuracy and each sufficiently large L.
The only label bound here is on the zeroth, infrared weight. -/
def NewtonMomentumArcs (c : Constants) (s : Schedule) (visible : ℕ) (stage : ℕ → ℕ)
    (K H : Bool → ℕ → ℕ → Op completedHilbert) (near : ℕ → Op completedHilbert) : Prop :=
  ∀ a : Test, HasCompactSupport a → a ≠ 0 → ∀ᶠ α : ℝ in 𝓝[>] 0,
    let z := α • momentumPulse a
    ∃ p ≥ (320:ℝ), ∃ θ > (0:ℝ), ∀ η > (0:ℝ), ∀ᶠ L : ℝ in atTop,
      ∃ y : Amp, xNorm 2 (toEnergy c y - energyData c z) ≤ η ∧
        normAmp (weightAmp (labelWeight 0) y) ≤ L^(1/2048:ℝ) ∧
        NewtonColourPair c s visible stage K H near false 0 L p
          ((1+L^θ)^p) (L^(1/4:ℝ)) (amplitude c.hbar z) y

/-- Select convergent endpoints without any continuity in L. Positivity
of the small launch, relative drift and the order-two limit supply the
uniform energy floor and the higher weighted endpoint price. -/
theorem NewtonMomentumArcs.colour {c : Constants} {s : Schedule} {visible : ℕ}
    {stage : ℕ → ℕ} {K H : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    (arcs : NewtonMomentumArcs c s visible stage K H near) :
    NewtonMomentumColour c s visible stage K H near := by
  intro a ha hn
  filter_upwards [arcs a ha hn,newton_momentum_small c zero_lt_one hn] with α choose small z
  obtain ⟨p,hp,θ,hθ,paths⟩ := choose
  let valid (L : ℝ) (y : Amp) :=
    normAmp (weightAmp (labelWeight 0) y) ≤ L^(1/2048:ℝ) ∧
    NewtonColourPair c s visible stage K H near false 0 L p
      ((1+L^θ)^p) (L^(1/4:ℝ)) (amplitude c.hbar z) y
  let err (y : Amp) := xNorm 2 (toEnergy c y - energyData c z)
  have selected := newton_band_value (e := 0)
    (Q := fun L _ d => ∃ y : Amp, err y = d ∧ valid L y) (by
      intro η hη
      filter_upwards [paths η hη] with L hL
      obtain ⟨y,he,hy⟩ := hL
      exact ⟨err y,by rw [sub_zero,abs_of_nonneg (xNorm_nonneg _ _)]; exact he,y,rfl,hy⟩)
  obtain ⟨d,lim,late⟩ := selected
  obtain ⟨L₀,atScale⟩ := eventually_atTop.mp (late 1 one_pos)
  let f (L : ℝ) := if hL : L₀ ≤ L then (atScale L hL).choose_spec.2.choose else 0
  have ok : ∀ᶠ L : ℝ in atTop, err (f L) = d L ∧ valid L (f L) := by
    filter_upwards [eventually_ge_atTop L₀] with L hL
    rw [show f L = (atScale L hL).choose_spec.2.choose from dite_eq_left hL]
    exact (atScale L hL).choose_spec.2.choose_spec
  have hlim : Tendsto (fun L => err (f L)) atTop (𝓝 0) := lim.congr'
    (ok.mono fun _ h => h.1.symm)
  have domain := ok.mono fun _ h => endpoint h.2.2
  have bound := newton_infrared_label c (Canonical.CarrierLabels.smoothLabels c z 2) f
    (domain.mono fun _ h => ⟨h.1,h.2.1,h.2.2.1⟩) hlim (ok.mono fun _ h => h.2.1)
  have floor : 0 < normAmp (energyData c z)^2 := sq_pos_of_pos small.2.2.1
  refine ⟨f,p,θ,_,hp,hθ,div_pos floor (by norm_num : (0:ℝ) < 4),hlim,?_⟩
  filter_upwards [ok,bound,eventually_gt_atTop (0:ℝ)] with L hy hb hL
  exact ⟨hb,NewtonColourPair.floor hL hy.2.2 floor (Or.inl le_rfl)⟩

end QG.Scalar.Laboratory
