import QG.Scalar.Fields.Newton.Cubic.NewtonCellTransport
import QG.Scalar.Fields.Newton.Cubic.NewtonCellWeight
import QG.Spectral.Powers

/-! Spectral replacement in the actual radial product of II. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Recognition Canonical QG.Spectral
open private fockEnergy_nonnegative from QG.Scalar.Scattering.Radial.OccupationRadialEnergyLimits

variable {c : Constants} {x : Realized c} {pack : Packets x}
    {collision : CollisionData} {F : Factors x}

set_option maxHeartbeats 700000 in
/-- Replace the clipped trial by the true generator. The error is small
to every inverse power on the upper cells. The pulse is retained on the
trial input. The same estimate with k = 0 covers the entire low interval. -/
theorem newton_radial_energy (R : RadialProduct.Data pack collision F) (k : ℕ) :
    ∃ K ≥ (0 : ℝ), ∀ v y w : x.H.E,
      let U := R.pulse.apply.symm.trans F.radial
      let A := R.upper.fit.flat
      Graph (A.mult fun p => (newtonTrialEnergy p : ℂ)) v y →
      Graph (A.mult fun p => ((((1 + newtonTrialEnergy p)^k)⁻¹ : ℝ) : ℂ)) v w →
      ∃ z, Graph x.F.energy.operator (U v) z ∧ ‖z - U y‖ ≤ K * ‖w‖ := by
  obtain ⟨C, hC, hBound⟩ := newtonCellEnergy_weight c R.M k
  refine ⟨2*C*C, by positivity, ?_⟩
  intro v y w U A hy hw
  let E := x.F.energy
  let t := newtonTrialEnergy
  let T (p : Four) := (t p : ℂ)
  let B := newtonCellEnergy c R.M
  let f := newtonCellWeight k
  have ht : Measurable t := measurable_newtonTrialEnergy
  have hT : Measurable T := ht.complex_ofReal
  have hB : Measurable B := measurable_newtonCellEnergy _ _
  have hf : Measurable f := (newtonCellWeight_borel k).1
  have hpos (p : Four) : 0 ≤ t p := (norm_nonneg p.2).trans (le_max_right _ _)
  have hw' : Graph (A.mult (f ∘ T)) v w := by
    have he : f ∘ T = fun p => ((((1 + newtonTrialEnergy p)^k)⁻¹ : ℝ) : ℂ) := by
      funext p
      simp only [Function.comp_apply, f, newtonCellWeight, T, Complex.norm_real,
        Real.norm_of_nonneg (hpos p), t]
    rwa [he]
  obtain ⟨s,hs,hsN⟩ := graphOfDomination (hf.comp (hB.comp ht)) (hf.comp hT) hw' hC
    (Eventually.of_forall fun p => (hBound _ (hpos p)).2)
  obtain ⟨b,hb,hbN⟩ := graphOfDomination (hT.sub (hB.comp ht)) (hf.comp (hB.comp ht)) hs hC
    (Eventually.of_forall fun p => (hBound _ (hpos p)).1)
  have hCell : Graph (A.mult (B ∘ t)) v (y-b) := by
    apply (graphAddIff (hB.comp ht) (hT.sub (hB.comp ht)) hb).mp
    rwa [sub_add_cancel, show B ∘ t + (T - B ∘ t) = T by abel]
  have hCell' : Graph (E.mult B) (U v) (U (y-b)) :=
    (newton_cell_graph R (φ := id) measurable_id _ _).mp hCell
  have hs' := (newton_cell_graph R hf _ _).mp hs
  obtain ⟨a,ha,haN⟩ := graphOfDomination (freqMeas.sub hB) (hf.comp hB) hs' hC
    ((positiveAE (fockEnergy_nonnegative x.F) (U v)).mono fun e he => (hBound e he).1)
  have hGraph := graphAdd hB (freqMeas.sub hB) hCell' ha
  rw [show B + (freq - B) = freq by abel] at hGraph
  refine ⟨_, hGraph, ?_⟩
  rw [map_sub, show U y - U b + a - U y = -U b + a by abel]
  rw [U.norm_map] at haN
  calc
    _ ≤ ‖-U b‖ + ‖a‖ := norm_add_le _ _
    _ ≤ C * ‖s‖ + C * ‖s‖ := by simpa only [norm_neg, U.norm_map] using add_le_add hbN haN
    _ = 2*C * ‖s‖ := by ring
    _ ≤ 2*C * (C * ‖w‖) := by gcongr
    _ = _ := by ring

end QG.Scalar.Fields
