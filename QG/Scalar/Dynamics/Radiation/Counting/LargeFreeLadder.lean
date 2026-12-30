import QG.Scalar.Dynamics.Radiation.PulseExpansion.LargeWickFock
import QG.Scalar.Fields.Operators.OrdinaryEnergyGraph
import QG.Scalar.Fields.Returns.Laws.ChargeGraph
import QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge

/-! The free scalar charge and each field insertion on the actual
one-order-higher energy graph. -/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory Removal
open private continuous_chargeCoord from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge

/-- The vertical field has the one-loss weighted graph bound with the
actual maximal Stone realization. The weight is on the same label before
multiplication by the vertical phase i. -/
theorem free_vertical_graph_price {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (m : ℕ) : ∃ C > 0, ∀ {f : Amp}, Amplitude f →
      Amplitude (weightAmp (labelWeight (m+1)) f) →
      ∀ (L : OneDateLadder S f) {v z : H.E}, Graph ((S.fock h).energy.power ((m+1 : ℕ) : ℝ)) v z →
      ∃ y w, Graph L.Y.operator v y ∧ Graph ((S.fock h).energy.power m) y w ∧
        ‖w‖ ≤ C * normAmp (weightAmp (labelWeight (m+1)) f) * ‖z‖ := by
  let E := (S.fock h).energy
  have hE := (S.energyScale hh).nonnegative
  obtain ⟨C,hC,hRealize⟩ := ordinary_linear_energy_graph S hh m
  refine ⟨C,hC,?_⟩
  intro f hf hfW L v z hz
  have hW : weightAmp (labelWeight (m+1)) (Complex.I • f) =
      Complex.I • weightAmp (labelWeight (m+1)) f := by
    funext k j
    simp only [weightAmp,Pi.smul_apply,smul_eq_mul]
    ring
  obtain ⟨T,U,Q,hT,hU,_,hTg,hTU,_⟩ := hRealize (amplitude_smul Complex.I hf)
    (hW.symm ▸ amplitude_smul Complex.I hfW) L.vertical
  have hV := (graphInverse_iff hE (m+1) v z).mp hz
  have hInput : v = graphInverse E 1 (graphInverse E m z) := by
    rw [hV,add_comm m 1,graphInverse_add hE]
  refine ⟨T (graphInverse E m z),U z,hInput.symm ▸ hTg _,?_⟩
  refine ⟨(graphInverse_iff hE m _ _).mpr (hTU z),?_⟩
  have hNorm : normAmp (weightAmp (labelWeight (m+1)) (Complex.I • f)) =
      normAmp (weightAmp (labelWeight (m+1)) f) := by
    rw [hW,← ampLp_norm (amplitude_smul Complex.I hfW),ampLp_smul _ hfW,norm_smul,
      Complex.norm_I,one_mul,ampLp_norm hfW]
  exact (U.le_opNorm z).trans (mul_le_mul_of_nonneg_right (hNorm ▸ hU) (norm_nonneg _))

private theorem coordinate_charge_weight_one (i : Index) :
    BorelWeight 1 (fun p => (at4 p i : ℂ)) := by
  refine ⟨Complex.continuous_ofReal.measurable.comp (continuous_chargeCoord i).measurable, ?_⟩
  intro p hp
  have hp0 : 0 ≤ p.1 := (norm_nonneg p.2).trans (show ‖p.2‖ ≤ p.1 from hp)
  have hAt : ‖at4 p i‖ ≤ p.1 := by
    refine Fin.cases ?_ (fun j => ?_) i
    · change ‖p.1‖ ≤ p.1
      rw [Real.norm_of_nonneg hp0]
    · exact (PiLp.norm_apply_le p.2 j).trans (show ‖p.2‖ ≤ p.1 from hp)
  rw [Complex.norm_real,Real.rpow_one]
  linarith

/-- A free coordinate charge insertion on the ordinary Fock sectors loses
one energy order, with constant one. -/
theorem free_coordinate_graph_price {H : Hilbert} (S : Sectors H) {h : ℝ} (hh : 0 < h)
    (m : ℕ) (i : Index) {v z : H.E}
    (hz : Graph ((S.fock h).energy.power ((m+1 : ℕ) : ℝ)) v z) :
    ∃ y w, Graph ((S.fock h).charge.mult fun p => (at4 p i : ℂ)) v y ∧
      Graph ((S.fock h).energy.power m) y w ∧ ‖w‖ ≤ ‖z‖ := by
  let F := S.fock h
  let q (p : Four) : ℂ := at4 p i
  let wgt : Four → ℂ := powerSymbol (m : ℝ) ∘ Prod.fst
  have hwgt : Measurable wgt := (powerMeas _).comp measurable_fst
  have hq : BorelWeight 1 q := coordinate_charge_weight_one i
  have hF := (S.energyScale hh).nonnegative
  obtain ⟨z₁,hz₁,_⟩ := powerMono hF (show (1 : ℝ) ≤ ((m+1 : ℕ) : ℝ) by exact_mod_cast Nat.succ_le_succ (Nat.zero_le m)) hz
  obtain ⟨_,y,hy,_⟩ := charge_test F hh hz₁ hq
  have hProd : BorelWeight ((m+1 : ℕ) : ℝ) (wgt * q) := by
    refine ⟨hwgt.mul hq.1,?_⟩
    intro p hp
    have hp0 : 0 ≤ p.1 := (norm_nonneg p.2).trans (show ‖p.2‖ ≤ p.1 from hp)
    have hp1 : 0 < 1+p.1 := by positivity
    rw [Pi.mul_apply,norm_mul,Nat.cast_succ,Real.rpow_add hp1]
    apply mul_le_mul
    · change ‖(((1+p.1)^(m : ℝ) : ℝ) : ℂ)‖ ≤ (1+p.1)^(m : ℝ)
      rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
    · exact hq.2 p hp
    · exact norm_nonneg _
    · positivity
  obtain ⟨_,w,hw,hwN⟩ := charge_test F hh hz hProd
  refine ⟨y,w,hy,?_,hwN⟩
  exact (charge_power F m y w).mpr ((graphProduct hq.1 hwgt hy).mpr hw)

end QG.Scalar.Dynamics.Radiation
