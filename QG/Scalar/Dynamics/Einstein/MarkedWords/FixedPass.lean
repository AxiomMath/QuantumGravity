import QG.Scalar.Dynamics.Einstein.MarkedWords.FixedCaps
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClearSeries
import QG.Scalar.Dynamics.Einstein.MarkedWords.IncidentCut
import QG.Scalar.Dynamics.Einstein.MarkedWords.ErrorPower
import QG.Scalar.Dynamics.Einstein.MarkedWords.GroupError

/-! `sp:II:letters`. Split at the ordinary cost of the incident column. The errors return
to the ordinary graph at the same order, leaving the raised columns with their original
prices. -/

noncomputable section
open Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {K p η : ℝ}
    {U : ℝ → Unitary completedHilbert completedHilbert}

private theorem ordinary_sum {D P : ℝ} (hD : 0 ≤ D) (hp : 1 ≤ p) (hP : 0 ≤ P)
    (v : ℕ → completedHilbert.E) (hV : ∀ j, ShiftCap c (D*r j) (v j))
    (h : DyadicBudget p v P) :
    ∃ u, HasSum v u ∧ (base c).F.energy.graphBound p u (2*(1+D)^p * P) := by
  have hn (j : ℕ) := sq_nonneg (r j^p * ‖v j‖)
  obtain ⟨u,hu,z,hz,hzn⟩ := response_ordinary_capped_graph_series
    (base c).F.energy (elementaryBoundary c).free.positive hp hD v hV
    (summable_of_sum_le hn h)
  have hPrice := Real.sqrt_le_sqrt (Real.tsum_le_of_sum_le hn h)
  rw [Real.sqrt_sq hP] at hPrice
  exact ⟨u,hu,z,hz,hzn.trans (mul_le_mul_of_nonneg_left hPrice (by positivity))⟩

/-- The first summand pays for propagation errors. The second is
charged before extraction, including the signed return. -/
def Passed (R : ShiftRows c) (p K : ℝ) (v : completedHilbert.E) (P : ℝ) : Prop :=
  ∃ u z, v = u + z ∧ (base c).F.energy.graphBound p u P ∧ R.ClearSeries p K z P

/-- Retain the projection of the entire low sum. A power gain in
Hilbert norm at entrance pays for its ordinary graph. -/
theorem Enclosed.fixed_pass (hr : R.Enclosed) (hK : 1 ≤ K) (hp : 1 ≤ p)
    (hη : 0 < η) (hU : UniformOrder (base c).F.energy U p)
    (hU₂ : UniformOrder (base c).F.energy U (2*p)) (block : R.PricedBlock U) :
    ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P →
      ‖v‖ ≤ L^(-η)*P → R.IncidentSeries p K v P → R.Passed p D (U L v) (C*P) := by
  obtain ⟨qL,hqL,G,hG,cut⟩ := IncidentSeries.cut R hK hp hη
  obtain ⟨D,hD,B,hB,move⟩ := hr.fixed_caps block hK
    (show 0 ≤ (5/3:ℝ)*(2*p)+2 by positivity) hqL
  obtain ⟨F,hF,split⟩ := Under.high_rows R hK
  obtain ⟨A,hA,caps⟩ := R.under_clipped_caps hK
  have hp₀ := zero_le_one.trans hp
  obtain ⟨M,hM,top⟩ := error_power hA hD hp₀ hU₂
  obtain ⟨W,hW,order⟩ := hU
  let q := (5/3 : ℝ)*(2*p)
  let C := W*(G+2*(1+F)^p) + 2 * Real.sqrt (B*M)
  have hF₀ := zero_le_one.trans hF
  refine ⟨D,hD,max C 2,le_max_of_le_right (by norm_num),?_⟩
  intro L hL v P hP hv hv'
  obtain ⟨a₀,z,⟨g₀,hg₀,hg₀N⟩,hs,hz,hPrice,hLen⟩ := cut L hL hP hv hv'
  choose u w he hu hw huCap hwU hwR hwRow using fun j => split j _ (hz j)
  obtain ⟨a,ha,g₁,hg₁,hg₁N⟩ := ordinary_sum hF₀ hp hP u huCap (hPrice.lower hu)
  obtain ⟨g,hg,hgN⟩ := order L hL (a₀+a) _ (graph_add (x := base c) hg₀ hg₁)
  have hwSum : HasSum w (v-(a₀+a)) := by
    rw [← sub_sub]
    exact (hs.sub ha).congr_fun fun j => by rw [he j,add_sub_cancel_left]
  have hwLen (j : ℕ) (h : w j ≠ 0) : L ≤ r j^qL := by
    apply hLen j
    intro hzero
    have hsmall := hw j
    rw [hzero,norm_zero] at hsmall
    exact h (norm_le_zero_iff.mp hsmall)
  choose y hy hyCap hyN hErr using fun j => move L hL j _ (hwU j) (hwR j) (hwRow j) (hwLen j)
  have hwN (j : ℕ) := (hw j).trans (hPrice.bound hp₀ hP j)
  let e (j : ℕ) := U L (w j) - y j
  let E : Spectrum completedHilbert := (base c).F.energy
  have hNorm (j : ℕ) : ‖e j‖ ≤ B * r j ^ (-q-2) * P := by
    have hj := zero_le_one.trans (r_one_le j)
    refine (hErr j).trans ?_
    rw [neg_add, ← sub_eq_add_neg]
    exact mul_le_mul_of_nonneg_left (hwN j) (by positivity)
  have hTop (j : ℕ) : E.graphBound (2*p) (e j) (M*r j^q*P) :=
    top L hL j _ _ (hwN j) ((hyN j).trans (mul_le_mul_of_nonneg_left (hwN j) (by norm_num)))
      (caps j _ (hwU j)).1 (hyCap j).1
  obtain ⟨b,hb,d,hd,hdN⟩ := response_power_errors E (elementaryBoundary c).free.positive
    hp₀ hB hM hP e hNorm hTop
  have hySum : HasSum y (U L (v-(a₀+a))-b) :=
    ((hwSum.map (U L) (U L).continuous).sub hb).congr_fun fun j => by
      simp only [Function.comp_apply,e,sub_sub_cancel]
  refine ⟨U L (a₀+a)+b,U L (v-(a₀+a))-b,by rw [map_sub]; abel,
    ⟨g+d,graph_add (x := base c) hg hd,?_⟩, y,hySum,fun j => ⟨hy j,hyCap j⟩,?_⟩
  · have hLow := (norm_add_le _ _).trans (add_le_add hg₀N hg₁N)
    refine ((norm_add_le _ _).trans (add_le_add
      (hgN.trans (mul_le_mul_of_nonneg_left hLow hW)) hdN)).trans ?_
    rw [← add_mul,← mul_assoc,← add_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left C 2) hP
  · have hY := (hPrice.lower hw).scale (by norm_num : (0:ℝ) ≤ 2) hyN
    exact fun I => (hY I).trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_right (le_max_right ..) hP) 2)

end QG.Scalar.Dynamics.Radiation.ShiftRows
