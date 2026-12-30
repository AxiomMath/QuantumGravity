import QG.Scalar.Dynamics.Einstein.MarkedWords.WordBudget
import QG.Scalar.Dynamics.Einstein.MarkedWords.ClearGraph
import QG.Scalar.Dynamics.Einstein.MarkedWords.TailEntry

/-! At the first insertion the two caps alone give an ordinary
23/15 input. The ordinary kick bound then costs L^(3/2), saving
one thirtieth of a power relative to the price for a second kick. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {R : ShiftRows c} {ι : Type} {s : WordScale ι}
  {η : ℝ} {v : ι → completedHilbert.E}

theorem Ready.first_graph (h : R.Ready s (46/15) η v) :
    ∃ C ≥ (1:ℝ), ∀ i, (base c).F.energy.graphBound (23/15) (v i) (C*s.P i) := by
  obtain ⟨K,hK,B,hB,g⟩ := h _ (OrdinaryBlock.refl R)
  obtain ⟨M,hM,bound⟩ := ClearSeries.ordinary_graph (R := R) hK
  refine ⟨(1+M)*B,one_le_mul_of_one_le_of_one_le (by linarith) hB,fun i => ?_⟩
  have hP := mul_nonneg (zero_le_one.trans hB) (s.hP i)
  have hPass : R.Passed (46/15) K (v i) (B*s.P i) := (g i).2
  obtain ⟨u,z,he,⟨y,hy,hyN⟩,hz⟩ := hPass
  obtain ⟨a,ha,haN⟩ := powerMono (freeOrbit (base c).F c.quantum).positive
    (show (23/15:ℝ) ≤ 46/15 by norm_num) hy
  obtain ⟨b,hb,hbN⟩ := bound hP hz
  rw [he,mul_assoc,add_mul,one_mul]
  exact ⟨a+b,graph_add (x := base c) ha hb,(norm_add_le _ _).trans (add_le_add
    (haN.trans hyN) hbN)⟩

theorem Incident.tail (R : ShiftRows c) (s : WordScale ι)
    {V : Unitary completedHilbert completedHilbert}
    (hV : ∀ p : ℝ, 0 < p → PowerOrderOn (base c).F.energy V.symm univ p p)
    {δ : ℝ} (hδ : 0 < δ)
    (hBand : ∀ i, ∀ᵐ r ∂(base c).F.energy.law (v i), s.L i^δ ≤ r)
    (hGraph : ∀ i, (base c).F.energy.graphBound (46/15) (v i) (s.P i)) :
    R.Incident s (46/15) (δ*(46/15)) (fun i => V.symm (v i)) := by
  obtain ⟨C,hC,orders⟩ := tail_entry_orders hV
  let M := (2:ℝ)^(46/15:ℝ)
  have hM : 1 ≤ M := Real.one_le_rpow (by norm_num) (by norm_num)
  have hMC := one_le_mul_of_one_le_of_one_le hM hC
  refine ⟨1,le_rfl,M*C,hMC,fun i => ?_⟩
  obtain ⟨y,hy,hyN⟩ := hGraph i
  obtain ⟨⟨z,hz,hzN⟩,_,hn⟩ := orders hδ (s.hL i) (hBand i) hy
  have hl := s.hL i
  have hP := s.hP i
  refine ⟨hn.trans (mul_le_mul_of_nonneg_left
    (hyN.trans (le_mul_of_one_le_left hP hMC)) (by positivity)),?_⟩
  apply (IncidentSeries.ordinary R le_rfl (by norm_num) hz).mono
    (mul_nonneg (zero_le_one.trans hM) (norm_nonneg z))
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hzN.trans (mul_le_mul_of_nonneg_left hyN (zero_le_one.trans hC))) (zero_le_one.trans hM)

end QG.Scalar.Dynamics.Radiation.ShiftRows
