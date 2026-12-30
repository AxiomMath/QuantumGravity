import QG.Scalar.Dynamics.Einstein.MarkedWords.PriceWord

/-! `sp:II:letters`, summing the columns. All constants are supplied before choosing the
length and laboratory input. A common power saved in norm pays for the small ordinary range
at every step. -/

noncomputable section
open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 850000

/-- Families used below include all finite-band columns and lengths
together. The second budget includes the price of the first insertion. -/
structure WordScale (ι : Type) where
  L : ι → ℝ
  P : ι → ℝ
  hL : ∀ i, 1 ≤ L i
  hP : ∀ i, 0 ≤ P i

variable {c : Constants} {R : ShiftRows c} {ι : Type} {s : WordScale ι}
  {p η : ℝ} {v w : ι → completedHilbert.E}
  {U : ℝ → Unitary completedHilbert completedHilbert}

theorem Passed.add {K D P Q : ℝ} {a b : completedHilbert.E}
    (ha : R.Passed p K a P) (hb : R.Passed p D b Q)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) : R.Passed p (max K D) (a+b) (2*(P+Q)) := by
  obtain ⟨u,z,rfl,⟨y,hy,hyN⟩,hz⟩ := ha
  obtain ⟨u',z',rfl,⟨y',hy',hyN'⟩,hz'⟩ := hb
  refine ⟨u+u',z+z',add_add_add_comm ..,⟨y+y',graph_add (x := base c) hy hy',?_⟩,
    hz.add hz' hP hQ⟩
  exact ((norm_add_le _ _).trans (add_le_add hyN hyN')).trans (by linarith)

theorem IncidentSeries.mono {K P Q : ℝ} {a : completedHilbert.E}
    (ha : R.IncidentSeries p K a P) (hP : 0 ≤ P) (h : P ≤ Q) : R.IncidentSeries p K a Q := by
  obtain ⟨z,hz,hu,hw⟩ := ha
  exact ⟨z,hz,hu,fun I => (hw I).trans (pow_le_pow_left₀ hP h 2)⟩

def Incident (R : ShiftRows c) (s : WordScale ι) (p η : ℝ) (v : ι → completedHilbert.E) : Prop :=
  ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ i, ‖v i‖ ≤ s.L i^(-η)*(C*s.P i) ∧
    R.IncidentSeries p K (v i) (C*s.P i)

/-- Keep the entire next ordinary block available. A marked correction
can return to the incident series while its identity term continues. -/
def Ready (R : ShiftRows c) (s : WordScale ι) (p η : ℝ) (v : ι → completedHilbert.E) : Prop :=
  ∀ W, R.OrdinaryBlock W → ∃ D ≥ (1:ℝ), ∃ C ≥ (1:ℝ), ∀ i,
    ‖v i‖ ≤ s.L i^(-η)*(C*s.P i) ∧ R.Passed p D (W (s.L i) (v i)) (C*s.P i)

theorem Incident.ready (h : R.Incident s p η v) (hr : R.Enclosed) (hp : 1 ≤ p)
    (hη : 0 < η) : R.Ready s p η v := by
  obtain ⟨K,hK,C,hC,g⟩ := h
  intro W hW
  obtain ⟨D,hD,M,hM,pass⟩ := hr.fixed_pass hK hp hη
    (hW.2 p (by positivity)) (hW.2 (2*p) (by positivity)) hW.1
  refine ⟨D,hD,M*C,one_le_mul_of_one_le_of_one_le hM hC,fun i => ?_⟩
  have hL := s.hL i
  have hP := s.hP i
  rw [mul_assoc M]
  exact ⟨(g i).1.trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_left (by positivity) hM) (by positivity)),
    pass _ hL (by positivity) (g i).1 (g i).2⟩

theorem Ready.ordinary (h : R.Ready s p η v) (hU : R.OrdinaryBlock U) :
    R.Ready s p η (fun i => U (s.L i) (v i)) := by
  intro W hW
  obtain ⟨D,hD,C,hC,g⟩ := h _ (hU.trans hW)
  refine ⟨D,hD,C,hC,fun i => ⟨?_,(g i).2⟩⟩
  rw [LinearIsometryEquiv.norm_map]
  exact (g i).1

theorem Ready.add (h : R.Ready s p η v) (g : R.Ready s p η w) :
    R.Ready s p η (fun i => v i + w i) := by
  intro W hW
  obtain ⟨A,hA,B,hB,hv⟩ := h W hW
  obtain ⟨D,_,C,hC,hw⟩ := g W hW
  refine ⟨max A D,hA.trans (le_max_left ..),2*(B+C),by linarith,fun i => ?_⟩
  have hL := s.hL i
  have hP := s.hP i
  rw [mul_assoc (2:ℝ),add_mul,map_add]
  refine ⟨?_,(hv i).2.add (hw i).2 (by positivity) (by positivity)⟩
  refine ((norm_add_le _ _).trans (add_le_add (hv i).1 (hw i).1)).trans ?_
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) (by norm_num))
    (by positivity)

theorem Ready.correction (h : R.Ready s p η v) (hp : 1 ≤ p)
    {X : Unitary completedHilbert completedHilbert} (hX : R.Confined (unitaryOp X - 1)) :
    R.Incident s p η (fun i => X (v i) - v i) := by
  obtain ⟨K,hK,B,hB,g⟩ := h _ (OrdinaryBlock.refl R)
  obtain ⟨D,hD,C,hC,step⟩ := hX.after_pass hK hp
  have hM : 1 ≤ max 2 C := hC.trans (le_max_right ..)
  refine ⟨D,hD,max 2 C*B,one_le_mul_of_one_le_of_one_le hM hB,fun i => ?_⟩
  have hP := s.hP i
  have hL := s.hL i
  rw [mul_assoc (max _ _)]
  refine ⟨?_,(step (by positivity) (g i).2).mono (by positivity)
    (mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity))⟩
  refine (norm_sub_le _ _).trans ?_
  rw [X.norm_map,← two_mul,mul_left_comm (s.L i ^ (-η))]
  exact mul_le_mul (le_max_left ..) (g i).1 (norm_nonneg _) (zero_le_one.trans hM)

end QG.Scalar.Dynamics.Radiation.ShiftRows
