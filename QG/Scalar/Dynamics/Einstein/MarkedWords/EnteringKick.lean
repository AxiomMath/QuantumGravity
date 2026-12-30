import QG.Scalar.Dynamics.Einstein.MarkedWords.IncidentKick

/-! Propagate one insertion into the remaining word. Closedness
handles the infinite sum within each incident block. Across marked
corrections there is only a finite sum of such blocks. -/

noncomputable section

open Set
open QG.Witness QG.Approximation
open QG.ScalarModel QG.ScalarModel.BH QG.Boson QG.Recognition QG.Spectral QG.Canonical.BodyPlacement
open QG.Scalar.Fields QG.Scalar.Scattering QG.Scalar.Integration
open QG.Scalar.Scattering.RadialRegistration (base)

namespace QG.Scalar.Dynamics.Radiation.ShiftRows

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {R : ShiftRows c}
  {F : FactorFamily (elementaryBoundary c)} {axes : WeightedAxes} {m : ℕ → ℕ}
  {p : CutPlan F.finalLaws axes m} {o : OperatingData completedHilbert}
  {U W : ℝ → Unitary completedHilbert completedHilbert}

open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

variable {ι : Type} {s : WordScale ι} {η : ℝ} {v : ι → completedHilbert.E}

private theorem Incident.kick (h : R.Incident s (46/15) η v) (hη : 0 < η)
    (hU : R.OrdinaryBlock U) (hr : R.Enclosed) (hV : R.KickPlacement F)
    (w : Field (finalCut F p o)) (z : Label)
    (hProbe : let Γ := priceFrame (registeredFactors F p o)
      R.PricedFamily (fun a => (Γ.trans (w.W (probeLeg c z a))).trans Γ.symm))
    (t : ℝ → ℝ) (ht : ∀ L ≥ (1:ℝ), |t L| = L) :
    let Γ := priceFrame (registeredFactors F p o)
    ∃ d : ι → (finalCut F p o).H.E, R.Ready s.afterKick (23/15) (1/30) (fun i => Γ.symm (d i)) ∧
      ∀ i, Graph (w.Φ (t (s.L i) • dilate (s.L i) (amplitude c.hbar z))).operator
        (Γ (U (s.L i) (v i))) (d i) := by
  intro Γ
  have hReady := (h.ready hr (by norm_num) hη).ordinary hU
  obtain ⟨B,hB,graph⟩ := hReady.first_kick F p o w hV.mixed z
  choose d hd hdN using fun i => graph i (t (s.L i)) (ht _ (s.hL i))
  refine ⟨d,?_,hd⟩
  intro W hW
  obtain ⟨K,hK,C,hC,price⟩ := h
  obtain ⟨D,hD,M,hM,pass⟩ := hr.incident_kick hV w z hProbe hU hW hK hη
  refine ⟨D,hD,max B (M*C),hB.trans (le_max_left ..),fun i => ?_⟩
  have hL := s.hL i
  have hQ := s.afterKick.hP i
  obtain ⟨y,hy,hyP⟩ := pass (s.L i) hL _ (ht _ hL)
    (mul_nonneg (zero_le_one.trans hC) (s.hP i)) (price i).1 (price i).2
  have he : y = d i := graphUnique hy (hd i)
  subst y
  have hPrice : M*(s.L i^(23/15:ℝ)*(C*s.P i)) ≤ max B (M*C)*s.afterKick.P i := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right ..) hQ)
    dsimp only [WordScale.afterKick]
    exact le_of_eq (by ring)
  refine ⟨?_,hyP.mono hPrice⟩
  exact (Γ.symm.norm_map _).le.trans ((hdN i).trans
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) hQ) (by positivity)))

theorem Entering.kick (h : R.Entering s (46/15) η v) (hη : 0 < η)
    (hr : R.Enclosed) (hV : R.KickPlacement F)
    (w : Field (finalCut F p o)) (z : Label)
    (hProbe : let Γ := priceFrame (registeredFactors F p o)
      R.PricedFamily (fun a => (Γ.trans (w.W (probeLeg c z a))).trans Γ.symm))
    (t : ℝ → ℝ) (ht : ∀ L ≥ (1:ℝ), |t L| = L) :
    let Γ := priceFrame (registeredFactors F p o)
    ∃ d : ι → (finalCut F p o).H.E, R.Ready s.afterKick (23/15) (1/30) (fun i => Γ.symm (d i)) ∧
      ∀ i, Graph (w.Φ (t (s.L i) • dilate (s.L i) (amplitude c.hbar z))).operator
        (Γ (v i)) (d i) := by
  intro Γ
  induction h with
  | block v block => exact v.kick hη block hr hV w z hProbe t ht
  | @add a b _ _ h₁ h₂ =>
    obtain ⟨u,hu,gu⟩ := h₁
    obtain ⟨v,hv,gv⟩ := h₂
    refine ⟨fun i => u i + v i,?_,fun i => ?_⟩
    · simp only [Γ.symm.map_add]
      exact hu.add hv
    · erw [Γ.map_add]
      exact graph_add (x := finalCut F p o) (gu i) (gv i)

end QG.Scalar.Dynamics.Radiation.ShiftRows
