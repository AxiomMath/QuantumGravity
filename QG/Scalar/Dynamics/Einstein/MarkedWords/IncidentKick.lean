import QG.Scalar.Dynamics.Einstein.MarkedWords.HighKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.IncidentHigh

/-! The incident sum at a signed kick. The ordinary part is taken
before but propagated through both neighbouring blocks. -/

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

theorem Passed.mono {q D P Q : ℝ} {v : completedHilbert.E} (h : R.Passed q D v P)
    (hPQ : P ≤ Q) : R.Passed q D v Q := by
  obtain ⟨a,b,he,⟨y,hy,hyN⟩,z,hs,hCap,hBudget⟩ := h
  exact ⟨a,b,he,⟨y,hy,hyN.trans hPQ⟩,z,hs,hCap,fun I =>
    (hBudget I).trans (pow_le_pow_left₀ ((norm_nonneg _).trans hyN) hPQ 2)⟩

private theorem Passed.add_ordinary {q D P Q : ℝ} {v u : completedHilbert.E}
    (h : R.Passed q D v P) (hu : (base c).F.energy.graphBound q u Q) :
    R.Passed q D (v+u) (P+Q) := by
  obtain ⟨a,b,he,⟨y,hy,hyN⟩,z,hs,hCap,hBudget⟩ := h
  obtain ⟨e,he',heN⟩ := hu
  exact ⟨a+u,b,by rw [he,add_right_comm],⟨y+e,graph_add (x := base c) hy he',
    (norm_add_le _ _).trans (add_le_add hyN heN)⟩,z,hs,hCap,fun I =>
    (hBudget I).trans (pow_le_pow_left₀ ((norm_nonneg _).trans hyN)
      (le_add_of_nonneg_right ((norm_nonneg _).trans heN)) 2)⟩

/-- Transfer a full incident column, including its small and unraised dyads. -/
theorem Enclosed.incident_kick (hr : R.Enclosed) (hV : R.KickPlacement F)
    (w : Field (finalCut F p o)) (z : Label)
    (hProbe : let Γ := priceFrame (registeredFactors F p o)
      R.PricedFamily (fun a => (Γ.trans (w.W (probeLeg c z a))).trans Γ.symm))
    (hU : R.OrdinaryBlock U) (hW : R.OrdinaryBlock W) {K η : ℝ} (hK : 1 ≤ K) (hη : 0 < η) :
    let Γ := priceFrame (registeredFactors F p o)
    ∃ D ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ t : ℝ, |t| = L →
      ∀ {v : completedHilbert.E} {P : ℝ}, 0 ≤ P → ‖v‖ ≤ L^(-η)*P →
      R.IncidentSeries (46/15) K v P →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (Γ (U L v)) d ∧
        R.Passed (23/15) D (W L (Γ.symm d)) (M*(L^(23/15:ℝ)*P)) := by
  intro Γ
  obtain ⟨q,hq,C,hC,split⟩ := IncidentSeries.high R hK (by norm_num : (1:ℝ) ≤ 46/15) hη
  obtain ⟨D,hD,M,hM,high⟩ := hr.high_kick hV w z hProbe hU hW hK hq
  obtain ⟨B,hB,low⟩ := placed_kick_ordinary w (lateShear c) completedSectors whiteBasis
    rfl rfl F.placement.map hV.first hV.ordinary z
  obtain ⟨I,hI,before⟩ := hU.2 (46/15) (by norm_num)
  obtain ⟨O,hO,after⟩ := hW.2 (23/15) (by norm_num)
  let A := O*B*I*C
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨D,hD,M+A,hM.trans (le_add_of_nonneg_right hA),?_⟩
  intro L hL t ht v P hP hv hv'
  obtain ⟨u,b,⟨a,ha,haN⟩,hs,hb,hRow⟩ := split L hL hP hv hv'
  obtain ⟨d,hd,hdP⟩ := high L hL t ht hP hs hb hRow
  obtain ⟨a',ha',haN'⟩ := before L hL u a ha
  obtain ⟨e,he,f,hf,hfN⟩ := low hL t ht ha'
  obtain ⟨g,hg,hgN⟩ := after L hL (Γ.symm e) f hf
  have hLow : (base c).F.energy.graphBound (23/15) (W L (Γ.symm e)) (A*(L^(23/15:ℝ)*P)) := by
    refine ⟨g,hg,hgN.trans ?_⟩
    have hIn := haN'.trans (mul_le_mul_of_nonneg_left haN hI)
    calc
      _ ≤ O * (B*L^(23/15:ℝ)*(I*(C*P))) := mul_le_mul_of_nonneg_left
        (hfN.trans (mul_le_mul
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hL (by norm_num))
            (zero_le_one.trans hB)) hIn (norm_nonneg _) (by positivity))) hO
      _ = _ := by dsimp [A]; ring
  let V : Unitary completedHilbert completedHilbert := (U L).trans Γ
  let X : Unitary completedHilbert completedHilbert := Γ.symm.trans (W L)
  have hin : V (v-u) + V u = V v := (V.map_add _ _).symm.trans (congrArg V (sub_add_cancel v u))
  have hjoin := graph_add (x := finalCut F p o) hd he
  change Graph _ (V (v-u) + V u) (d+e) at hjoin
  rw [hin] at hjoin
  refine ⟨d+e,hjoin,?_⟩
  change R.Passed _ _ (X (d+e)) _
  erw [X.map_add,add_mul]
  exact hdP.add_ordinary hLow

end QG.Scalar.Dynamics.Radiation.ShiftRows
