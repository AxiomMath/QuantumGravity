import QG.Scalar.Dynamics.Einstein.MarkedWords.SecantMotion
import QG.Scalar.Dynamics.Einstein.MarkedWords.CutProbe
import QG.Scalar.Dynamics.Einstein.MarkedWords.NormKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.RestoredKick
import QG.Scalar.Dynamics.Einstein.MarkedWords.SumInserted

/-! A signed insertion between two ordinary blocks. The sharp price
is taken on the generator itself. A short chord supplies support
and both caps for its approximating column. -/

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

open private r_one_le from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingShiftGraph

/-- The placement estimates actually used at the two insertions. -/
structure KickPlacement (R : ShiftRows c) (F : FactorFamily (elementaryBoundary c)) : Prop where
  fixes : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v
  mixed : PowerOrderOn (base c).F.energy F.placement.map.symm univ (23/15) 1
  first : PowerOrderOn (base c).F.energy F.placement.map.symm univ (46/15) 3
  high : PowerOrderOn (base c).F.energy F.placement.map.symm univ 6 5
  ordinary : PowerOrderOn (base c).F.energy F.placement.map univ 2 2
  restore : PowerOrderOn (base c).F.energy F.placement.map univ 4 4

theorem KickPlacement.of_orders
    (fixes : ∀ v, Supported (base c) v (fun n k σ => ¬ R.low n k σ) → F.placement.map v = v)
    (place : ∀ t, 0 < t → PowerOrderOn (base c).F.energy F.placement.map univ t t)
    (reverse : ∀ t ε, 0 < t → 0 < ε →
      PowerOrderOn (base c).F.energy F.placement.map.symm univ (t+ε) t) :
    R.KickPlacement F := by
  have h (s t : ℝ) (ht : 0 < t) (hs : t < s) :
      PowerOrderOn (base c).F.energy F.placement.map.symm univ s t := by
    simpa only [add_sub_cancel] using reverse t (s-t) ht (sub_pos.mpr hs)
  exact ⟨fixes,h _ _ (by norm_num) (by norm_num),h _ _ (by norm_num) (by norm_num),
    h _ _ (by norm_num) (by norm_num),place _ (by norm_num),place _ (by norm_num)⟩

private theorem inserted_norm {L A B C : ℝ} (hL : 1 ≤ L) (hA : 1 ≤ A) (hB : 0 ≤ B)
    {u y v : completedHilbert.E} (hu : ‖u‖ ≤ C*L^(23/15:ℝ)*A^(23/15:ℝ)*‖v‖)
    (he : ‖u-y‖ ≤ B*A^(-(12:ℝ))*‖v‖) :
    ‖y‖ ≤ (C+B)*L^(23/15:ℝ)*A^(23/15:ℝ)*‖v‖ := by
  have hPow : A^(-(12:ℝ)) ≤ L^(23/15:ℝ)*A^(23/15:ℝ) :=
    (Real.rpow_le_rpow_of_exponent_le hA (by norm_num)).trans
      (le_mul_of_one_le_left (Real.rpow_nonneg (zero_le_one.trans hA) _)
        (Real.one_le_rpow hL (by norm_num)))
  rw [add_mul,add_mul,add_mul]
  have h := norm_sub_le u (u-y)
  rw [sub_sub_cancel] at h
  exact h.trans (add_le_add hu (he.trans (mul_le_mul_of_nonneg_right
    (by rw [mul_assoc B]; exact mul_le_mul_of_nonneg_left hPow hB) (norm_nonneg _))))

theorem Enclosed.high_kick (hr : R.Enclosed) (hV : R.KickPlacement F)
    (w : Field (finalCut F p o)) (z : Label)
    (hProbe : let Γ := priceFrame (registeredFactors F p o)
      R.PricedFamily (fun a => (Γ.trans (w.W (probeLeg c z a))).trans Γ.symm))
    (hU : R.OrdinaryBlock U) (hW : R.OrdinaryBlock W) {K q : ℝ} (hK : 1 ≤ K) (hq : 0 ≤ q) :
    let Γ := priceFrame (registeredFactors F p o)
    ∃ D ≥ (1:ℝ), ∃ M ≥ (1:ℝ), ∀ L ≥ (1:ℝ), ∀ t : ℝ, |t| = L →
      ∀ {u : completedHilbert.E} {v : ℕ → completedHilbert.E} {P : ℝ},
      0 ≤ P → HasSum v u → DyadicBudget (46/15) v P →
      (∀ j, R.Under (K*r j) (v j) ∧ R.Retained (K*r j) (v j) ∧
        (∀ i, R.col (v j) i ≠ 0 → r j ≤ (2:ℝ)^i.2.2) ∧ (v j ≠ 0 → L ≤ r j^q)) →
      ∃ d, Graph (w.Φ (t • dilate L (amplitude c.hbar z))).operator (Γ (U L u)) d ∧
        R.Passed (23/15) D (W L (Γ.symm d)) (M*(L^(23/15:ℝ)*P)) := by
  intro Γ
  obtain ⟨C,hC,n⟩ := hr.norm_kick F p o w z hV.fixes hV.mixed hU hK hq
  obtain ⟨D,hD,B,hB,step⟩ := hr.secant_motion F p o w z hV.first hProbe hU hW hK hq
  obtain ⟨A,hA,caps⟩ := R.under_clipped_caps hK
  have hCB := hC.trans (le_add_of_nonneg_right hB)
  obtain ⟨M,hM,top⟩ := restored_kick_power F p o w z hV.high hV.restore
    (hU.2 _ (by norm_num)) (hW.2 _ (by norm_num)) hA hD (zero_le_one.trans hCB)
  refine ⟨D,hD,C+B+2*Real.sqrt (B*M),hCB.trans (le_add_of_nonneg_right (by positivity)),?_⟩
  intro L hL t ht u v P hP hs hp hv
  let X : Unitary completedHilbert completedHilbert := Γ.symm.trans (W L)
  let V : Unitary completedHilbert completedHilbert := (U L).trans Γ
  let G := w.Φ (t • dilate L (amplitude c.hbar z))
  choose d hd hdN using fun j => n L hL t ht j (v j)
    (hv j).1 (hv j).2.1 (hv j).2.2.1 (hv j).2.2.2
  choose y hy hyCap hyE using fun j => step L hL t ht j (v j)
    (hv j).1 (hv j).2.1 (hv j).2.2.1 (hv j).2.2.2 (d j) (hd j)
  have hQ := Real.one_le_rpow hL (by norm_num : (0:ℝ) ≤ 23/15)
  have hyN (j : ℕ) : ‖y j‖ ≤ (C+B)*L^(23/15:ℝ)*r j^(23/15:ℝ)*‖v j‖ :=
    inserted_norm (u := X (d j)) hL (r_one_le j) hB
      ((X.norm_map _).le.trans (hdN j)) (hyE j)
  refine sum_inserted (R := R) (G := G.operator) (multClosed G freqMeas) V X
    (zero_le_one.trans hCB) hB hM (zero_le_one.trans hQ) hP hs hp (d := d) hd
    (fun j => ⟨hy j,hyCap j⟩) hyN ?_ ?_
  · intro j
    have hj := zero_le_one.trans (r_one_le j)
    exact (hyE j).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (norm_nonneg _) hQ) (by positivity))
  · intro j
    exact top L hL t ht (r j) (r_one_le j) (v j) (d j) (y j)
      (caps j _ (hv j).1).1 (hyCap j).1 (hyN j) (hd j)

end QG.Scalar.Dynamics.Radiation.ShiftRows
