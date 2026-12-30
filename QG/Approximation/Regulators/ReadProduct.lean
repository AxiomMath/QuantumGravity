import QG.Approximation.Regulators.Demand
import QG.Oscillator.ProductAction

/-! Read a product only through its successive graphs. Value selection agrees with every supplied run on those graphs. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral

variable {H : Hilbert} {g s n : ℕ} {hbar ε : ℝ} {hh : 0 < hbar} {B : Resolution g s}
    {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)} {x y : Outcome H} {t : WordTest} {O : ScalarModel.Oscillator H hbar g s}

def computed (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
    (x : Outcome H) : Cutoffs.Values H := by
  classical
  exact fun _ w z =>
    if h : ∃ v, productGraph hh B U x.energy (w.map (sampleLetter hbar z)) x.vacuum v
    then h.choose else 0

theorem computed_eq {w : Cutoffs.Mixed n} {z : Cutoffs.Sample n} {v : H.E}
    (h : productGraph hh B U x.energy (w.map (sampleLetter hbar z)) x.vacuum v) :
    computed hh B U x n w z = v := by
  rw [computed,dite_eq_left (show ∃ _, _ from ⟨v,h⟩)]
  exact productGraph_unique (Exists.choose_spec _) h

theorem Charge.values (h : Charge hh U t x y ε) (B : Resolution g s)
    {w : Cutoffs.Mixed n} {z : Cutoffs.Sample n} (hw : w.length ≤ t.k)
    (hz : BoundedProduct B t.R (w.map (sampleLetter hbar z))) :
    dist (computed hh B U x n w z) (computed hh B U y n w z) ≤ ε := by
  obtain ⟨v,v',hv,hv',hb⟩ := h.products.ground B _ (by rwa [List.length_map]) hz
  rw [dist_eq_norm_sub,computed_eq hv,computed_eq hv']
  exact hb.norm

theorem run_graph {X : Cutoffs.Values H} (hX : Cutoffs.Runs O.dyn X)
    (hd : ∀ z, O.dyn.S.act (.disp z) = disp hh B U z)
    (hf : O.dyn.field = fields hh B U) (w : Cutoffs.Mixed n) (z : Cutoffs.Sample n) :
    productGraph hh B U O.dyn.energy (w.map (sampleLetter hbar z)) O.dyn.S.vacuum (X n w z) := by
  induction w with
  | nil => exact (hX.start n z).symm
  | cons m w ih =>
    refine ⟨_,ih,?_⟩
    have he := hX.step n m w z
    cases m with
    | energy => exact he
    | heat i =>
      exact (Recognition.everywhereGraph (Cutoffs.flight O.dyn (z.1 i).2.2 (z.2 i))).mp he
    | disp i =>
      have hv : O.dyn.S.act (.disp (Cutoffs.labelAt z i)) (X n w z) = X n (.disp i :: w) z :=
        (Recognition.everywhereGraph (O.dyn.S.act
          (.disp (Cutoffs.labelAt z i))).toLinearIsometry.toContinuousLinearMap).mp he
      rw [hd] at hv
      exact hv
    | gen i =>
      change Graph (fields hh B U (Cutoffs.labelAt z i)).operator _ _
      rw [← hf]
      exact he
    | dir i =>
      change Graph (fields hh B U (z.1 i).2.1).operator _ _
      rw [← hf]
      exact he

theorem computed_run {X : Cutoffs.Values H} (hX : Cutoffs.Runs O.dyn X)
    (hd : ∀ z, O.dyn.S.act (.disp z) = disp hh B U z)
    (hf : O.dyn.field = fields hh B U) :
    computed hh B U (outcome O) = X := by
  funext n w z
  exact computed_eq (run_graph hX hd hf w z)

end QG.Approximation
