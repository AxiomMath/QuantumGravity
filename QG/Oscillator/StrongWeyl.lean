import QG.Oscillator.Schrodinger
import QG.Recognition.SquareLimits
import QG.Recognition.Uniform
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving

/-! Strong continuity of the Weyl displacements in the Schwartz labels and input vectors. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators ContinuousMap InnerProductSpace Topology

namespace QG.Oscillator
open ScalarModel Recognition

variable {n g s : ℕ} {hbar : ℝ} {H : Hilbert}

private theorem continuous_test_integral (a : Test) :
    Continuous (fun b : Test => ∫ x, a x * b x) :=
  (SchwartzMap.integralCLM ℝ volume).continuous.comp
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) a).continuous

private theorem continuous_flat_right (a : Slice) : Continuous (flat a) := by
  have integrable_pair (u v : Test) : Integrable (fun x => u x * v x) volume :=
    (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) u v).integrable
  have he (b : Slice) : flat a b = (∫ x, a.2 x * b.2 x) +
      ∑ i : Axis, ∑ j : Axis, ∫ x, a.1.val i j x * b.1.val i j x := by
    rw [flat, integral_add (integrable_pair _ _) (integrable_finsetSum _ fun i _ =>
      integrable_finsetSum _ fun j _ => integrable_pair (a.1.val i j) (b.1.val i j)),
      integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => integrable_pair _ _)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    exact integral_finsetSum _ fun j _ => integrable_pair _ _
  rw [show flat a = (fun b : Slice => (∫ x, a.2 x * b.2 x) +
    ∑ i : Axis, ∑ j : Axis, ∫ x, a.1.val i j x * b.1.val i j x) from funext he]
  apply ((continuous_test_integral a.2).comp continuous_snd).add
  apply continuous_finsetSum _
  intro i _
  apply continuous_finsetSum _
  intro j _
  apply (continuous_test_integral (a.1.val i j)).comp
  exact (continuous_apply j).comp ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst))

/-- Frame coordinates are continuous in the Schwartz topology. -/
theorem continuous_project (B : Resolution g s) : Continuous B.project :=
  (PiLp.continuous_toLp 2 (fun _ : Fin (g + s) => ℝ)).comp
    (continuous_pi fun i => continuous_flat_right (B.frame i))

private theorem continuous_translation : Continuous (fun a : Coord n × Osc n => translation a.1 a.2) := by
  let tr (q : Coord n) : C(Coord n, Coord n) := ⟨fun x => x - q, continuous_id.sub continuous_const⟩
  have htr : Continuous tr := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact continuous_snd.sub continuous_fst
  have ht := (continuous_snd : Continuous (Prod.snd : Coord n × Osc n → Osc n)).compMeasurePreservingLp
    (htr.comp continuous_fst) (fun a => measurePreserving_sub_right volume a.1) ENNReal.ofNat_ne_top
  exact ht

private def coordPhase (hbar : ℝ) (a : Coord n × Coord n) (x : Coord n) : ℝ :=
  ⟪a.2, x - (2 : ℝ)⁻¹ • a.1⟫_ℝ / hbar

private def coordModulation (hbar : ℝ) (a : Coord n × Coord n) : Osc n ≃ₗᵢ[ℂ] Osc n :=
  modulation (coordPhase hbar a) (by unfold coordPhase; fun_prop)

private theorem continuous_coordModulation (hbar : ℝ) (f : Osc n) :
    Continuous (fun a : Coord n × Coord n => coordModulation hbar a f) := by
  let F (a : Coord n × Coord n) (x : Coord n) := Complex.exp (Complex.I * (coordPhase hbar a x : ℂ)) * f x
  have hae (a : Coord n × Coord n) : (coordModulation hbar a f : Coord n → ℂ) =ᵐ[volume] F a :=
    modulation_apply _ _ _
  have hF (a : Coord n × Coord n) : MemLp (F a) 2 volume :=
    (memLp_congr_ae (hae a)).mp (Lp.memLp _)
  have he (a : Coord n × Coord n) : coordModulation hbar a f = sqRep volume (F a) := by
    rw [sqRepEq (hF a)]
    exact Lp.ext ((hae a).trans (hF a).coeFn_toLp.symm)
  have hnorm (a : Coord n × Coord n) (x : Coord n) : ‖F a x‖ = ‖f x‖ := by
    simp only [F, norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
  rw [continuous_iff_continuousAt]
  intro a
  unfold ContinuousAt
  simp_rw [he]
  refine sqDominated hF (hF a) ((sqInt (Lp.memLp f)).const_mul (4 : ℝ)) ?_ ?_
  · exact Eventually.of_forall fun b => ae_of_all _ fun x => by
      calc
        ‖F b x - F a x‖ ^ 2 ≤ (‖F b x‖ + ‖F a x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2
        _ = 4 * ‖f x‖ ^ 2 := by rw [hnorm, hnorm]; ring
  · exact ae_of_all _ fun x => (show Continuous (fun b => F b x) by unfold F coordPhase; fun_prop).tendsto a

/-- The coordinate Weyl displacement acts continuously on positions, momenta and vectors. -/
theorem continuous_weylCoord (hbar : ℝ) :
    Continuous (fun a : (Coord n × Coord n) × Osc n => weylCoord hbar a.1.1 a.1.2 a.2) := by
  have hargs : Continuous (fun a : (Coord n × Coord n) × Osc n => (a.1.1, a.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have ht := (continuous_translation (n := n)).comp hargs
  have he (a : Coord n × Coord n) (v : Osc n) : weylCoord hbar a.1 a.2 v =
      coordModulation hbar a (translation a.1 v) := rfl
  simp only [he]
  have h := continuousAction (fun a : (Coord n × Coord n) × Osc n => coordModulation hbar a.1)
    (fun f => (continuous_coordModulation hbar f).comp continuous_fst) ht
  simpa only [Function.comp_def] using h

/-- The displacement is jointly continuous in its Schwartz label and the Hilbert input. -/
theorem continuous_disp (hh : 0 < hbar) (B : Resolution g s) (U : H.E ≃ₗᵢ[ℂ] Osc (g + s)) :
    Continuous (fun x : Label × H.E => disp hh B U x.1 x.2) := by
  have hp := continuous_project B
  have hcoords : Continuous (fun x : Label × H.E => ((B.project x.1.1, B.project x.1.2), U x.2)) :=
    ((hp.comp continuous_fst.fst).prodMk (hp.comp continuous_fst.snd)).prodMk
      (U.continuous.comp continuous_snd)
  simp only [disp, LinearIsometryEquiv.trans_apply]
  have hw := (continuous_weylCoord (n := g + s) hbar).comp hcoords
  simpa only [Function.comp_def] using U.symm.continuous.comp hw

end QG.Oscillator
