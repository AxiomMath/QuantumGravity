import QG.Scalar.Fields.SplitStress.LabSplitFinite

/-! Average the split pair before applying the laboratory frame row. -/

noncomputable section

open MeasureTheory
open scoped BigOperators InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Lab Canonical.AppliedStress

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}
  (V : Label → x.H.E) (T : ℝ → Label → Label → fifth x →ₗ[ℂ] x.H.E)
  (hV : Continuous V)
  (hT : ∀ v, Continuous (fun p : ℝ × Label × Label => T p.1 p.2.1 p.2.2 v))
  (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) {h : Mat3} (hh : h.PosDef)

private def labSplitPairAt (n : ℕ) (i j : Index) (h : Mat3) (s : ℝ) (a : Space3) :
    fifth x →ₗ[ℂ] x.H.E :=
  let z := labSplitAxes c h (labSplitBump R n a)
  labSplitPair V T s (z i) (z j)

include hV hT in
private theorem labSplitPairAt_continuousOn (n : ℕ) (i j : Index) (v : fifth x) :
    ContinuousOn (fun p : Mat3 × ℝ × Space3 => labSplitPairAt V T R n i j p.1 p.2.1 p.2.2 v)
      {p | p.1.PosDef} := by
  let z (p : Mat3 × ℝ × Space3) := labSplitAxes c p.1 (labSplitBump R n p.2.2)
  let f (p : Mat3 × ℝ × Space3) := (p.1, p.2.2)
  have hf : Continuous f := continuous_fst.prodMk (continuous_snd.comp continuous_snd)
  have hz (k : Index) : ContinuousOn (fun p => z p k) {p | p.1.PosDef} := by
    change ContinuousOn ((fun q : Mat3 × Space3 => labSplitAxes c q.1 (labSplitBump R n q.2) k) ∘ f)
      {p | p.1.PosDef}
    exact (labSplitBumpAxes_continuousOn c R n k).comp (f := f) (s := {p | p.1.PosDef})
      hf.continuousOn (fun _ hp => hp)
  let g (p : Mat3 × ℝ × Space3) := (p.2.1, z p i, z p j)
  have hg : ContinuousOn g {p | p.1.PosDef} :=
    (continuous_fst.comp continuous_snd).continuousOn.prodMk ((hz i).prodMk (hz j))
  change ContinuousOn ((fun p : ℝ × Label × Label => labSplitPair V T p.1 p.2.1 p.2.2 v) ∘ g)
    {p | p.1.PosDef}
  exact (labSplitPair_continuous V T hV hT v).comp_continuousOn hg

/-- The time-space average of the vacuum-subtracted pair at two fixed axes. -/
def labSplitPairCut (n : ℕ) (r : Space3) (i j : Index) : fifth x →ₗ[ℂ] x.H.E :=
  labSplitAverage (R := R) hρ (labSplitPairAt V T R n i j)
    (labSplitPairAt_continuousOn V T hV hT R n i j) hh r

theorem labSplitPairCut_symmetric {Y : fifth x → ℝ → Label → x.H.E}
    (hPair : ∀ s z w (v u : fifth x), ⟪v.val, T s z w u⟫_ℂ = ⟪Y v s z, Y u s w⟫_ℂ)
    (n : ℕ) (r : Space3) (i j : Index) (u v : fifth x) :
    ⟪u.val, labSplitPairCut V T hV hT R hρ hh n r i j v⟫_ℂ =
      ⟪labSplitPairCut V T hV hT R hρ hh n r i j u, v.val⟫_ℂ :=
  labSplitAverage_symmetric (R := R) hρ (labSplitPairAt V T R n i j)
    (labSplitPairAt_continuousOn V T hV hT R n i j) hh
    (fun s a => labSplitPair_symmetric V T hPair s
      (labSplitAxes c h (labSplitBump R n a) i) (labSplitAxes c h (labSplitBump R n a) j)) r u v

/-- The complex matrix entries are the time-space integrals of the original pairs. -/
theorem labSplitPairCut_inner (n : ℕ) (r : Space3) (i j : Index) (u v : fifth x) :
    ⟪u.val, labSplitPairCut V T hV hT R hρ hh n r i j v⟫_ℂ =
      ∫ p : ℝ × Space3, let z := labSplitAxes c h (labSplitBump R n p.2)
        ((timeBump R ρ p.1 * centerBump R ρ r p.2 : ℝ) : ℂ) *
          ⟪u.val, labSplitPair V T p.1 (z i) (z j) v⟫_ℂ := by
  have hInt := labSplitIntegrable (R := R) (F := fun q s a => labSplitPairAt V T R n i j q s a v)
    hρ (labSplitPairAt_continuousOn V T hV hT R n i j v) hh r
  simp only [labSplitPairCut, labSplitAverage_apply, labSplitIntegral]
  rw [← integral_inner hInt]
  simp only [inner_smul_right_eq_smul, Complex.real_smul, labSplitPairAt]

/-- Applying the frame row to the averaged pairs recovers the physical finite cut. -/
theorem labSplitCut_eq_pairCut_tensor (n : ℕ) (r : Space3) (i j : Index) :
    labSplitCut V T hV hT R hρ hh n r i j =
      labSplitTensor (labSplitPairCut V T hV hT R hρ hh n r) i j := by
  apply LinearMap.ext
  intro v
  let weight (p : ℝ × Space3) := timeBump R ρ p.1 * centerBump R ρ r p.2
  let P (p : ℝ × Space3) (k l : Index) := labSplitPairAt V T R n k l h p.1 p.2
  let F (p : ℝ × Space3) (k l : Index) := weight p • P p k l v
  let trace (p : ℝ × Space3) := ∑ k : Axis, F p k.succ k.succ
  let Q := labSplitPairCut V T hV hT R hρ hh n r
  have hQ (k l : Index) : Q k l v = ∫ p, F p k l := rfl
  have hInt (k l : Index) : Integrable (fun p => F p k l) :=
    labSplitIntegrable (R := R) (F := fun q s a => labSplitPairAt V T R n k l q s a v)
      hρ (labSplitPairAt_continuousOn V T hV hT R n k l v) hh r
  have hTrace : Integrable trace := integrable_finsetSum _ (fun k _ => hInt k.succ k.succ)
  have hTraceValue : (∫ p, trace p) = ∑ k : Axis, Q k.succ k.succ v := by
    simp only [trace, hQ]
    exact integral_finsetSum _ (fun k _ => hInt k.succ k.succ)
  change (∫ p, weight p • labSplitTensor (P p) i j v) = labSplitTensor Q i j v
  cases i using Fin.cases with
  | zero =>
    cases j using Fin.cases with
    | zero =>
      calc
        _ = ∫ p, (1 / 2 : ℝ) • (F p 0 0 + trace p) := by
          apply integral_congr_ae (ae_of_all _ fun p => ?_)
          simp only [labSplitTensor, Fin.cases_zero, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.sum_apply, F, trace, ← Finset.smul_sum, ← smul_add]
          exact smul_comm _ _ _
        _ = _ := by
          rw [integral_smul, integral_add (hInt 0 0) hTrace, ← hQ, hTraceValue]
          simp only [labSplitTensor, Fin.cases_zero, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.sum_apply]
    | succ l => rfl
  | succ k =>
    cases j using Fin.cases with
    | zero => rfl
    | succ l =>
      calc
        _ = ∫ p, F p k.succ l.succ + (kr k l / 2) • (F p 0 0 - trace p) := by
          apply integral_congr_ae (ae_of_all _ fun p => ?_)
          simp only [labSplitTensor, Fin.cases_succ, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.sum_apply, F, trace, ← Finset.smul_sum, ← smul_sub, smul_add]
          rw [smul_comm (weight p) (kr k l / 2)]
        _ = _ := by
          have hScaled : Integrable (fun p => (kr k l / 2) • (F p 0 0 - trace p)) :=
            ((hInt 0 0).sub hTrace).smul (kr k l / 2)
          rw [integral_add (hInt k.succ l.succ) hScaled,
            integral_smul, integral_sub (hInt 0 0) hTrace, ← hQ, ← hQ, hTraceValue]
          simp only [labSplitTensor, Fin.cases_succ, LinearMap.smul_apply, LinearMap.add_apply,
            LinearMap.sub_apply, LinearMap.sum_apply]

end QG.Scalar.Fields
