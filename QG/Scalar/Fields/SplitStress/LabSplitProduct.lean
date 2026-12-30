import QG.Scalar.Fields.SplitStress.LabSplitGraph

/-! The ordered split-row field product on the shifted input graph. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open QG.Boson.Removal (graphInverse graphInverse_add graphInverse_iff)
open QG.Canonical.AppliedStress (fifth)
open private regularized_add from QG.Boson.GraphEstimates

set_option autoImplicit false

private theorem labSplitProduct_continuous_of_bound {H : Hilbert} {B : Label → ℝ}
    (hB : Continuous B) (hZero : B 0 = 0) (T : Label → Op H)
    (hAdd : ∀ z w, T (z + w) = T z + T w) (hNorm : ∀ z, ‖T z‖ ≤ B z) :
    Continuous T := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hBound : Tendsto (fun w => B (w - z)) (𝓝 z) (𝓝 0) := by
    have hCont : Continuous (fun w => B (w - z)) := hB.comp (continuous_id.sub continuous_const)
    simpa only [sub_self, hZero] using hCont.tendsto z
  refine squeeze_zero (fun _ => dist_nonneg) (fun w => ?_) hBound
  have hSub : T w - T z = T (w - z) := sub_eq_iff_eq_add.mpr (by rw [← hAdd, sub_add_cancel])
  rw [dist_eq_norm, hSub]
  exact hNorm _

/-- The two successive maximal field actions exist on the freely offset fifth
graph. The value is jointly continuous in time and both Schwartz labels. -/
theorem labSplitProduct {c : Constants} {x : Realized c}
    (a : Shear c) (S : Sectors x.H) (b : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S b) :
    ∃ Y : fifth x → ℝ → Label → Label → x.H.E,
      (∀ v, Continuous (fun p : ℝ × Label × Label => Y v p.1 p.2.1 p.2.2)) ∧
        ∀ v s z w, ∃ y, Graph (x.D.field w).operator (Lab.offset x s v.val) y ∧
          Graph (x.D.field z).operator y (Y v s z w) := by
  let E := x.F.energy
  have hF : x.F = S.fock c.hbar := by
    change x.θ.boundary.fock = _
    rw [hx]
    rfl
  have hScale : PowerScale S c.hbar E := by
    change PowerScale S c.hbar x.F.energy
    rw [hF]
    exact S.energyScale c.quantum
  obtain ⟨B, hB, hZero, hEst⟩ := a.graph_estimates b hScale 1
  choose T U Q hTNorm hUNorm _ hT hU _ using hEst
  have hTAdd := regularized_add a b hScale T hT
  have hG : Function.Injective (graphInverse E 1) := by
    intro v w hvw
    exact graphUnique ((graphInverse_iff hScale.nonnegative 1 _ _).mpr rfl)
      ((graphInverse_iff hScale.nonnegative 1 _ _).mpr hvw)
  have hUAdd (z w : Label) : U (z + w) = U z + U w := by
    ext v
    apply hG
    rw [add_apply, map_add, ← hU (z + w) v, ← hU z v, ← hU w v, hTAdd, add_apply]
  have hTc := labSplitProduct_continuous_of_bound hB hZero T hTAdd hTNorm
  have hUc := labSplitProduct_continuous_of_bound hB hZero U hUAdd hUNorm
  have hSecond (v : fifth x) : ∃ r, Graph (E.power 2) (x.J.symm v.val) r := by
    have hDom : x.J.symm v.val ∈ (E.power 5).domain := v.property.2
    have hFive : Graph (E.power 5) (x.J.symm v.val) (E.power 5 ⟨_, hDom⟩) := ⟨hDom, rfl⟩
    obtain ⟨r, hr, _⟩ := powerMono hScale.nonnegative (by norm_num : (2 : ℝ) ≤ 5) hFive
    exact ⟨r, hr⟩
  choose W hW using hSecond
  have hFree (u : x.H.E) : Continuous (fun s : ℝ => x.F.free s u) := by
    simp_rw [← translations_time x.F]
    have hTime : Continuous (fun s : ℝ => ((-s, 0) : Four)) :=
      continuous_neg.prodMk continuous_const
    exact (translations_strong (hbar := c.hbar) x.F.charge u).comp hTime
  let Y (v : fifth x) (s : ℝ) (z w : Label) : x.H.E :=
    x.J (T z (U w (x.F.free s (W v))))
  refine ⟨Y, ?_, ?_⟩
  · intro v
    have hz : Continuous (fun p : ℝ × Label × Label => p.2.1) := continuous_fst.comp continuous_snd
    have hw : Continuous (fun p : ℝ × Label × Label => p.2.2) := continuous_snd.comp continuous_snd
    exact x.J.continuous.comp ((hTc.comp hz).clm_apply
      ((hUc.comp hw).clm_apply ((hFree (W v)).comp continuous_fst)))
  · intro v s z w
    let q := x.F.free s (W v)
    have hPower : Graph (E.power 2) (x.F.free s (x.J.symm v.val)) q :=
      boundedPreserves (powerMeas 2) (forwardBB c.hbar s) (hW v)
    have hInput : x.F.free s (x.J.symm v.val) = graphInverse E 1 (graphInverse E 1 q) :=
      ((graphInverse_iff hScale.nonnegative 2 _ _).mp
        (by simpa only [Nat.cast_ofNat] using hPower)).trans (graphInverse_add hScale.nonnegative 1 1 q)
    let y := T w (graphInverse E 1 q)
    refine ⟨x.J y, ?_, ?_⟩
    · change Graph (x.D.field w).operator (x.J (x.F.free s (x.J.symm v.val))) (x.J y)
      apply (labSplitGraph_transport a S b hx w _ _).mp
      rw [hInput]
      exact hT w _
    · change Graph (x.D.field z).operator (x.J y) (x.J (T z (U w q)))
      apply (labSplitGraph_transport a S b hx z _ _).mp
      change Graph (a.field S b z).operator (T w (graphInverse E 1 q)) (T z (U w q))
      rw [hU w q]
      exact hT z _

end QG.Scalar.Fields
