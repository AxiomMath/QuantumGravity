import QG.Canonical.AppliedStress
import QG.Witness.Frames
import QG.Spectral.Powers

/-! The transported fifth-power graph cost belongs to the reached density. -/

noncomputable section

open MeasureTheory Set
open scoped Classical ENNReal

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab Witness Canonical.AppliedStress

private def graphSquareMass {H : Hilbert} (A : Spectrum H) (f : ℝ → ℂ) (σ : State H) : ℝ≥0∞ :=
  ∫⁻ r, ENNReal.ofReal (‖f r‖ ^ 2) ∂stateLaw σ A

private theorem graphSquareMass_eq {H : Hilbert} (A : Spectrum H) {f : ℝ → ℂ}
    (hf : Measurable f) {σ : State H} {v : ℕ → H.E} (h : ∀ n, Graph (A.mult f) (σ.vec n) (v n)) :
    graphSquareMass A f σ = ∑' n, ENNReal.ofReal (‖v n‖ ^ 2) := by
  unfold graphSquareMass stateLaw
  rw [lintegral_sum_measure]
  apply tsum_congr
  intro n
  rw [Recognition.graphNorm A hf (h n)]
  exact (ofReal_integral_eq_lintegral_ofReal ((A.domain f hf _).mp (h n).choose)
    (ae_of_all _ fun _ => sq_nonneg _)).symm

private theorem graphColumns_of_mass {H : Hilbert} (A : Spectrum H) {f : ℝ → ℂ}
    (hf : Measurable f) (σ : State H) (hm : graphSquareMass A f σ < ⊤) :
    ∃ v : ℕ → (A.mult f).domain, (∀ n, (v n).val = σ.vec n) ∧
      HasSum (fun n => ‖A.mult f (v n)‖ ^ 2) (graphSquareMass A f σ).toReal := by
  have hv (n : ℕ) : σ.vec n ∈ (A.mult f).domain := by
    apply (A.domain f hf _).mpr
    refine ⟨(hf.norm.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun _ => sq_nonneg _)).mpr ?_⟩
    apply lt_of_le_of_lt _ hm
    unfold graphSquareMass stateLaw
    rw [lintegral_sum_measure]
    exact ENNReal.le_tsum (f := fun j => ∫⁻ r, ENNReal.ofReal (‖f r‖ ^ 2) ∂A.law (σ.vec j)) n
  let v (n : ℕ) : (A.mult f).domain := ⟨σ.vec n, hv n⟩
  have hmass := graphSquareMass_eq A hf (σ := σ) (v := fun n => A.mult f (v n))
    (fun n => ⟨hv n, rfl⟩)
  have hsum := ENNReal.hasSum_toReal (hmass ▸ hm.ne)
  rw [← ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top), ← hmass] at hsum
  exact ⟨v, fun _ => rfl, by simpa only [ENNReal.toReal_ofReal (sq_nonneg _)] using hsum⟩

private theorem graphColumns_of_same {H : Hilbert} (A : Spectrum H) {f : ℝ → ℂ}
    (hf : Measurable f) {σ τ : State H} (he : SameState σ τ)
    {v : ℕ → H.E} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ n, Graph (A.mult f) (σ.vec n) (v n))
    (hS : Summable (fun n => ‖v n‖ ^ 2)) (hTotal : (∑' n, ‖v n‖ ^ 2) ≤ B) :
    ∃ u : ℕ → (A.mult f).domain, (∀ n, (u n).val = τ.vec n) ∧
      Summable (fun n => ‖A.mult f (u n)‖ ^ 2) ∧ (∑' n, ‖A.mult f (u n)‖ ^ 2) ≤ B := by
  have hm : graphSquareMass A f τ ≤ ENNReal.ofReal B := by
    rw [graphSquareMass, ← sameLaw A he, ← graphSquareMass]
    rw [graphSquareMass_eq A hf h, ← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hS]
    exact ENNReal.ofReal_le_ofReal hTotal
  obtain ⟨u, hu, hs⟩ := graphColumns_of_mass A hf τ (hm.trans_lt ENNReal.ofReal_lt_top)
  exact ⟨u, hu, hs.summable, hs.tsum_eq.le.trans
    ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hm).trans_eq (ENNReal.toReal_ofReal hB))⟩

variable {c : Constants} {x : Realized c} {R : Smoothing} {d : ℝ}
  {I : Set ℝ} {g : Metric4} {p : Four} {L : Clock R I d g p}

/-- Every square presentation of the same density has transported
fifth-power columns on the identical clock. One bound applies at every
proper date. The factor four combines the two transported graph tests. -/
theorem reachedColumns_of_same_read {σ τ : State x.H} (D : ReachedColumns L σ)
    (hEq : SameState σ τ) : ∃ E : ReachedColumns L τ, E.bound = 4 * D.bound := by
  let f := QG.Spectral.powerSymbol 5
  have hf : Measurable f := QG.Spectral.powerMeas 5
  have transportedGraph (s : ℝ) (hs : s ∈ tsupport L.kernel) :
      ∃ a : ℕ → (x.F.number.power 5).domain, ∃ b : ℕ → (x.F.energy.power 5).domain,
        (∀ n, (a n).val = x.J.symm (x.wait (L.date s - p.1) (τ.vec n))) ∧
        (∀ n, (b n).val = x.J.symm (x.wait (L.date s - p.1) (τ.vec n))) ∧
        Summable (fun n => ‖(x.F.number.power 5) (a n)‖ ^ 2) ∧
        Summable (fun n => ‖(x.F.energy.power 5) (b n)‖ ^ 2) ∧
        (∑' n, ‖(x.F.number.power 5) (a n)‖ ^ 2) ≤ D.bound ∧
        (∑' n, ‖(x.F.energy.power 5) (b n)‖ ^ 2) ≤ D.bound := by
    let U := (x.wait (L.date s - p.1)).trans x.J.symm
    let σs := inFrame U σ
    let τs := inFrame U τ
    have hp : SameState σs τs := fun P => by
      rw [pushed U σ, pushed U τ, hEq]
    let z (n : ℕ) := onColumn L (D.col n) s hs
    have hV (n : ℕ) : σs.vec n = x.J.symm (z n).val := by
      change x.J.symm (x.wait (L.date s - p.1) (σ.vec n)) =
        x.J.symm (x.wait (L.date s - p.1) (D.col n).val)
      rw [D.same]
    let a (n : ℕ) := (x.F.number.power 5) ⟨_, (z n).property.1⟩
    let b (n : ℕ) := (x.F.energy.power 5) ⟨_, (z n).property.2⟩
    have hg₁ n : Graph (x.F.number.mult f) (σs.vec n) (a n) := by
      rw [hV]
      exact ⟨(z n).property.1, rfl⟩
    have hg₂ n : Graph (x.F.energy.mult f) (σs.vec n) (b n) := by
      rw [hV]
      exact ⟨(z n).property.2, rfl⟩
    have hle₁ n : ‖a n‖ ^ 2 ≤ weight x (z n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right (norm_nonneg (b n))) _
    have hle₂ n : ‖b n‖ ^ 2 ≤ weight x (z n) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left (norm_nonneg (a n))) _
    have hS₁ := (D.graph s hs).1.of_nonneg_of_le (fun n => sq_nonneg ‖a n‖) hle₁
    have hS₂ := (D.graph s hs).1.of_nonneg_of_le (fun n => sq_nonneg ‖b n‖) hle₂
    obtain ⟨u, hu, hus, hub⟩ := graphColumns_of_same _ hf hp D.nonnegative hg₁ hS₁
      ((hS₁.tsum_le_tsum hle₁ (D.graph s hs).1).trans (D.graph s hs).2)
    obtain ⟨v, hv, hvs, hvb⟩ := graphColumns_of_same _ hf hp D.nonnegative hg₂ hS₂
      ((hS₂.tsum_le_tsum hle₂ (D.graph s hs).1).trans (D.graph s hs).2)
    exact ⟨u, v, hu, hv, hus, hvs, hub, hvb⟩
  choose a b ha hb hsa hsb hBa hBb using transportedGraph
  let col (n : ℕ) : transported x p.1 L.kernel L.date := ⟨τ.vec n, by
    apply (Submodule.mem_iInf _).mpr
    intro ⟨s, hs⟩
    exact ⟨ha s hs n ▸ (a s hs n).property, hb s hs n ▸ (b s hs n).property⟩⟩
  let E : ReachedColumns L τ := {
    col := col
    same := fun _ => rfl
    bound := 4 * D.bound
    nonnegative := mul_nonneg (by norm_num) D.nonnegative
    graph := fun s hs => by
      have hw n : weight x (onColumn L (col n) s hs) =
          ‖x.F.number.power 5 (a s hs n)‖ + ‖x.F.energy.power 5 (b s hs n)‖ := by
        unfold weight
        rw [show (⟨x.J.symm (onColumn L (col n) s hs).val, (onColumn L (col n) s hs).property.1⟩ : (x.F.number.power 5).domain) =
          a s hs n from Subtype.ext (ha s hs n).symm]
        rw [show (⟨x.J.symm (onColumn L (col n) s hs).val, (onColumn L (col n) s hs).property.2⟩ : (x.F.energy.power 5).domain) =
          b s hs n from Subtype.ext (hb s hs n).symm]
      have hupper n : weight x (onColumn L (col n) s hs) ^ 2 ≤
          2 * (‖x.F.number.power 5 (a s hs n)‖ ^ 2 + ‖x.F.energy.power 5 (b s hs n)‖ ^ 2) := by
        rw [hw]
        nlinarith [sq_nonneg (‖x.F.number.power 5 (a s hs n)‖ - ‖x.F.energy.power 5 (b s hs n)‖)]
      have hm := ((hsa s hs).add (hsb s hs)).mul_left (2 : ℝ)
      have hS := hm.of_nonneg_of_le (fun _ => sq_nonneg _) hupper
      refine ⟨hS, (hS.tsum_le_tsum hupper hm).trans ?_⟩
      rw [tsum_mul_left, (hsa s hs).tsum_add (hsb s hs)]
      linarith [hBa s hs, hBb s hs] }
  exact ⟨E, rfl⟩

end QG.Scalar.Laboratory
