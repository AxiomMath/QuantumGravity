import QG.Scalar.Scattering.DatedPackets.DatedRotationPair
import QG.Spectral.Weights

/-! The chronological Taylor polynomial is additive on its physical
domain. Establish the graphs for each summand before applying linearity. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace ContDiff

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields Recognition Spectral

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {G : Spectrum x.H}

variable {Z : Unitary x.H x.H} {Γ : Fin 2 → Spectrum x.H}

open Finset

private theorem datedColourTerm_sum {ι : Type} [Fintype ι] (v : ι → x.H.E) (k : ℕ)
    (hg : ∀ i, ∀ b < k, Graph G.operator ((datedColourApply G)^[b] (v i))
      ((datedColourApply G)^[b+1] (v i))) :
    datedColourTerm c G k (∑ i, v i) = ∑ i, datedColourTerm c G k (v i) := by
  have he (b : ℕ) (hb : b ≤ k) :
      (datedColourApply G)^[b] (∑ i, v i) = ∑ i, (datedColourApply G)^[b] (v i) := by
    induction b with
    | zero => rfl
    | succ b ih =>
      rw [Function.iterate_succ_apply', ih (by omega)]
      apply datedColourApply_eq
      simpa only [one_smul] using graphSum univ (fun _ : ι => (1 : ℂ)) (fun i => hg i b hb)
  simp only [datedColourTerm, he k le_rfl, smul_sum]

/-- Distribution through the two unbounded generators on a common low ball. -/
theorem DatedRotation.distribute (h : DatedRotation x S Z Γ) (m b a : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ {ι : Type} [Fintype ι] (v : ι → x.H.E),
      (∀ i, v i ∈ orderedLow S m) → (∀ i, boundedEnergy x (c.hbar * (1/L)) (v i)) →
      datedColourPair c Γ b a (∑ i, v i) = ∑ i, datedColourPair c Γ b a (v i) := by
  have hhalf : (0 : ℝ) < 1/2 := by norm_num
  filter_upwards [(h.step 0).iterate m b hhalf, (tendsto_rpow_atTop hhalf).eventually
    ((h.step 1).iterate (m+b) a hhalf), eventually_gt_atTop (0 : ℝ)] with L h₀ h₁ hL
  intro ι _ v hv he
  have hfirst (i : ι) := h₀ (v i) (hv i) (he i)
  have hsecond (i : ι) : ∀ l < a,
      Graph (Γ 1).operator
        ((datedColourApply (Γ 1))^[l] (datedColourTerm c (Γ 0) b (v i)))
        ((datedColourApply (Γ 1))^[l+1] (datedColourTerm c (Γ 0) b (v i))) := by
    let y := datedColourTerm c (Γ 0) b (v i)
    have hy : y ∈ orderedLow S (m+b) := Submodule.smul_mem _ _ (hfirst i).2.1
    have he' : boundedEnergy x (c.hbar * (1/L ^ (1/2 : ℝ))) y := by
      rw [one_div, ← Real.rpow_neg hL.le, show -(1/2 : ℝ) = -1 + 1/2 by norm_num]
      unfold boundedEnergy y datedColourTerm
      rw [map_smul, (hfirst i).2.2.1]
    exact (h₁ y hy he').1
  unfold datedColourPair
  rw [datedColourTerm_sum v b (fun i => (hfirst i).1)]
  exact datedColourTerm_sum _ _ hsecond

end QG.Scalar.Scattering
