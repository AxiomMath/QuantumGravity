import QG.Cutoffs.ProductSlots
import QG.Cutoffs.Damping
import QG.Approximation.Regulators.PowerRead

/-! A closed comparison with a fixed second product. Only the first
output is approximated. Its convergence is taken on the number graph,
with no regularity assumption on the second output. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Cutoffs
open ScalarModel Oscillator QG.Approximation Spectral

variable {H : Hilbert} {ι : Type} {g s k : ℕ} {hbar ε : ℝ}
    {hh : 0 < hbar} {B : Resolution g s} {U : H.E ≃ₗᵢ[ℂ] Osc (g+s)}
    {F G : Spectrum H} {p : List ProductLetter} {x v y z : H.E}

theorem fixedProductComparison {f : Filter ι} [f.NeBot] {E : ι → Spectrum H}
    {a u w : ι → H.E}
    (h : ∀ᶠ i in f, ∃ v₁ v₂,
      productGraph hh B U (E i) p (a i) v₁ ∧ productGraph hh B U F p y v₂ ∧
      InPower (occupationBasis hh U) k (v₁-v₂) ε)
    (hr : ∀ᶠ i in f, productGraph hh B U (E i) p (a i) (u i))
    (hg : ∀ᶠ i in f, Graph (numberOp hh U k) (u i) (w i))
    (hR : productGraph hh B U G p x v)
    (hG : Graph (numberOp hh U k) v z) (hw : Tendsto w f (𝓝 z)) :
    ∃ v₁ v₂, productGraph hh B U G p x v₁ ∧ productGraph hh B U F p y v₂ ∧
      InPower (occupationBasis hh U) k (v₁-v₂) ε := by
  let T := numberOp hh U k
  have hright : ∀ᶠ i in f, ∃ t, productGraph hh B U F p y t ∧
      Graph T t (applied T t) ∧ dist (applied T t) (w i) ≤ ε := by
    filter_upwards [h,hr,hg] with i hi hri hgi
    obtain ⟨l,t,hl,ht,hlt⟩ := hi
    rw [productGraph_unique hl hri,InPower,numberScale,shiftLevel_spectrum] at hlt
    obtain ⟨b,hb,hn⟩ := hlt
    obtain ⟨he,hd⟩ := sub_applied hgi hb
    exact ⟨t,ht,he,hd.trans_le hn⟩
  obtain ⟨_,t,ht,he,_⟩ := hright.exists
  have hd : dist (applied T t) z ≤ ε := by
    apply le_of_tendsto (tendsto_const_nhds.dist hw)
    filter_upwards [hright] with i hi
    obtain ⟨t',ht',_,hd⟩ := hi
    rwa [productGraph_unique ht' ht] at hd
  rw [dist_comm,dist_eq_norm] at hd
  refine ⟨v,t,hR,ht,?_⟩
  rw [InPower,numberScale,shiftLevel_spectrum]
  exact ⟨_,graphSub hG he,hd⟩

theorem regularizer_eq_root (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc k) (α : ℝ) :
    regularizer hh U α = rootInput hh U α := by
  unfold regularizer rootInput damping
  simp only [neg_mul]

end QG.Cutoffs
