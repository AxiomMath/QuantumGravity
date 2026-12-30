import QG.Scalar.Measurements.Stations.Pulses.StationMomentEstimate
import QG.Scalar.Measurements.Stations.Pulses.StationMomentCore
import QG.Scalar.Measurements.Stations.Pulses.StationMomentAdjoint

/-! Ordered products of three centred quadratics on algebraic and spectral ladders. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.Shares
open scoped InnerProductSpace Classical Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 1300000

theorem stationMomentBare_core {ι σ : Type} [Fintype ι] [Fintype σ] {H K : Hilbert}
    (V : (ι → ℕ) → K.E → H.E) (a : ℕ) (b : σ → ι → Option Bit) (v : σ → K.E) :
    stationMomentBare V a b v ∈ stationMomentCore V := by
  refine (stationMomentCore V).sum_mem fun t _ => ?_
  refine (stationMomentCore V).sum_mem fun r _ => (stationMomentCore V).smul_mem _ ?_
  exact Submodule.subset_span ⟨(stationLetterNumber a r, v t), rfl⟩

private theorem momentOrderedPair {β : Type} {H : Hilbert} (V : Submodule ℂ H.E)
    (Q T : β → Module.End ℂ H.E)
    (h : ∀ j v, v ∈ V → Q j v ∈ V ∧ ∀ z ∈ V, ⟪Q j v,z⟫_ℂ = ⟪v,T j z⟫_ℂ)
    (hT : ∀ j v, v ∈ V → T j v ∈ V)
    (l : List β) (v : H.E) (hv : v ∈ V) :
    (l.map Q).reverse.prod v ∈ V ∧ (l.map T).prod v ∈ V ∧
      ∀ z ∈ V, ⟪(l.map Q).reverse.prod v,z⟫_ℂ = ⟪v,(l.map T).prod z⟫_ℂ := by
  induction l generalizing v with
  | nil => exact ⟨hv,hv,fun _ _ => rfl⟩
  | cons j l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, Module.End.mul_apply]
    have h₀ := ih _ (h j v hv).1
    refine ⟨h₀.1,hT j _ (ih v hv).2.1,?_⟩
    intro z hz
    exact (h₀.2.2 z hz).trans ((h j v hv).2 _ (ih z hz).2.1)

/-- The vector estimate uses the ladder identities and symmetry on the
algebraic number span. The constant is uniform in the site and idle spaces. -/
theorem stationMomentVector_algebraic {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι] {H K : Hilbert}
    (V : (ι → ℕ) → K.E → H.E)
    (_hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E), StationMomentLadder V R →
    (∀ i v, v ∈ stationMomentCore V → R i v ∈ stationMomentCore V ∧
      ∀ z ∈ stationMomentCore V, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ) →
    ∀ {σ β : Type} [Fintype σ] [Fintype β] (q : ι → Option Bit) (b : σ → ι → Option Bit),
    Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
    ∀ (v : σ → K.E) (l : List β), Fintype.card β ≤ 3 → l.Nodup → (∀ j, j ∈ l) →
    ∀ M : β → Matrix (ι × Bool) (ι × Bool) ℝ,
      let w := stationMomentBare V a b v
      let Q := stationMomentQuadratic R (stationMomentBase a q)
      let z := (l.map (fun j => Q (M j))).reverse.prod w
      z ∈ stationMomentCore V ∧ ‖z‖ ≤ C * (∏ j, ‖M j‖) * ‖w‖ := by
  obtain ⟨D,hD,h⟩ := stationMomentEstimate ha
  refine ⟨Real.sqrt D,Real.sqrt_nonneg _,?_⟩
  intro ι _ H K V hV R hR hcore σ β _ _ q b hb hq v l hk hl hc M w Q z
  let core := stationMomentCore V
  have hw : w ∈ core := stationMomentBare_core V a b v
  have hadj := stationMomentAdjoint ha q core R hcore
  have hpair := momentOrderedPair core (fun j => Q (M j)) (fun j => Q (M j)ᵀ)
    (fun j => hadj (M j)) (fun j u hu => (hadj (M j)ᵀ u hu).1) l w hw
  refine ⟨hpair.1,?_⟩
  let L : List (β ⊕ β) := l.map Sum.inl ++ l.reverse.map Sum.inr
  let N : β ⊕ β → Matrix (ι × Bool) (ι × Bool) ℝ := Sum.elim M (fun j => (M j)ᵀ)
  have hcount : Fintype.card (β ⊕ β) ≤ 6 := by rw [Fintype.card_sum]; omega
  have hL : L.Nodup := by
    have hr : l.reverse.Nodup := List.nodup_reverse.mpr hl
    refine (hl.map Sum.inl_injective).append (hr.map Sum.inr_injective) ?_
    intro i hi hi'
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hi
    simp at hi'
  have hall (j : β ⊕ β) : j ∈ L := by
    cases j <;> simp [L,hc]
  have hn : (∏ j, ‖N j‖) = (∏ j, ‖M j‖)^2 := by
    rw [Fintype.prod_sum_type, _root_.sq]
    simp only [N, Sum.elim_inl, Sum.elim_inr, Matrix.frobenius_norm_transpose]
  have hinner : ⟪z,z⟫_ℂ = ⟪w,(L.map (fun j => Q (N j))).reverse.prod w⟫_ℂ := by
    refine (hpair.2.2 z hpair.1).trans ?_
    simp only [L,N,List.map_append,List.map_map,Function.comp_def,Sum.elim_inl,
      Sum.elim_inr,List.map_reverse,List.reverse_append,List.reverse_reverse,
      List.prod_append,Module.End.mul_apply,z]
  have he : ‖⟪w,(L.map (fun j => Q (N j))).reverse.prod w⟫_ℂ‖ ≤
      D * (∏ j, ‖N j‖) * ‖w‖^2 :=
    h V hV R hR q b hb hq v L hcount hL hall N
  have hp : 0 ≤ ∏ j, ‖M j‖ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [← hinner, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_norm, hn] at he
  rw [mul_pow, mul_pow, Real.sq_sqrt hD]
  exact he

/-- The spectral realization supplies the symmetric ladder on the column span. -/
theorem stationMomentVector {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (0:ℝ), ∀ {ι : Type} [Fintype ι] {H K : Hilbert}
    (V : (ι → ℕ) → K.E → H.E)
    (_hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (A : ι × Bool → Spectrum H),
    (∀ (i : ι) (s : Bool) (n : ι → ℕ) (v : K.E),
      Graph (A (i,s)).operator (V n v)
        (stationMomentStep s (n i) true • V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • V (changeNumber n i (n i-1)) v)) →
    ∃ R : ι × Bool → Module.End ℂ H.E, StationMomentLadder V R ∧
    (∀ i, ∀ u ∈ stationMomentCore V,
      R i u ∈ stationMomentCore V ∧ Graph (A i).operator u (R i u)) ∧
    ∀ {σ β : Type} [Fintype σ] [Fintype β] (q : ι → Option Bit) (b : σ → ι → Option Bit),
    Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
    ∀ (v : σ → K.E) (l : List β), Fintype.card β ≤ 3 → l.Nodup → (∀ j, j ∈ l) →
    ∀ M : β → Matrix (ι × Bool) (ι × Bool) ℝ,
      let w := stationMomentBare V a b v
      let Q := stationMomentQuadratic R (stationMomentBase a q)
      let z := (l.map (fun j => Q (M j))).reverse.prod w
      z ∈ stationMomentCore V ∧ ‖z‖ ≤ C * (∏ j, ‖M j‖) * ‖w‖ := by
  obtain ⟨C,hC,hproduct⟩ := stationMomentVector_algebraic ha
  refine ⟨C,hC,?_⟩
  intro ι _ H K V hV A hA
  obtain ⟨R,hR,hcore⟩ := stationMomentCore_actions V A hA
  exact ⟨R,hR,fun i u hu => ⟨(hcore i u hu).1,(hcore i u hu).2.1⟩,
    hproduct V hV R hR (fun i u hu => ⟨(hcore i u hu).1,(hcore i u hu).2.2⟩)⟩

end QG.Scalar.Measurements.Stations
