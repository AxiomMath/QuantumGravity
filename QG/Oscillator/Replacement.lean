import QG.Oscillator.ProductControl
import QG.Oscillator.Regularized

/-! Volume I, finite replacement. The estimates act on all vectors after
exp(−a√N), and on the exact common vacuum without regularization.
The error may be tested in any prescribed integer number graph. -/

noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {g s r w h k m J : ℕ} {hbar a C L R ε : ℝ}
variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U

/-- Both comparisons use the subtracted generators and all their successive domains. -/
structure ProductComparison (E F : Spectrum H) (v : H.E) (k m : ℕ) (a R ε : ℝ) : Prop where
  regularized : ∀ (B : Resolution g s) (l : List ProductLetter),
    l.length ≤ k → BoundedProduct B R l → ∃ T : Op H, ‖T‖ < ε ∧ ∀ x : H.E, ∃ y z,
      productGraph hh B U E l (regularizer hh U a x) y ∧
      productGraph hh B U F l (regularizer hh U a x) z ∧
      T x = y - z ∧ (number hh U).graphBound m (T x) (ε * ‖x‖)
  ground : ∀ (B : Resolution g s) (l : List ProductLetter),
    l.length ≤ k → BoundedProduct B R l → ∃ y z,
      productGraph hh B U E l v y ∧ productGraph hh B U F l v z ∧
      ‖y-z‖ < ε ∧ ∃ t, Graph (numberOp hh U m) (y-z) t ∧ ‖t‖ < ε

theorem number_bound_of_weight {d : Occupation (g+s) → ℝ} (hd : ∀ j, shiftLevel j ≤ d j)
    {x : H.E} {M : ℝ} (hx : (weightSpectrum b d).graphBound m x M) :
    ‖x‖ ≤ M ∧ (number hh U).graphBound m x M := by
  have hc : PowerEstimate (weightSpectrum b d) (weightSpectrum b shiftLevel) m m 1 :=
    weightEstimate b (fun j => (shiftLevel_one j).trans (hd j)) shiftLevel_one zero_le_one
      (fun j => by
        rw [one_mul]
        exact Real.rpow_le_rpow (shiftLevel_pos j).le (hd j) (Nat.cast_nonneg _))
  rw [shiftLevel_spectrum] at hc
  obtain ⟨y,hy,hy'⟩ := hx
  obtain ⟨z,hz,hz'⟩ := hc x y hy
  rw [one_mul] at hz'
  exact ⟨(numberGraph_norm_le hh U m hz).trans (hz'.trans hy'),z,hz,hz'.trans hy'⟩

/-- Choose the product constant before the tolerance, the weight, the
matrices, the resolution and the individual words. -/
theorem compare_products (r w h k m : ℕ) (hm : k + m ≤ h) (ha : 0 < a)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ D : ℝ, 0 < D ∧ ∀ {δ d T V E F},
      ProductBounds b r w h (a/4) C L δ d T V E F →
      ∀ f, ‖bandVector b r f‖ = 1 → ∀ ε, D * δ < ε →
        ProductComparison hh U E F (bandVector b r f) k m a R ε := by
  obtain ⟨K,hK,hest⟩ := product_estimate hh U r w h k m hm
    (show 0 < a/4 by positivity) le_rfl (by linarith : a/4 + a/4 < a) hC hL hR
  let M := max (Real.exp a) (Real.exp (a * Real.sqrt (1 + (r:ℝ))))
  have hM : 0 < M := (Real.exp_pos _).trans_le (le_max_left _ _)
  have hK' := zero_lt_one.trans_le hK
  refine ⟨K*M,mul_pos hK' hM,?_⟩
  intro δ d T V E F hb f hf ε he
  let D := K*M*δ
  have hδ := hb.tolerance
  have hD : 0 ≤ D := mul_nonneg (mul_pos hK' hM).le hδ
  have estimate (B : Resolution g s) (l : List ProductLetter)
      (hl : l.length ≤ k) (hr : BoundedProduct B R l) (x : H.E) (t : ℝ)
      (hx : (weightSpectrum b (growth a)).graphBound 1 x (M*t)) :
      ∃ y z, productGraph hh B U E l x y ∧ productGraph hh B U F l x z ∧
        ‖y-z‖ ≤ D*t ∧ (number hh U).graphBound m (y-z) (D*t) := by
    obtain ⟨u,hu,hu'⟩ := hx
    obtain ⟨y,z,hy,hz,_,v,hv,hv'⟩ := hest hb B l hl hr x u hu
    refine ⟨y,z,hy,hz,number_bound_of_weight hh U hb.lower ⟨v,hv,hv'.trans ?_⟩⟩
    exact (mul_le_mul_of_nonneg_left hu' (mul_nonneg hK'.le hδ)).trans_eq (by unfold D; ring)
  constructor
  · intro B l hl hr
    have aux (x : H.E) := estimate B l hl hr (regularizer hh U a x) ‖x‖ (by
      obtain ⟨u,hu,hu'⟩ := regularizer_growth_bound hh U ha.le x
      exact ⟨u,hu,hu'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))⟩)
    obtain ⟨P,hP,hpair⟩ := exists_boundedProductDifference E F (regularizer hh U a) l hD
      (hh := hh) (B := B) (U := U) (fun x => by
        obtain ⟨y,z,hy,hz,hb',_⟩ := aux x
        exact ⟨y,z,hy,hz,hb'⟩)
    refine ⟨P,hP.trans_lt he,fun x => ?_⟩
    obtain ⟨y,z,hy,hz,hp⟩ := hpair x
    obtain ⟨u,v,hu,hv,_,t,ht,ht'⟩ := aux x
    rw [productGraph_unique hu hy,productGraph_unique hv hz] at ht
    exact ⟨y,z,hy,hz,hp,t,hp.symm ▸ ht,
      ht'.trans (mul_le_mul_of_nonneg_right he.le (norm_nonneg _))⟩
  · intro B l hl hr
    obtain ⟨y,hy,hy'⟩ := lowBand_growth_bound b (r := r) ha.le (bandVector b r f)
      (fun j hj => by rw [repr_bandVector, ite_eq_right hj.not_ge])
    rw [hf,mul_one] at hy'
    obtain ⟨u,v,hu,hv,h₁,z,hz,h₂⟩ := estimate B l hl hr (bandVector b r f) 1
      ⟨y,hy,by rw [mul_one]; exact hy'.trans (le_max_right _ _)⟩
    rw [mul_one] at h₁ h₂
    exact ⟨u,v,hu,hv,h₁.trans_lt he,z,hz,h₂.trans_lt he⟩

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {σ : Fin (g+s) → ℂ} {b₀ κ : X → ℝ} {K : X → Entries (g+s)}
    {f : X → Occupation (g+s) → ℂ} {P : X → PhasePoly (g+s)} {Δ S : ℝ}

/-- Volume I · Finite replacement with independent symbol and mixed-product accuracies. The
comparison includes the empty word. Set h ≥ max 1 (k+m) for length k and output order m. -/
theorem matrix_polynomial (hn : 0 < g+s) (hσ : ∀ i, σ i ^ 2 = 1) (J k m : ℕ)
    (hh' : 1 ≤ h) (hm : k+m ≤ h) (hb : BandFamily σ r b₀ κ K f Δ)
    (hP : SymbolFamily P) (hpar : ∀ x, RealEven σ (P x))
    (ha : 0 < a) (hR : 0 ≤ R) (hS : 0 ≤ S) :
    ∃ (C : GraphConstants r) (F : X → Spectrum H), ∀ ρ ε : ℝ, 0 < ρ → 0 < ε →
      ∃ (δ : ℝ) (d : Occupation (g+s) → ℝ) (M : X → PhasePoly (g+s)) (A : X → Spectrum H),
        0 < δ ∧ δ < ρ ∧ SymbolFamily M ∧ ∀ x,
          MatrixFit hh U σ J r h (guardExponent (a/4) h) S δ C d
            (b₀ x) (κ x) (K x) (f x) (P x) (M x) (F x) (A x) ∧
          ProductComparison hh U (addSpectrum (A x) (-κ x)) (addSpectrum (F x) (-κ x))
            (bandVector b r (f x)) k m a R ε := by
  have hsmall : 0 < a/4 := by positivity
  obtain ⟨C,F,hfit⟩ := graph_fit hh U hn hσ J hh' hb hP hpar (guardExponent_pos hsmall h) hS
  obtain ⟨D,hD,hcomp⟩ := compare_products hh U r C.width h k m hm ha
    (C.productBound_pos (g+s) h).le C.steps.le hR
  refine ⟨C,F,fun ρ ε hρ hε => ?_⟩
  obtain ⟨δ,hδ,hd⟩ := exists_between (lt_min hρ (div_pos hε hD))
  obtain ⟨d,M,A,hM,hx⟩ := hfit δ hδ
  refine ⟨δ,d,M,A,hδ,hd.trans_le (min_le_left _ _),hM,fun x => ⟨hx x,?_⟩⟩
  exact hcomp ((hx x).product_bounds hsmall hδ.le) _ (hx x).ground.unit ε
    ((lt_div_iff₀' hD).mp (hd.trans_le (min_le_right _ _)))

end QG.Oscillator
