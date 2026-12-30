import QG.Oscillator.GrowthStep
import QG.Oscillator.WeightStep

/-! Telescope a finite product with the old suffix on the right.
Each left factor spends at most one power of d. All intermediate
inputs and outputs are on the successive spectral graphs. -/
noncomputable section
namespace QG.Oscillator
open ScalarModel Spectral

variable {H : Hilbert} {n g s r w h : ℕ} {hbar a c p C L ε R : ℝ}

/-- A uniform comparison after subtraction. The new generator spends
one power of d and the old generator spends one power of 1+N. -/
structure ProductBounds (b : HilbertBasis (Occupation n) ℂ H.E)
    (r w h : ℕ) (a C L ε : ℝ) (d : Occupation n → ℝ)
    (T V : Entries n) (E F : Spectrum H) : Prop where
  tolerance : 0 ≤ ε
  lower : ∀ j, shiftLevel j ≤ d j
  steps : LogSteps d L
  growth_bound : ∀ j, d j ≤ C * growth a j
  powers : ∀ p : ℝ, 0 ≤ p → p ≤ h → ∀ j, d j ^ p ≤ C * growth a j
  new_positive : E.nonnegative
  old_positive : F.nonnegative
  new_columns : MatrixColumns E.operator b T
  old_columns : MatrixColumns F.operator b V
  new_shift : ∀ i j, T i j ≠ 0 → Shift w i j
  old_shift : ∀ i j, V i j ≠ 0 → Shift w i j
  new_entry : ∀ i j, ‖T i j‖ ≤ C * d j
  old_entry : ∀ i j, ‖V i j‖ ≤ C * shiftLevel j
  error : ∀ i j, ‖T i j - V i j‖ ≤ ε * growth a j
  high : ∀ j, r < level j → ∃ e : ℝ, Graph F.operator (b j) (e • b j)
  time : ∀ p : ℝ, 0 ≤ p → p ≤ h → ∀ ζ x y, Graph ((weightSpectrum b d).power p) x y →
    (weightSpectrum b d).graphBound p (flight E ζ x) (C * ‖y‖)

private theorem zero_bound (A : Spectrum H) (p : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    A.graphBound p 0 t :=
  ⟨0,Recognition.graphMem.mpr (A.power p).graph.zero_mem,by rwa [norm_zero]⟩

private theorem sum_bound {A : Spectrum H} {x y : H.E} {s t u : ℝ}
    (hx : A.graphBound p x s) (hy : A.graphBound p y t) (hu : s+t ≤ u) :
    A.graphBound p (x+y) u := by
  obtain ⟨v,hv,hv'⟩ := hx
  obtain ⟨z,hz,hz'⟩ := hy
  exact ⟨v+z,Recognition.graphMem.mpr ((A.power p).graph.add_mem (Recognition.graphMem.mp hv)
      (Recognition.graphMem.mp hz)),(norm_add_le _ _).trans ((add_le_add hv' hz').trans hu)⟩

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc (g+s))
local notation "b" => occupationBasis hh U
local notation "W" => weightSpectrum b

/-- Apply the distinguished letter to a common old input. -/
private theorem insertion_step (r w h : ℕ) (ha : 0 < a) (hp : 0 ≤ p) (hph : p ≤ h)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 < K ∧ ∀ {ε d T V E F}, ProductBounds b r w h a C L ε d T V E F →
      ∀ (B : Resolution g s) (l : ProductLetter), l.bounded B R →
      ∀ x y v, Graph ((W (growth (a+a))).power 1) x y → productStep hh B U F l x v →
        ∃ z, productStep hh B U E l x z ∧ (W d).graphBound p (z-v) (K*ε*‖y‖) := by
  obtain ⟨K,hK,hi⟩ := generator_and_flight_insertion_bound (w := w) (r := r) b ha hp hC hL hR
  refine ⟨K,hK,?_⟩
  intro ε d T V E F hb B l hl x y v hy hv
  have ht := hi d hb.lower hb.steps (hb.powers p hp hph) hb.growth_bound E F
    hb.new_positive hb.old_positive T V hb.new_columns hb.old_columns hb.new_shift hb.old_shift
    hb.new_entry hb.old_entry ε hb.tolerance hb.error hb.high (hb.time p hp hph) x y hy
  have hzero : (W d).graphBound p (v-v) (K*ε*‖y‖) := by
    rw [sub_self]
    exact zero_bound _ _ (mul_nonneg (mul_nonneg hK.le hb.tolerance) (norm_nonneg _))
  cases l with
  | generator =>
    obtain ⟨z,t,hz,ht,he⟩ := ht.1
    exact ⟨z,hz,graphUnique ht hv ▸ he⟩
  | time ζ =>
    change flight F ζ x = v at hv
    exact ⟨_,rfl,by rw [← hv]; exact ht.2 ζ hl⟩
  | displacement => exact ⟨v,hv,hzero⟩
  | field => exact ⟨v,hv,hzero⟩

/-- Complex dates and projected displacements and field labels are bounded by R. -/
def BoundedProduct (B : Resolution g s) (R : ℝ) (l : List ProductLetter) : Prop :=
  ∀ e ∈ l, e.bounded B R

private theorem product_empty {β K : ℝ} (hβ : β ≤ c) (hK : 1 ≤ K) (he : 0 ≤ ε)
    (B : Resolution g s) (E F : Spectrum H) (d : Occupation (g+s) → ℝ) (m : ℕ)
    {x y : H.E} (hy : Graph ((W (growth c)).power 1) x y) :
    ∃ u v, productGraph hh B U E [] x u ∧ productGraph hh B U F [] x v ∧
      (W (growth β)).graphBound 1 v (K*‖y‖) ∧ (W d).graphBound m (u-v) (K*ε*‖y‖) := by
  obtain ⟨z,hz,hz'⟩ := growth_graph_mono b hβ hy
  refine ⟨x,x,rfl,rfl,⟨z,hz,hz'.trans (le_mul_of_one_le_left (norm_nonneg _) hK)⟩,?_⟩
  rw [sub_self]
  exact zero_bound _ _ (mul_nonneg (mul_nonneg (zero_le_one.trans hK) he) (norm_nonneg _))

/-- For at most k letters, retain m powers of d on the difference.
The reference output retains an exponential graph, with arbitrarily
small strictly positive loss. All bounds precede the matrix choice. -/
theorem product_estimate (r w h k m : ℕ) (hm : k + m ≤ h)
    {β : ℝ} (ha : 0 < a) (hab : a+a ≤ β) (hbc : β < c)
    (hC : 0 ≤ C) (hL : 0 ≤ L) (hR : 0 ≤ R) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {ε d T V E F}, ProductBounds b r w h a C L ε d T V E F →
      ∀ (B : Resolution g s) (l : List ProductLetter), l.length ≤ k → BoundedProduct B R l →
      ∀ x y, Graph ((W (growth c)).power 1) x y →
        ∃ u v, productGraph hh B U E l x u ∧ productGraph hh B U F l x v ∧
          (W (growth β)).graphBound 1 v (K*‖y‖) ∧ (W d).graphBound m (u-v) (K*ε*‖y‖) := by
  induction k generalizing m β with
  | zero =>
    refine ⟨1,le_rfl,?_⟩
    intro ε d T V E F hb B l hl _ x y hy
    have he : l = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hl)
    subst l
    exact product_empty hh U hbc.le le_rfl hb.tolerance B E F d m hy
  | succ k ih =>
    obtain ⟨γ,hγ,hc⟩ := exists_between hbc
    have hβ := (add_pos ha ha).trans_le hab
    have hmh : (m : ℝ) ≤ h := Nat.cast_le.mpr (by omega)
    obtain ⟨K,hK,hind⟩ := ih (m+1) (by omega) (hab.trans hγ.le) hc
    obtain ⟨D,hD,hd⟩ := weight_step_bound hh U w hR (Nat.cast_nonneg m) hL hC
    obtain ⟨J,hJ,hj⟩ := growth_step_bound hh U w r hR hβ hγ hC
    obtain ⟨I,hI,hi⟩ := insertion_step hh U r w h ha (Nat.cast_nonneg m) hmh hC hL hR
    let M := max 1 (max J (D + I) * K)
    have hM : 1 ≤ M := le_max_left _ _
    have hK' : 0 ≤ K := zero_le_one.trans hK
    have h₁ : J*K ≤ M := (mul_le_mul_of_nonneg_right (le_max_left _ _) hK').trans
      (le_max_right _ _)
    have h₂ : (D+I)*K ≤ M := (mul_le_mul_of_nonneg_right (le_max_right _ _) hK').trans
      (le_max_right _ _)
    refine ⟨M,hM,?_⟩
    intro ε d T V E F hb B l hl hbd x y hy
    cases l with
    | nil => exact product_empty hh U hbc.le hM hb.tolerance B E F d m hy
    | cons e t =>
      have he := hbd e List.mem_cons_self
      have ht : BoundedProduct B R t := fun i hi => hbd i (List.mem_cons_of_mem _ hi)
      obtain ⟨u,v,hu,hv,⟨q,hq,hqb⟩,z,hz,hzb⟩ := hind hb B t (Nat.le_of_succ_le_succ hl) ht x y hy
      obtain ⟨v',hv',q',hq',hq'b⟩ := hj F V hb.old_positive hb.old_columns hb.old_shift
        hb.old_entry hb.high B e he v q hq
      obtain ⟨q₀,hq₀,hq₀b⟩ := growth_graph_mono b (hab.trans hγ.le) hq
      obtain ⟨s,hs,t',ht',ht'b⟩ := hi hb B e he v q₀ v' hq₀ hv'
      rw [Nat.cast_succ] at hz
      obtain ⟨u',hu',z',hz',hz'b⟩ := hd d hb.lower hb.steps E T hb.new_columns hb.new_shift
        hb.new_entry (hb.time _ (Nat.cast_nonneg m) hmh) B e he (u-v) z hz
      have hgu := productStep_add hu' hs
      rw [sub_add_cancel] at hgu
      refine ⟨u'+s,v',⟨u,hu,hgu⟩,⟨v,hv,hv'⟩,⟨q',hq',hq'b.trans ?_⟩,?_⟩
      · exact (mul_le_mul_of_nonneg_left hqb hJ.le).trans (by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
      rw [add_sub_assoc]
      refine sum_bound ⟨z',hz',hz'b⟩ ⟨t',ht',ht'b⟩ ?_
      have hε := hb.tolerance
      calc
        _ ≤ D*(K*ε*‖y‖) + I*ε*(K*‖y‖) := add_le_add (mul_le_mul_of_nonneg_left hzb hD.le)
          (mul_le_mul_of_nonneg_left (hq₀b.trans hqb) (mul_nonneg hI.le hε))
        _ = (D+I)*K*ε*‖y‖ := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right h₂ hε) (norm_nonneg _)

end QG.Oscillator
