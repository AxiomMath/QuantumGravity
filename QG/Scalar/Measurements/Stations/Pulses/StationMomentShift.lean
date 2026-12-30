import QG.Scalar.Measurements.Stations.Pulses.StationMomentTrace
import QG.Scalar.Measurements.Stations.Pulses.StationMomentVector

/-! Three ordered shifted quadratics with the Hilbert–Schmidt and scalar costs. -/

noncomputable section
open scoped Classical InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

def stationMomentShift {ι : Type} [Fintype ι] {H : Hilbert}
    (R : ι × Bool → Module.End ℂ H.E) (M : Matrix (ι × Bool) (ι × Bool) ℝ)
    (μ : ℝ) : Module.End ℂ H.E := stationMomentRaw R M - (μ:ℂ) • 1

private def stationMomentShift_select {β : Type} (p : β → Bool) (j : β) :
    Option {k : β // p k = true} :=
  if h : p j = true then some ⟨j,h⟩ else none

private theorem stationMomentShift_select_val {β : Type} (p : β → Bool) (j : β)
    (k : {i : β // p i = true}) (hk : k ∈ stationMomentShift_select p j) : k.val = j := by
  by_cases h : p j = true
  · exact (show j = k.val by simpa [stationMomentShift_select, h, Subtype.ext_iff] using hk).symm
  · simp [stationMomentShift_select, h] at hk

/-- Scalar factors can be moved out without changing the order of the surviving factors. -/
private theorem stationMomentShift_filter {β B : Type} [Semiring B] [Algebra ℂ B]
    (l : List β) (p : β → Bool) (U : β → B) (d : β → ℂ) :
    (l.map (fun j => if p j then U j else d j • (1 : B))).reverse.prod =
      (l.map (fun j => if p j then 1 else d j)).prod •
        ((l.filterMap (stationMomentShift_select p)).map (fun j => U j.val)).reverse.prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    cases hp : p j <;>
      simp [stationMomentShift_select, hp, List.reverse_cons, List.prod_append, ih,
        Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul, mul_comm (d j)]

private theorem stationMomentShift_finRange_prod {n : ℕ} {B : Type} [CommMonoid B]
    (g : Fin n → B) : ((List.finRange n).map g).prod = ∏ j, g j := by
  rw [← List.prod_toFinset g (List.nodup_finRange n), List.toFinset_finRange]

/-- The shifted estimate only uses the symmetric ladder on the number span. -/
theorem stationMomentShift_algebraic {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {H K : Hilbert}
    (V : (ι → ℕ) → K.E → H.E)
    (_hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E), StationMomentLadder V R →
    (∀ i v, v ∈ stationMomentCore V → R i v ∈ stationMomentCore V ∧
      ∀ z ∈ stationMomentCore V, ⟪R i v,z⟫_ℂ = ⟪v,R i z⟫_ℂ) →
    ∀ {σ : Type} [Fintype σ] (q : ι → Option Bit) (b : σ → ι → Option Bit),
    Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
    ∀ (v : σ → K.E) (M : Fin 3 → Matrix (ι × Bool) (ι × Bool) ℝ),
    (∀ j, (M j)ᵀ = M j) → ∀ μ : Fin 3 → ℝ,
      let w := stationMomentBare V a b v
      let Q := fun j => stationMomentShift R (M j) (μ j)
      let cost := fun j => stationHilbertSchmidt (M j) +
        |(M j * stationMomentWeight a q).trace - μ j|
      Q 2 (Q 1 (Q 0 w)) ∈ stationMomentCore V ∧
      ‖Q 2 (Q 1 (Q 0 w))‖ ≤ C * (∏ j, cost j) * ‖w‖ := by
  obtain ⟨D, _, hvector⟩ := stationMomentVector_algebraic ha
  let C := max D 1
  refine ⟨C, le_max_right _ _, ?_⟩
  intro ι _ H K V hV R hR hcore σ _ q b hb hq v M hM μ
  let w := stationMomentBare V a b v
  let Q := fun j => stationMomentShift R (M j) (μ j)
  let U := fun j => stationMomentQuadratic R (stationMomentBase a q) (M j)
  let e := fun j => (M j * stationMomentWeight a q).trace - μ j
  let cost := fun j => stationHilbertSchmidt (M j) + |e j|
  let E := stationMomentCore V
  change Q 2 (Q 1 (Q 0 w)) ∈ E ∧ ‖Q 2 (Q 1 (Q 0 w))‖ ≤ C * (∏ j, cost j) * ‖w‖
  have hinv (j : Fin 3) {u : H.E} (hu : u ∈ E) : Q j u ∈ E := by
    simp only [Q, stationMomentShift, stationMomentRaw, LinearMap.sub_apply,
      LinearMap.sum_apply, LinearMap.smul_apply, Module.End.mul_apply, Module.End.one_apply]
    exact E.sub_mem (E.sum_mem fun i _ => E.sum_mem fun k _ => E.smul_mem _
      (hcore i _ (hcore k u hu).1).1) (E.smul_mem _ hu)
  have hw : w ∈ E := stationMomentBare_core V a b v
  refine ⟨hinv 2 (hinv 1 (hinv 0 hw)), ?_⟩
  let l := List.finRange 3
  have hl : l.Nodup := List.nodup_finRange _
  have hall (j : Fin 3) : j ∈ l := List.mem_finRange j
  let F (j : Fin 3) (keep : Bool) : Module.End ℂ H.E :=
    if keep then U j else (e j : ℂ) • 1
  have hsum (j : Fin 3) : Q j = ∑ k, F j k := by
    rw [Fintype.sum_bool]
    simp only [F, Bool.false_eq_true, ite_false, ite_true]
    change stationMomentRaw R (M j) - (μ j : ℂ) • 1 = U j + (e j : ℂ) • 1
    rw [show U j = _ from (stationMomentTrace ha q R (M j) (hM j)).1]
    simp only [e, Complex.ofReal_sub, sub_smul]
    abel
  have hexpand : Q 2 (Q 1 (Q 0 w)) =
      ∑ p : Fin 3 → Bool, (l.map (fun j => F j (p j))).reverse.prod w := by
    calc
      _ = (l.map Q).reverse.prod w := by
        simp only [show l = [0,1,2] by decide, List.map_cons, List.map_nil, List.reverse_cons,
          List.reverse_nil, List.nil_append, List.prod_append, List.prod_cons, List.prod_nil,
          mul_one, Module.End.mul_apply]
      _ = _ := by
        rw [show Q = (fun j => ∑ k, F j k) from funext hsum,
          stationMomentDistribute l hl hall, LinearMap.sum_apply]
        exact Finset.sum_congr
          (congrArg (fun inst : Fintype (Fin 3 → Bool) => @Finset.univ _ inst) (Subsingleton.elim _ _))
          (fun _ _ => rfl)
  have hbranch (p : Fin 3 → Bool) :
      ‖(l.map (fun j => F j (p j))).reverse.prod w‖ ≤
        C * (∏ j, if p j then stationHilbertSchmidt (M j) else |e j|) * ‖w‖ := by
    let L := l.filterMap (stationMomentShift_select p)
    have hL : L.Nodup := by
      apply List.Nodup.filterMap _ hl
      intro j j' k hk hk'
      exact (stationMomentShift_select_val p j k hk).symm.trans
        (stationMomentShift_select_val p j' k hk')
    have hmem (k : {j : Fin 3 // p j = true}) : k ∈ L :=
      List.mem_filterMap.mpr ⟨k.val,hall k.val,by simp [stationMomentShift_select, k.property]⟩
    have hcard : Fintype.card {j : Fin 3 // p j = true} ≤ 3 := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective
        (Subtype.val : {j : Fin 3 // p j = true} → Fin 3) Subtype.val_injective
    have hbound :
        ‖(L.map (fun j => U j.val)).reverse.prod w‖ ≤
          D * (∏ j : {j : Fin 3 // p j = true}, stationHilbertSchmidt (M j.val)) * ‖w‖ :=
      (hvector V hV R hR hcore q b hb hq v L hcard hL hmem (fun j => M j.val)).2
    have hcoeff :
        ‖((l.map (fun j => if p j then 1 else (e j : ℂ))).prod : ℂ)‖ =
          ∏ j, if p j then 1 else |e j| := by
      rw [stationMomentShift_finRange_prod, Complex.norm_prod]
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hp : p j <;> simp [hp, Complex.norm_real, Real.norm_eq_abs]
    have hnorm :
        (∏ j : {j : Fin 3 // p j = true}, stationHilbertSchmidt (M j.val)) =
          ∏ j, if p j then stationHilbertSchmidt (M j) else 1 := by
      rw [← Finset.prod_filter]
      exact (Finset.prod_subtype (Finset.univ.filter (fun j : Fin 3 => p j = true))
        (fun j => by simp) (fun j => stationHilbertSchmidt (M j))).symm
    have hnonneg : 0 ≤ ∏ j, if p j then stationHilbertSchmidt (M j) else 1 :=
      Finset.prod_nonneg fun j _ => by
        by_cases hp : p j <;> simp [hp, stationHilbertSchmidt, norm_nonneg]
    simp only [F, stationMomentShift_filter l p U (fun j => (e j : ℂ)),
      LinearMap.smul_apply, norm_smul, hcoeff]
    change ((∏ j, if p j then 1 else |e j|) * ‖(L.map (fun j => U j.val)).reverse.prod w‖) ≤ _
    rw [hnorm] at hbound
    calc
      _ ≤ (∏ j, if p j then 1 else |e j|) *
          (C * (∏ j, if p j then stationHilbertSchmidt (M j) else 1) * ‖w‖) := by
        refine mul_le_mul_of_nonneg_left (hbound.trans ?_) (Finset.prod_nonneg fun j _ => ?_)
        · exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (le_max_left D 1) hnonneg) (norm_nonneg _)
        · by_cases hp : p j <;> simp [hp, abs_nonneg]
      _ = _ := by
        rw [← mul_assoc, mul_left_comm _ C, mul_assoc C, ← Finset.prod_mul_distrib, ← mul_assoc C]
        refine congrArg (fun x : ℝ => C * x * ‖w‖) (Finset.prod_congr rfl fun j _ => ?_)
        by_cases hp : p j <;> simp [hp]
  have hcost :
      (∑ p : Fin 3 → Bool, ∏ j, if p j then stationHilbertSchmidt (M j) else |e j|) =
        ∏ j, cost j := by
    rw [← Fintype.prod_sum (fun (j : Fin 3) (s : Bool) =>
      if s then stationHilbertSchmidt (M j) else |e j|)]
    exact Finset.prod_congr rfl fun j _ => by simp [cost]
  rw [hexpand]
  calc
    _ ≤ ∑ p : Fin 3 → Bool, ‖(l.map (fun j => F j (p j))).reverse.prod w‖ := norm_sum_le _ _
    _ ≤ ∑ p : Fin 3 → Bool, C * (∏ j, if p j then stationHilbertSchmidt (M j) else |e j|) * ‖w‖ :=
      Finset.sum_le_sum fun p _ => hbranch p
    _ = _ := by rw [← Finset.sum_mul, ← Finset.mul_sum, hcost]

/-- Shifted costs for the spectral realization of the column ladders. -/
theorem stationMomentShift_bound {a : ℕ} (ha : 14 ≤ a) :
    ∃ C ≥ (1:ℝ), ∀ {ι : Type} [Fintype ι] {H : Hilbert} (T : Columns H (ι → ℕ))
      (A : ι × Bool → Spectrum H),
    (∀ (i : ι) (s : Bool) (n : ι → ℕ) (v : T.rem.E),
      Graph (A (i,s)).operator (T.V n v)
        (stationMomentStep s (n i) true • T.V (changeNumber n i (n i+1)) v +
         stationMomentStep s (n i) false • T.V (changeNumber n i (n i-1)) v)) →
    ∃ R : ι × Bool → Module.End ℂ H.E, StationMomentLadder (fun n => T.V n) R ∧
    (∀ i, ∀ u ∈ stationMomentCore (fun n => T.V n),
      R i u ∈ stationMomentCore (fun n => T.V n) ∧ Graph (A i).operator u (R i u)) ∧
    ∀ {σ : Type} [Fintype σ] (q : ι → Option Bit) (b : σ → ι → Option Bit),
    Function.Injective b → (∀ t i, (q i).isSome = (b t i).isSome) →
    ∀ (v : σ → T.rem.E) (M : Fin 3 → Matrix (ι × Bool) (ι × Bool) ℝ),
    (∀ j, (M j)ᵀ = M j) → ∀ μ : Fin 3 → ℝ,
      let w := stationMomentBare (fun n => T.V n) a b v
      let Q := fun j => stationMomentShift R (M j) (μ j)
      let cost := fun j => stationHilbertSchmidt (M j) +
        |(M j * stationMomentWeight a q).trace - μ j|
      Q 2 (Q 1 (Q 0 w)) ∈ stationMomentCore (fun n => T.V n) ∧
      ‖Q 2 (Q 1 (Q 0 w))‖ ≤ C * (∏ j, cost j) * ‖w‖ := by
  obtain ⟨C,hC,hshift⟩ := stationMomentShift_algebraic ha
  refine ⟨C,hC,?_⟩
  intro ι _ H T A hA
  have hV (m n : ι → ℕ) (v z : T.rem.E) :
      ⟪T.V m v,T.V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0 := by
    by_cases hmn : m = n
    · subst n
      rw [ite_eq_left rfl, (T.V m).inner_map_map]
    · rw [ite_eq_right hmn]
      exact T.orthogonal m n hmn v z
  obtain ⟨R,hR,hcore⟩ := stationMomentCore_actions (fun n => T.V n) A hA
  exact ⟨R,hR,fun i u hu => ⟨(hcore i u hu).1,(hcore i u hu).2.1⟩,
    hshift (fun n => T.V n) hV R hR (fun i u hu => ⟨(hcore i u hu).1,(hcore i u hu).2.2⟩)⟩

end QG.Scalar.Measurements.Stations
