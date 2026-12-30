import QG.Scalar.Measurements.Stations.Pulses.StationMomentColumns
import QG.Scalar.Measurements.Stations.Pulses.StationMomentDistribute

/-! Centred quadratic products and their chronological entries on the initial columns. -/

noncomputable section
open scoped InnerProductSpace Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares

set_option autoImplicit false

variable {β ι : Type} [Fintype β] [Fintype ι] {H K : Hilbert}

def stationMomentQuadratic (R : ι × Bool → Module.End ℂ H.E)
    (τ : ι → List Bool → ℂ) (M : Matrix (ι × Bool) (ι × Bool) ℝ) : Module.End ℂ H.E :=
  ∑ i, ∑ j, (M i j : ℂ) • (R i * R j -
    (if j.1 = i.1 then τ j.1 [j.2,i.2] else 0) • (1 : Module.End ℂ H.E))

omit [Fintype β] in
private theorem stationMomentList_smul {A : Type} [Semiring A] [Algebra ℂ A]
    (l : List β) (c : β → ℂ) (U : β → A) :
    (l.map (fun j => c j • U j)).reverse.prod =
      (l.map c).prod • (l.map U).reverse.prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one, ih, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]

private theorem stationMomentProd_smul {A : Type} [Semiring A] [Algebra ℂ A]
    (l : List β) (hl : l.Nodup) (hc : ∀ j, j ∈ l) (c : β → ℂ) (U : β → A) :
    (l.map (fun j => c j • U j)).reverse.prod =
      (∏ j, c j) • (l.map U).reverse.prod := by
  have hfull : l.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun j => List.mem_toFinset.mpr (hc j)
  rw [stationMomentList_smul, ← List.prod_toFinset c hl, hfull]

omit [Fintype β] [Fintype ι] in
private theorem stationMomentSlots_prod (R : ι × Bool → Module.End ℂ H.E)
    (l : List β) (x : β × Bool → ι) (s : β × Bool → Bool) (m : β → Bool) :
    (l.map (fun j =>
      if m j then R (x (j,true),s (j,true)) * R (x (j,false),s (j,false)) else 1)).reverse.prod =
      ((stationMomentSlots l x s m).map R).reverse.prod := by
  induction l with
  | nil => simp [stationMomentSlots]
  | cons j l ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons,
      List.prod_nil, mul_one]
    rw [ih]
    cases hm : m j
    · simp [stationMomentSlots, hm]
    · simp [stationMomentSlots, hm, List.reverse_cons, List.prod_append]

private theorem stationMomentCenteredEntry (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (a : ℕ) (b d : ι → Option Bit) (v z : K.E)
    (l : List β) (hl : l.Nodup) (hc : ∀ j, j ∈ l) (x : β × Bool → ι)
    (s : β × Bool → Bool) (μ : β → ℂ) :
    ⟪stationMomentColumn V a b v, (l.map (fun j =>
      R (x (j,true),s (j,true)) * R (x (j,false),s (j,false)) -
        μ j • (1 : Module.End ℂ H.E))).reverse.prod (stationMomentColumn V a d z)⟫_ℂ =
      stationMomentCentered l x s μ (fun i => stationMomentEntry a (b i) (d i)) * ⟪v,z⟫_ℂ := by
  let U (j : β) (k : Bool) : Module.End ℂ H.E :=
    (if k then 1 else -μ j) •
      (if k then R (x (j,true),s (j,true)) * R (x (j,false),s (j,false)) else 1)
  have hsum (j : β) :
      (∑ k, U j k) =
        R (x (j,true),s (j,true)) * R (x (j,false),s (j,false)) -
          μ j • (1 : Module.End ℂ H.E) := by
    rw [Fintype.sum_bool]
    simp [U, sub_eq_add_neg]
  simp_rw [← hsum]
  rw [stationMomentDistribute l hl hc U]
  simp only [LinearMap.sum_apply, inner_sum, U]
  simp_rw [stationMomentProd_smul l hl hc, stationMomentSlots_prod, LinearMap.smul_apply,
    inner_smul_right, stationMomentColumns V hV R hR]
  simp only [stationMomentCentered, Finset.sum_mul, mul_assoc]

theorem stationMomentQuadraticEntry (V : (ι → ℕ) → K.E → H.E)
    (hV : ∀ m n v z, ⟪V m v, V n z⟫_ℂ = if m = n then ⟪v,z⟫_ℂ else 0)
    (R : ι × Bool → Module.End ℂ H.E) (hR : StationMomentLadder V R)
    (a : ℕ) (b d : ι → Option Bit) (v z : K.E) (e : ι → List Bool → ℂ)
    (l : List β) (hl : l.Nodup) (hc : ∀ j, j ∈ l)
    (M : β → Matrix (ι × Bool) (ι × Bool) ℝ) :
    ⟪stationMomentColumn V a b v,
      (l.map (fun j => stationMomentQuadratic R e (M j))).reverse.prod
        (stationMomentColumn V a d z)⟫_ℂ =
    (∑ s : β × Bool → Bool, ∑ x : β × Bool → ι,
      (∏ j, (M j (x (j,true),s (j,true)) (x (j,false),s (j,false)) : ℂ)) *
        stationMomentCentered l x s (stationMomentMean e x s)
          (fun i => stationMomentEntry a (b i) (d i))) * ⟪v,z⟫_ℂ := by
  let T (j : β) (p q : ι × Bool) : Module.End ℂ H.E :=
    (M j q p : ℂ) • (R q * R p -
      (if p.1 = q.1 then e p.1 [p.2,q.2] else 0) • (1 : Module.End ℂ H.E))
  have hsum (j : β) : stationMomentQuadratic R e (M j) = ∑ p, ∑ q, T j p q := by
    exact Finset.sum_comm
  simp_rw [hsum]
  rw [stationMomentExpand l hl hc T]
  simp only [LinearMap.sum_apply, inner_sum, T]
  simp_rw [stationMomentProd_smul l hl hc, LinearMap.smul_apply, inner_smul_right]
  have hEntry (s : β × Bool → Bool) (x : β × Bool → ι) :=
    stationMomentCenteredEntry V hV R hR a b d v z l hl hc x s (stationMomentMean e x s)
  simp only [stationMomentMean] at hEntry
  simp_rw [hEntry]
  simp only [Finset.sum_mul, mul_assoc]

end QG.Scalar.Measurements.Stations
