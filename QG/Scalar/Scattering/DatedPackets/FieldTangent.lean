import QG.Scalar.Scattering.DatedPackets.FieldJoinCalculus

/-! The differential of the simultaneous product of dated labels.
Only the tangent vectors change in the estimate. Each multiplication
costs at most an exponential in the total count ceiling. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Boson Recognition
open private fieldProductList from QG.Scalar.Scattering.Products.FieldProduct
open private config_total from QG.Boson.Removal.Extension

variable {H : Hilbert} {c : Constants} {x : Realized c} {n : ℕ}

private def fieldTangentList (S : Sectors H) (r : ℕ) (u w : Fin n → H.E) :
    List (Fin n) → H.E
  | [] => 0
  | i :: L =>
    fieldMultiply S (r * L.length) r (fieldTangentList S r u w L) (u i) +
    fieldMultiply S (r * L.length) r (fieldProductList S r u L) (w i)

private theorem fieldProductList_deriv (S : Sectors H) (r : ℕ) (w : ℝ → Fin n → H.E)
    (v : Fin n → H.E) (s : ℝ) (hd : ∀ i, HasDerivAt (fun b => w b i) (v i) s)
    (L : List (Fin n)) :
    HasDerivAt (fun b => fieldProductList S r (w b) L)
      (fieldTangentList S r (w s) v L) s := by
  induction L with
  | nil => exact hasDerivAt_const _ _
  | cons i L ih => exact fieldMultiply_deriv S _ _ ih (hd i)

private theorem fieldTangentList_bound (S : Sectors H) (r : ℕ)
    (u v w : Fin n → H.E) {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hu : ∀ i, ‖u i‖ ≤ C) (hv : ∀ i, ‖v i-w i‖ ≤ C*δ)
    (L : List (Fin n)) (hL : L.length ≤ n) :
    let A := (4 : ℝ)^(r*n) * C
    ‖fieldProductList S r u L‖ ≤ A^L.length ∧
    ‖fieldTangentList S r u v L - fieldTangentList S r u w L‖ ≤
      L.length * A^L.length * δ := by
  intro A
  have hC₀ := zero_le_one.trans hC
  have hA : 0 ≤ A := by dsimp [A]; positivity
  induction L with
  | nil =>
    simp only [fieldProductList, fieldTangentList, List.length_nil, pow_zero, Nat.cast_zero,
      zero_mul, sub_self, norm_zero, le_refl, and_true]
    exact S.vac_norm.le
  | cons i L ih =>
    rw [List.length_cons] at hL
    obtain ⟨hp, hd⟩ := ih (by omega)
    let B := fieldMultiply S (r * L.length) r
    have hB (a b : H.E) : ‖B a b‖ ≤ 4^(r*n) * (‖a‖*‖b‖) := by
      refine (fieldMultiply_bound S _ _ a b).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num : 1 ≤ (4 : ℝ)) ?_) (by positivity))
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left r hL
    simp only [List.length_cons, fieldProductList, fieldTangentList, pow_succ]
    constructor
    · exact (hB _ _).trans ((mul_le_mul_of_nonneg_left
        (mul_le_mul hp (hu i) (norm_nonneg _) (by positivity))
        (by positivity : 0 ≤ (4 : ℝ)^(r*n))).trans_eq (by dsimp [A]; ring))
    · let z := fieldProductList S r u L
      let p := fieldTangentList S r u v L
      let q := fieldTangentList S r u w L
      have e : B p (u i) + B z (v i) - (B q (u i) + B z (w i)) =
          B (p-q) (u i) + B z (v i-w i) := by
        rw [map_sub, sub_apply, map_sub]
        abel
      rw [e]
      refine (norm_add_le _ _).trans ((add_le_add (hB _ _) (hB _ _)).trans ?_)
      calc
        _ ≤ 4^(r*n) * ((L.length * A^L.length * δ) * C) +
            4^(r*n) * (A^L.length * (C*δ)) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (mul_le_mul hd (hu i) (norm_nonneg _) (by positivity)) (by positivity))
            (mul_le_mul_of_nonneg_left
              (mul_le_mul hp (hv i) (norm_nonneg _) (by positivity)) (by positivity))
        _ = _ := by rw [Nat.cast_succ]; dsimp [A]; ring

variable (S : Sectors x.H) (r : ℕ)

/-- Differentiate at the undated labels, keeping the common physical date fixed. -/
def fieldTangent (u v : Fin n → x.H.E) (t : ℝ) : x.H.E :=
  fieldTangentList S r (fun i => fieldFlight x t (u i)) (fun i => fieldFlight x t (v i))
    (Finset.univ.sort (· ≤ ·))

theorem fieldGroup_deriv (w : ℝ → Fin n → x.H.E) (v : Fin n → x.H.E)
    (s t : ℝ) (hd : ∀ i, HasDerivAt (fun b => w b i) (v i) s) :
    HasDerivAt (fun b => fieldGroup (x := x) S r (w b) t)
      (fieldTangent (x := x) S r (w s) v t) s :=
  fieldProductList_deriv S r (fun b i => fieldFlight x t (w b i))
    (fun i => fieldFlight x t (v i)) s
    (fun i => ((fieldFlight x t).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt s (hd i)) _

theorem fieldTangent_bound (u v w : Fin n → x.H.E)
    {C δ : ℝ} (hC : 1 ≤ C) (hδ : 0 ≤ δ)
    (hu : ∀ i, ‖u i‖ ≤ C) (hv : ∀ i, ‖v i-w i‖ ≤ C*δ) (t : ℝ) :
    ‖fieldTangent (x := x) S r u v t - fieldTangent (x := x) S r u w t‖ ≤
      n * ((4 : ℝ)^(r*n) * C)^n * δ := by
  let L := (Finset.univ : Finset (Fin n)).sort (· ≤ ·)
  have he : L.length = n := by simp [L]
  have h := (fieldTangentList_bound S r (fun i => fieldFlight x t (u i))
    (fun i => fieldFlight x t (v i)) (fun i => fieldFlight x t (w i)) hC hδ
    (fun i => (fieldFlight_norm_le x t _).trans (hu i))
    (fun i => by rw [← map_sub]; exact (fieldFlight_norm_le x t _).trans (hv i)) L he.le).2
  rwa [he] at h

theorem fieldGroup_change_bound (hF : x.F = S.fock c.hbar) {r' : ℕ} (hr : r ≤ r')
    {v : Fin n → x.H.E} (hv : ∀ i, v i ∈ orderedLow S r) (t : ℝ) :
    fieldGroup (x := x) S r' v t = fieldGroup (x := x) S r v t := by
  apply eqByTotal (config_total S)
  intro z
  have h i := fieldFlight_low S hF t (hv i)
  rw [fieldGroup, fieldGroup, fieldProduct_pair S r' (fun i => orderedLow_mono S hr (h i)),
    fieldProduct_pair S r h]

end QG.Scalar.Scattering
