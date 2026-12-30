import QG.Scalar.Integration.SlowRows.RegisteredSlowJoin

/-! The slow binary join rule implies the product derivation at every length. -/

noncomputable section

open Filter Set
open scoped Topology InnerProductSpace

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel Boson Recognition Scattering
open private fieldProductList fieldProductList_low fieldProductList_pair
  from QG.Scalar.Scattering.Products.FieldProduct
open private fieldTangentList from QG.Scalar.Scattering.DatedPackets.FieldTangent
open private fieldJoin_flightProduct fieldMultiply_tendsto_left
  from QG.Scalar.Scattering.DatedPackets.FieldJoinDerivation
open private config_total from QG.Boson.Removal.Extension

set_option autoImplicit false

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {A : Op x.H} {L : ℕ}

private theorem slowJoin_generator_low (hF : x.F = S.fock c.hbar)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+3))
    (hVac : A S.vac = 0) {r g : ℕ} {v : Fin g → x.H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (l : List (Fin g)) (t : ℝ) :
    A (fieldProductList S (r+3) (fun i => fieldFlight x t (v i)) l) ∈
      orderedLow S ((r+3)*l.length) := by
  let w (i : Fin g) := fieldFlight x t (v i)
  have hw (i) : w i ∈ orderedLow S r := fieldFlight_low S hF t (hv i)
  have he : fieldProductList S (r+3) w l = fieldProductList S r w l := by
    apply eqByTotal (config_total S)
    intro z
    rw [fieldProductList_pair S (r+3) w (fun i => orderedLow_mono S (by omega) (hw i)),
      fieldProductList_pair S r w hw]
  change A (fieldProductList S (r+3) w l) ∈ _
  rw [he]
  by_cases h : l = []
  · subst l
    rw [fieldProductList, hVac]
    exact Submodule.zero_mem _
  · have hpos := List.length_pos_of_ne_nil h
    exact orderedLow_mono S (by rw [Nat.add_mul]; omega)
      (hLow _ _ (fieldProductList_low S r w l))

private theorem slowJoin_deriv_list (h : SlowJoinRule x S L A) (hF : x.F = S.fock c.hbar)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+3))
    (hVac : A S.vac = 0) (hFlight : ∀ t u, A (fieldFlight x t u) = fieldFlight x t (A u))
    {r g : ℕ} (hL : (r+3)*g+3 ≤ L) {v : Fin g → x.H.E}
    (hv : ∀ i, v i ∈ orderedLow S r) (l : List (Fin g)) (hl : l.length ≤ g) :
    let w (t : ℝ) (i : Fin g) := fieldFlight x t (v i)
    let z (t : ℝ) (i : Fin g) := fieldFlight x t (Complex.I • A (v i))
    Tendsto (fun t => fieldTangentList S (r+3) (w t) (z t) l -
      Complex.I • A (fieldProductList S (r+3) (w t) l)) (cocompact ℝ) (𝓝 0) := by
  intro w z
  have hv' (i : Fin g) := orderedLow_mono S (show r ≤ r+3 by omega) (hv i)
  induction l with
  | nil => simpa only [fieldTangentList, fieldProductList, hVac, smul_zero, sub_zero]
      using (tendsto_const_nhds (x := (0 : x.H.E)) (f := cocompact ℝ))
  | cons i l ih =>
    let p := (r+3)*l.length
    let a (t : ℝ) := fieldProductList S (r+3) (w t) l
    let b (t : ℝ) := w t i
    have ha : FieldFlightProduct x S p a := fieldJoin_flightProduct hF hv' l
    have hb : FieldFlightProduct x S (r+3) b := .flight (v i) (hv' i)
    have hlen : l.length ≤ g := (Nat.le_succ _).trans hl
    have hWindow : p+(r+3)+3 ≤ L := by
      calc
        _ = (r+3)*(i :: l).length+3 := by
          simp only [p, List.length_cons, Nat.mul_succ]
        _ ≤ (r+3)*g+3 := Nat.add_le_add_right (Nat.mul_le_mul_left _ hl) _
        _ ≤ L := hL
    have hr := h.norm_rule hF (R := p+(r+3)+4) hWindow le_rfl ha hb
      (slowJoin_generator_low hF hLow hVac hv l)
      (fun t => hLow _ _ (fieldFlight_low S hF t (hv i)))
    have h₁ := fieldMultiply_tendsto_left (S := S) p (r+3) (ih hlen) hb.bounded
    have h₂ := h₁.sub (hr.const_smul Complex.I)
    rw [smul_zero, sub_zero] at h₂
    refine h₂.congr fun t => ?_
    have hz : z t i = Complex.I • A (b t) := by simp only [z, b, w, map_smul, hFlight]
    simp only [fieldTangentList, fieldProductList, hz, map_sub, sub_apply,
      map_smul, smul_apply, smul_sub]
    change fieldMultiply S p (r+3) (fieldTangentList S (r+3) (w t) (z t) l) (b t) -
      Complex.I • fieldMultiply S p (r+3) (A (a t)) (b t) -
      (Complex.I • A (fieldMultiply S p (r+3) (a t) (b t)) -
        Complex.I • fieldMultiply S p (r+3) (A (a t)) (b t) -
        Complex.I • fieldMultiply S p (r+3) (a t) (A (b t))) =
      fieldMultiply S p (r+3) (fieldTangentList S (r+3) (w t) (z t) l) (b t) +
        Complex.I • fieldMultiply S p (r+3) (a t) (A (b t)) -
        Complex.I • A (fieldMultiply S p (r+3) (a t) (b t))
    abel

/-- A count window with three places per factor for the generator, and three
more at the last join, yields the norm product derivation. -/
theorem SlowJoinRule.derivation (h : SlowJoinRule x S L A) (hF : x.F = S.fock c.hbar)
    (hLow : ∀ r u, u ∈ orderedLow S r → A u ∈ orderedLow S (r+3))
    (hVac : A S.vac = 0) (hFlight : ∀ t u, A (fieldFlight x t u) = fieldFlight x t (A u))
    {r g : ℕ} (hL : (r+3)*g+3 ≤ L) (v : Fin g → x.H.E) (hv : ∀ i, v i ∈ orderedLow S r) :
    Tendsto (fieldDefect (x := x) S (r+3) A v) (cocompact ℝ) (𝓝 0) :=
  slowJoin_deriv_list h hF hLow hVac hFlight hL hv
    ((Finset.univ : Finset (Fin g)).sort (· ≤ ·)) (by simp)

end QG.Scalar.Integration.RegisteredSplitting
