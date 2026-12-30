import QG.Approximation.Regulators.Majorant

/-! Uniform small scales for both homogeneous terms of each padded pair. Error balls come first and the absolute interpolation tolerance is proportional to the scale. -/

noncomputable section
open Finset Filter
open scoped Topology
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Geometry

variable {n d j : ℕ} {hbar μ : ℝ} {H : Hilbert} {v w : SymbolPoly n}

def scaleList (μ : ℝ) (v : SymbolPoly n) : SymbolPoly n :=
  v.map fun a => (μ * a.1,a.2)

theorem scaleList_value (μ : ℝ) (v : SymbolPoly n) (z : Variable n → ℂ) :
    polynomialValue (scaleList μ v) z = (μ:ℂ) * polynomialValue v z := by
  induction v with
  | nil => simp [scaleList,polynomialValue]
  | cons a v ih =>
    change ((μ * a.1 : ℝ):ℂ) * (a.2.map z).prod + polynomialValue (scaleList μ v) z =
      _ * ((a.1 : ℂ) * (a.2.map z).prod + polynomialValue v z)
    rw [Complex.ofReal_mul,ih,mul_add,mul_assoc]

theorem coeff_append (v w : SymbolPoly n) :
    coeffNorm (v ++ w) = coeffNorm v + coeffNorm w := by simp [coeffNorm]

theorem coeff_scale (μ : ℝ) (v : SymbolPoly n) :
    coeffNorm (scaleList μ v) = |μ| * coeffNorm v := by
  induction v with
  | nil => simp [scaleList,coeffNorm]
  | cons a v ih =>
    change |μ * a.1| + coeffNorm (scaleList μ v) = |μ| * (|a.1| + coeffNorm v)
    rw [abs_mul,ih,mul_add]

theorem quant_append (hbar : ℝ) (v w : SymbolPoly n) :
    polyQuant hbar (v ++ w) = polyQuant hbar v + polyQuant hbar w := by simp [polyQuant]

theorem quant_scale (hbar μ : ℝ) (v : SymbolPoly n) :
    polyQuant hbar (scaleList μ v) = μ • polyQuant hbar v := by
  have he : symbol (scaleList μ v) = (μ:ℂ) • symbol v := by
    apply MvPolynomial.funext
    intro z
    rw [eval_symbol,scaleList_value,MvPolynomial.smul_eq_C_mul,map_mul,
      MvPolynomial.eval_C,eval_symbol]
  rw [polyQuant_eq_weyl,he,map_smul,polyQuant_eq_weyl]
  apply LinearMap.ext
  intro p
  rw [LinearMap.smul_apply,LinearMap.smul_apply,Complex.coe_smul]

theorem HomogeneousList.scale (hv : HomogeneousList d v) (μ : ℝ) :
    HomogeneousList d (scaleList μ v) := by
  intro a ha
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ha
  exact hv u hu

theorem HomogeneousList.append (hv : HomogeneousList d v) (hw : HomogeneousList d w) :
    HomogeneousList d (v ++ w) :=
  fun a ha => (List.mem_append.mp ha).elim (hv a) (hw a)

def radialLayer (n d : ℕ) : SymbolPoly n :=
  if Even d then radialList n (d/2) 1 else []

theorem radialLayer_degree (n d : ℕ) : HomogeneousList d (radialLayer n d) := by
  unfold radialLayer
  split
  · rename_i he
    exact fun _ ha => (radialList_degree ha).trans (Nat.two_mul_div_two_of_even he)
  · exact fun _ ha => (List.not_mem_nil ha).elim

theorem radialLayer_odd (n j : ℕ) : radialLayer n (2*j+1) = [] := by
  simp [radialLayer]

theorem radialLayer_even (hbar : ℝ) (n j : ℕ) :
    polyQuant hbar (radialLayer n (2*j)) = radialOp hbar j := by
  rw [radialLayer,ite_eq_left (even_two_mul j), Nat.mul_div_cancel_left _ (by decide),
    polyQuant_eq_weyl,radial_symbol, Complex.ofReal_one,one_smul]
  rfl

def pairError (hbar : ℝ) (e : ℕ → SymbolPoly n) (j : ℕ) : CoreOp n :=
  polyQuant hbar (e (2*j-1) ++ e (2*j))

variable (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hn : 0 < n)

def tolerance (j : ℕ) : ℝ := (divided_tolerance hh U hn j).choose / 2

theorem tolerance_pos (j : ℕ) : 0 < tolerance hh U hn j :=
  div_pos (divided_tolerance hh U hn j).choose_spec.1 zero_lt_two

theorem tolerance_le (j : ℕ) : tolerance hh U hn j ≤ 1 := by
  unfold tolerance
  linarith [(divided_tolerance hh U hn j).choose_spec.2.1]

structure Divided (d : ℕ) (e : SymbolPoly n) : Prop where
  degree : HomogeneousList d e
  bound : coeffNorm e ≤ tolerance hh U hn ((d+1)/2)

variable {hh U hn}

theorem divided_pair {e : ℕ → SymbolPoly n} (hj : 0 < j)
    (ho : Divided hh U hn (2*j-1) (e (2*j-1)))
    (he : Divided hh U hn (2*j) (e (2*j))) :
    PairBound hh U j (pairError hbar e j) := by
  apply (divided_tolerance hh U hn j).choose_spec.2.2
  · intro a ha
    rcases List.mem_append.mp ha with h|h
    · exact (ho.degree a h).trans_le (Nat.sub_le _ _)
    exact (he.degree a h).le
  rw [coeff_append]
  have h := add_le_add ho.bound he.bound
  rw [show (2*j-1+1)/2 = j by omega, show (2*j+1)/2 = j by omega,
    tolerance,add_halves] at h
  exact h

def withPadding (μ : ℝ) (d : ℕ) (e : SymbolPoly n) : SymbolPoly n :=
  scaleList μ (radialLayer n d ++ e)

theorem Divided.padded {e : SymbolPoly n} (h : Divided hh U hn d e) (μ : ℝ) :
    HomogeneousList d (withPadding μ d e) :=
  ((radialLayer_degree _ _).append h.degree).scale _

theorem Divided.price {e : SymbolPoly n} (h : Divided hh U hn d e) (hμ : 0 < μ) :
    layerPrice hh U d (withPadding μ d e) ≤
      μ * ((coeffNorm (radialLayer n d) + 1) * degreePrice hh U d) := by
  rw [layerPrice,withPadding,coeff_scale,coeff_append,abs_of_pos hμ,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add_right (h.bound.trans (tolerance_le _ _ _ _)) _) hμ.le) (price_pos _ _ _).le

theorem padded_pair (hbar μ : ℝ) (e : ℕ → SymbolPoly n) (j : ℕ) :
    polyQuant hbar (withPadding μ (2*j+1) (e (2*j+1))) +
    polyQuant hbar (withPadding μ (2*(j+1)) (e (2*(j+1)))) =
      μ • (radialOp hbar (j+1) + pairError hbar e (j+1)) := by
  rw [withPadding,withPadding,radialLayer_odd,List.nil_append,
    quant_scale,quant_scale,quant_append,radialLayer_even,pairError,quant_append,
    show 2*(j+1)-1 = 2*j+1 by omega, ← smul_add, add_left_comm]

theorem small_layers (hh : 0 < hbar) (U : H.E ≃ₗᵢ[ℂ] Osc n) (hn : 0 < n)
    (k u : ℕ) :
    ∀ᶠ μ in 𝓝[>] (0:ℝ), ∀ d ∈ Ioc k u, ∀ e,
      Divided hh U hn d e → layerPrice hh U d (withPadding μ d e) ≤ Cutoffs.dyadic d := by
  rw [eventually_all_finset]
  intro d _
  have hd : 0 < Cutoffs.dyadic d := by unfold Cutoffs.dyadic; positivity
  filter_upwards [self_mem_nhdsWithin,small_cost hd
    ((coeffNorm (radialLayer n d) + 1) * degreePrice hh U d)] with μ hm hp
  exact fun _ he => (he.price hm).trans hp.le

end QG.Approximation
