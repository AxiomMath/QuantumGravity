import QG.Approximation.FiniteNets.LineProjection
import QG.Approximation.FiniteNets.CellPowers

/-! True graph bounds of finite-rank energy and time evolutions. Every occupied line lies in a single cell. Orthogonality pays for the entire sum, independently of the number of retained lines. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ComplexConjugate
namespace QG.Approximation
open ScalarModel QG.Oscillator QG.Spectral QG.Recognition

variable {H : Hilbert} {E : Spectrum H} {t : ℝ} {k : ℕ} {x y : H.E}
    {v : Fin k → H.E} {d : Levels k}

structure GridLines (E : Spectrum H) (t : ℝ) (d : Levels k) (v : Fin k → H.E) : Prop where
  positive : E.nonnegative
  mesh : 0 < t
  small : t ≤ 1
  orthogonal : Orthonormal ℂ v
  cells : ∀ i, InCell E t (d.val i) (v i)

namespace GridLines

variable (h : GridLines E t d v)
include h

theorem regular (i) : v i ∈ regularSet E :=
  (h.cells i).regular h.positive h.mesh h.small

theorem cell_sum (c : Fin k → ℂ) (x : H.E) (p : ℕ) :
    Graph (cellPower E t p) (lineSum v c x)
      (lineSum v (fun i => c i * powerSymbol p (d.val i)) x) := by
  have he := QG.Spectral.graphSum Finset.univ (fun i => c i * ⟪v i,x⟫_ℂ) (fun i => (h.cells i).power p)
  simp only [smul_smul,mul_right_comm (c _) ⟪_,_⟫_ℂ] at he
  exact he

theorem scale {p q : ℕ} {C : ℝ} (hc : 0 ≤ C) {c b : Fin k → ℂ}
    (hb : ∀ i, ‖b i‖ ≤ C)
    (he : ∀ i, c i * powerSymbol p (d.val i) = b i * powerSymbol q (d.val i))
    (hx : Graph (E.power q) x y) :
    E.graphBound p (lineSum v c x) (2^p * C * ‖y‖) := by
  obtain ⟨z,hz,hn⟩ := tick_weaker h.positive h.mesh hx
  obtain ⟨u,hu,hm⟩ := tick_stronger h.positive h.mesh h.small (h.cell_sum c x p)
  have hsum : lineSum v (fun i => c i * powerSymbol p (d.val i)) x = lineSum v b z := by
    unfold lineSum
    apply Finset.sum_congr rfl
    intro i _
    dsimp only
    rw [he,(h.cells i).coeff_power hz,mul_assoc]
  rw [hsum] at hm
  exact ⟨_,hu,hm.trans ((mul_le_mul_of_nonneg_left ((lineSum_bound h.orthogonal hc hb z).trans
    (mul_le_mul_of_nonneg_left hn hc)) (by positivity)).trans_eq (mul_assoc ..).symm)⟩

theorem energy {p : ℕ} (hx : Graph (E.power (p+1 : ℕ)) x y) :
    E.graphBound p (lineSum v (fun i => d.val i) x) (2^p * ‖y‖) := by
  let b (i) : ℂ := ↑(d.val i / (1+d.val i))
  have hb (i) : ‖b i‖ ≤ 1 := by
    have hn := d.nonneg i
    unfold b
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by linarith) (by positivity)
  rw [← mul_one ((2:ℝ)^p)]
  apply h.scale zero_le_one hb _ hx
  intro i
  have hn := d.nonneg i
  have hpos : ((1+d.val i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp only [powerSymbol,Real.rpow_natCast,b,Complex.ofReal_div,Complex.ofReal_pow,pow_succ]
  field_simp
  push_cast
  ring

theorem flight_bound {p : ℕ} (hx : Graph (E.power p) x y) (ζ : Cutoffs.Date) :
    E.graphBound p (x + lineSum v (d.offset ζ) x) ((1 + 2^p * 2) * ‖y‖) := by
  have hb (i) : ‖d.offset ζ i‖ ≤ 2 :=
    (norm_sub_le ..).trans ((add_le_add (heat_bound ..) (norm_one (α := ℂ)).le).trans_eq
      (by norm_num))
  obtain ⟨z,hz,hn⟩ := h.scale (p := p) two_pos.le hb (c := d.offset ζ) (fun _ => rfl) hx
  exact ⟨_,graph_sum_two hx hz,(norm_add_le ..).trans
    ((add_le_add le_rfl hn).trans_eq (by rw [add_mul,one_mul]))⟩

end GridLines
end QG.Approximation
