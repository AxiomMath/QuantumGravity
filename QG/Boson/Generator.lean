import QG.Boson.Ray
import QG.Boson.OrdinaryLine
import QG.Boson.Characteristics

/-! The maximal Stone generator of the cut line and its exact matrix
elements on the commuting exponential vectors. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Boson.Shear
open ScalarModel

variable {H : Hilbert} {c : Constants} (a : Shear c) (S : Sectors H) (b : WhiteBasis)

def field (z : Label) : Spectrum H :=
  (stone_exists (fun t => (a.cutField S b).W (t • z)) (a.W_line S b z)
    (fun v => (a.strong S b v).comp (continuous_id.smul continuous_const))).choose

theorem stone (z : Label) :
    Stone (a.field S b z) (fun t => (a.cutField S b).W (t • z)) :=
  (stone_exists _ (a.W_line S b z)
    (fun v => (a.strong S b v).comp (continuous_id.smul continuous_const))).choose_spec

theorem stone_product_line (z : Label) :
    Stone (a.field S b z) (fun t => (a.twist S b (t • shift (amplitude c.hbar z))).trans
      (S.displacement (t • amplitude c.hbar z))) := by
  have he : (fun t : ℝ => (a.cutField S b).W (t • z)) =
      fun t => (a.twist S b (t • shift (amplitude c.hbar z))).trans
        (S.displacement (t • amplitude c.hbar z)) := by
    funext t
    change a.W S b (amplitude c.hbar (t • z)) = _
    rw [W, shift_label_smul c.quantum, amplitude_smul_label]
  rw [← he]
  exact a.stone S b z

def symbol (f : Amp) (u v : realFrameSpace) : ℂ :=
  -Complex.I * (pairAmp (configuration u) f - pairAmp f (configuration v)) +
    (3 / (c.hbar : ℂ)) * a.A (shift f) (v-u) (v-u)

private theorem factor_i {x p q y : ℂ}
    (h : Complex.I * x = p * y + Complex.I * q * y) :
    x = (-Complex.I * p + q) * y := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  rw [h]
  linear_combination (p * y) * Complex.I_sq

private theorem ordinary_continuous (h : ℝ) (hh : 0 < h) (z : Label) (v : H.E) :
    ContinuousAt (fun t : ℝ => S.displacement (t • amplitude h z) v) 0 := by
  have hf : Continuous fun t : ℝ => t • z := continuous_id.smul continuous_const
  simp only [← amplitude_smul_label]
  exact S.displacement_tendsto (fun t : ℝ => amplitude_valid hh (t • z))
    (amplitude_valid hh ((0 : ℝ) • z)) (((ampLp_continuous hh).comp hf).tendsto 0) v

theorem field_graph (z : Label) (v : realFrameSpace) :
    ∃ y, Graph (a.field S b z).operator (S.expVec (configuration v)) y ∧
      ∀ u : realFrameSpace, ⟪S.expVec (configuration u), y⟫_ℂ =
        a.symbol (amplitude c.hbar z) u v *
          Complex.exp (pairAmp (configuration u) (configuration v)) := by
  let f := amplitude c.hbar z
  have hf := amplitude_valid c.quantum z
  have hv := config_valid v
  obtain ⟨y, hy, h⟩ := stone_product (fun t => S.displacement (t • f))
    (fun t => a.twist S b (t • shift f)) (a.stone_product_line S b z)
    (fun w => by rw [zero_smul, S.displacement_zero])
    (fun w => by rw [zero_smul, twist_zero]) (S.expVec (configuration v))
    (S.displacement_local hf hv) (a.twist_local S b _ v)
  refine ⟨y, hy, fun u => ?_⟩
  have hd : ContinuousAt (fun t : ℝ => S.displacement (t • f) (S.expVec (configuration u))) 0 :=
    ordinary_continuous S c.hbar c.quantum z _
  have he := h _ _ _ hd (S.displacement_derivative hf hv (config_valid u))
    (a.twist_derivative S b _ v u)
  rw [mul_assoc Complex.I (3 / (c.hbar : ℂ))] at he
  exact factor_i he

theorem field_vacuum (z : Label) : S.vac ∈ (a.field S b z).operator.domain := by
  obtain ⟨y, hy, _⟩ := a.field_graph S b z 0
  rw [S.expVec_congr (config_valid 0) zero_amplitude config_zero] at hy
  exact hy.choose

end QG.Boson.Shear
