import QG.ScalarModel.NullFace

/-! Scalar coefficients in the Ward formula on a compact rectangle.
Their only singular factor is the inverse of the second coordinate.
All degree costs are polynomial. A smooth family can include the
inverse angular eigenvalue in its compact parameter. -/

noncomputable section

open Filter Set MeasureTheory
open scoped ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2100000
set_option maxRecDepth 8192

variable {ι : Type}

inductive FlightFrameWardSymbol (ι : Type) (U : Set QuotientPoint) :
    (ι → ModeIndex → QuotientPoint → ℝ) → Prop where
  | smooth {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
      {K : Set E} (hK : IsCompact K) (p : ι → ModeIndex → E) (hp : ∀ i j, p i j ∈ K)
      (g : E × QuotientPoint → ℝ) (hg : ∀ x ∈ K, ∀ q ∈ U, ContDiffAt ℝ ∞ g (x,q)) :
      FlightFrameWardSymbol ι U (fun i j q => g (p i j,q))
  | mode (f : ModeIndex → ℝ) (m : ℕ) {C : ℝ} (hC : 0 ≤ C)
      (hf : ∀ j, |f j| ≤ C * (1+(j.degree:ℝ))^m) :
      FlightFrameWardSymbol ι U (fun _ j _ => f j)
  | pole : FlightFrameWardSymbol ι U (fun _ _ q => q.2⁻¹)
  | add {f g : ι → ModeIndex → QuotientPoint → ℝ}
      (hf : FlightFrameWardSymbol ι U f) (hg : FlightFrameWardSymbol ι U g) :
      FlightFrameWardSymbol ι U (fun i j q => f i j q + g i j q)
  | mul {f g : ι → ModeIndex → QuotientPoint → ℝ}
      (hf : FlightFrameWardSymbol ι U f) (hg : FlightFrameWardSymbol ι U g) :
      FlightFrameWardSymbol ι U (fun i j q => f i j q * g i j q)
  | congr {f g : ι → ModeIndex → QuotientPoint → ℝ}
      (hf : FlightFrameWardSymbol ι U f)
      (he : ∀ i j, ∀ q ∈ U, 0 < q.2 → g i j q = f i j q) :
      FlightFrameWardSymbol ι U g

namespace FlightFrameWardSymbol

variable {U : Set QuotientPoint} {f g : ι → ModeIndex → QuotientPoint → ℝ}

theorem const (c : ℝ) : FlightFrameWardSymbol ι U (fun _ _ _ => c) :=
  .mode (fun _ => c) 0 (abs_nonneg c) (fun _ => by simp)

theorem neg (hf : FlightFrameWardSymbol ι U f) :
    FlightFrameWardSymbol ι U (fun i j q => -f i j q) :=
  ((const (-1)).mul hf).congr fun _ _ _ _ _ => (neg_one_mul _).symm

theorem sub (hf : FlightFrameWardSymbol ι U f) (hg : FlightFrameWardSymbol ι U g) :
    FlightFrameWardSymbol ι U (fun i j q => f i j q - g i j q) :=
  (hf.add hg.neg).congr fun _ _ _ _ _ => sub_eq_add_neg ..

theorem div (hf : FlightFrameWardSymbol ι U f)
    (hg : FlightFrameWardSymbol ι U (fun i j q => (g i j q)⁻¹)) :
    FlightFrameWardSymbol ι U (fun i j q => f i j q / g i j q) :=
  (hf.mul hg).congr fun _ _ _ _ _ => div_eq_mul_inv ..

theorem pow (hf : FlightFrameWardSymbol ι U f) (n : ℕ) :
    FlightFrameWardSymbol ι U (fun i j q => f i j q ^ n) := by
  induction n with
  | zero => exact (const 1).congr fun _ _ _ _ _ => pow_zero _
  | succ n ih => exact (ih.mul hf).congr fun _ _ _ _ _ => pow_succ _ _

theorem sum {β : Type} [Fintype β] {F : β → ι → ModeIndex → QuotientPoint → ℝ} (h : ∀ a, FlightFrameWardSymbol ι U (F a)) :
    FlightFrameWardSymbol ι U (fun i j q => ∑ a, F a i j q) := by
  classical
  suffices ∀ S : Finset β, FlightFrameWardSymbol ι U (fun i j q => ∑ a ∈ S, F a i j q) from
    this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using (const (ι := ι) (U := U) 0)
  | @insert a S ha ih =>
    exact ((h a).add ih).congr fun _ _ _ _ _ => Finset.sum_insert ha

theorem choose (P : ModeIndex → Prop) [DecidablePred P]
    (hf : FlightFrameWardSymbol ι U f) (hg : FlightFrameWardSymbol ι U g) :
    FlightFrameWardSymbol ι U (fun i j q => if P j then f i j q else g i j q) := by
  have mask : FlightFrameWardSymbol ι U (fun _ j _ => if P j then (1:ℝ) else 0) :=
    .mode _ 0 zero_le_one (fun j => by split <;> simp)
  refine ((mask.mul hf).add (((const 1).sub mask).mul hg)).congr ?_
  intro i j q _ _
  by_cases hj : P j <;> simp only [hj,↓reduceIte,one_mul,sub_self,zero_mul,add_zero,sub_zero,zero_add]

end FlightFrameWardSymbol

end QG.Scalar.Fields
