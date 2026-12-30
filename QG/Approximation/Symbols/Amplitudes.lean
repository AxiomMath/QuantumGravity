import QG.Approximation.Symbols.FieldPorts

/-! The four real multipliers after all wired derivative pairs have been evaluated. Configuration and momentum are independent inputs. -/

noncomputable section
open Finset
open scoped Topology InnerProductSpace
namespace QG.Approximation
open ScalarModel QG.Geometry

abbrev Entries := Axis → Axis → ℂ

def channel (a : SourceTensor) (v : Label) (k : Space3) : Entries :=
  match a with
  | .ricci => fun i j => analyze (v.1.1.val i j) k
  | .curvature => fun i j => analyze (v.2.1.val i j) k
  | .gradient => fun _ _ => analyze v.1.2 k
  | .velocity => fun _ _ => analyze v.2.2 k

def probeTensor (w : Space3) (S : Entries) :=
  ∑ i, ∑ j, (w i : ℂ) * (w j : ℂ) * S i j

def amplitude (c : Constants) (a : SourceTensor) (k w : Space3) (u : Entries) : ℂ :=
  match a with
  | .ricci => -(c.kappa / 2 * ‖k‖^2 : ℝ) * probeTensor w u
  | .curvature => -(c.kappa / 2 : ℝ) * probeTensor w u
  | .velocity | .gradient => (‖k‖ ^ 4 : ℝ) * u 0 0

def sourcePower : SourceTensor → ℕ
  | .curvature => 2
  | _ => 4

theorem derivative_factor (i : Axis) (f : Test) (k : Space3) :
    analyze (testD i f) k = derivativeFactor k i * analyze f k := analyze_deriv _ _ _

theorem double_factor (k : Space3) :
    ∑ i, derivativeFactor k i * derivativeFactor k i = -(‖k‖^2 : ℝ) := by
  rw [derivative_pair,real_inner_self_eq_norm_sq]

theorem analyze_laplacian (f : Test) (k : Space3) :
    analyze ((∑ j, testD j ∘L testD j) f) k = ↑(-(‖k‖^2 : ℝ)) * analyze f k := by
  rw [_root_.sum_apply,map_sum,_root_.sum_apply,Complex.ofReal_neg,← double_factor k,sum_mul]
  exact sum_congr rfl fun i _ => by
    rw [ContinuousLinearMap.comp_apply,derivative_factor,derivative_factor,mul_assoc]

theorem four_factor (k : Space3) (z : ℂ) :
    ∑ i, ∑ j, derivativeFactor k i * derivativeFactor k i *
      (derivativeFactor k j * derivativeFactor k j) * z = ↑(‖k‖^4 : ℝ) * z := by
  let b := fun i => derivativeFactor k i * derivativeFactor k i
  have he : ∑ i, ∑ j, b i * b j * z = (∑ i, b i) * (∑ j, b j) * z := by
    simp_rw [sum_mul,mul_sum,sum_mul]
  rw [show _ = _ from he]
  unfold b
  rw [double_factor]
  push_cast
  ring

theorem tensor_factor (w : Space3) (z : ℂ) (u : Entries) :
    ∑ i, ∑ j, derivativeFactor w i * derivativeFactor w j * (z * u i j) =
      -z * probeTensor w u := by
  simp only [probeTensor,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [derivative_coordinate,derivative_coordinate,mul_mul_mul_comm Complex.I _ Complex.I,
    Complex.I_mul_I]
  ring

theorem source_amplitude (c : Constants) (a : SourceTensor) (v : Label) (k w : Space3) :
    sourceFactor c a v k w = amplitude c a k w (channel a v k) := by
  cases a with
  | gradient =>
    simp only [sourceFactor,routed,localDeriv,List.map_nil,List.map_cons,List.prod_nil,
      List.prod_cons,one_mul,mul_one,terminal,baseSlot,ContinuousLinearMap.comp_apply,
      derivative_factor,amplitude,channel]
    rw [show ContinuousLinearMap.snd ℝ TT Test (ContinuousLinearMap.fst ℝ Slice Slice v) = v.1.2 from rfl]
    refine Eq.trans ?_ (four_factor k (analyze v.1.2 k))
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | velocity =>
    simp only [sourceFactor,routed,localDeriv,List.map_nil,List.map_cons,List.prod_nil,
      List.prod_cons,one_mul,mul_one,terminal,baseSlot,amplitude,channel]
    rw [show (ContinuousLinearMap.snd ℝ TT Test ∘L ContinuousLinearMap.snd ℝ Slice Slice) v = v.2.2 from rfl]
    refine Eq.trans ?_ (four_factor k (analyze v.2.2 k))
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  | curvature =>
    simp only [sourceFactor,routed,localDeriv,List.map_nil,List.map_cons,List.prod_nil,
      List.prod_cons,mul_one,terminal,baseSlot,smul_apply,map_smul,Complex.real_smul,
      gamma_div_kappa,amplitude]
    exact tensor_factor w _ (channel .curvature v k)
  | ricci =>
    simp only [sourceFactor,routed,localDeriv,List.map_nil,List.map_cons,List.prod_nil,
      List.prod_cons,mul_one,terminal,baseSlot,smul_apply,map_smul,Complex.real_smul,amplitude]
    refine Eq.trans ?_ (tensor_factor w (↑(c.kappa / 2 * ‖k‖^2 : ℝ)) (channel .ricci v k))
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [ContinuousLinearMap.comp_apply,analyze_laplacian]
    change _ * (↑(-c.kappa / 2 : ℝ) * (↑(-(‖k‖ ^ 2) : ℝ) * channel .ricci v k i j)) = _
    push_cast
    ring

theorem probeTensor_scale (r z : ℝ) (w : Space3) (u : Entries) :
    probeTensor (r • w) (z • u) = ↑(r^2 * z : ℝ) * probeTensor w u := by
  simp only [probeTensor,mul_sum,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul,Complex.real_smul,
    Complex.ofReal_mul,Complex.ofReal_pow]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem amplitude_scale (c : Constants) (a : SourceTensor) (k w : Space3)
    (r z : ℝ) (hr : 0 ≤ r) (u : Entries) :
    amplitude c a (r • k) (r • w) (z • u) =
      ↑(r^sourcePower a * z) * amplitude c a k w u := by
  cases a <;> simp only [amplitude,sourcePower,norm_smul,Real.norm_of_nonneg hr,probeTensor_scale,
    Pi.smul_apply,Complex.real_smul] <;> push_cast <;> ring

theorem amplitude_continuous (c : Constants) (a : SourceTensor) :
    Continuous fun z : Space3 × Space3 × Entries => amplitude c a z.1 z.2.1 z.2.2 := by
  cases a <;> simp only [amplitude,probeTensor] <;> fun_prop

end QG.Approximation
