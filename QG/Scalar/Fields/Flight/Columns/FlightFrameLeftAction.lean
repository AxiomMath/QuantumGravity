import QG.Scalar.Fields.Flight.Columns.FlightFrameScalarMaps
import QG.Scalar.Fields.Flight.Columns.FlightFramePositionSpectrum

/-! A bounded left operator is determined by its angular-unit
action on integrable Fourier data. This removes choices of finite
separations before composing the stationary and frame symbols. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

def FlightFrameLeftAction (F : Symbol) (A : Op) : Prop :=
  ∀ u : FourierLp, Integrable (⇑u) → ∀ᵐ x ∂volume,
    let y := (2*Real.pi) • x
    let g := fun k => F y k * (cis ⟪k,y⟫_ℝ * u k)
    Integrable g ∧ (𝓕⁻ (A u)) x = ∫ k, g k

namespace FlightFrameLeftAction

variable {F G : Symbol} {A B : Op}

theorem unique (h : FlightFrameLeftAction F A) (g : FlightFrameLeftAction F B) :
    A = B := by
  apply ContinuousLinearMap.ext
  intro u
  apply (SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℂ) (μ := volume)
    (p := 2) ENNReal.ofNat_ne_top).induction_on (p := fun v => A v = B v) u
  · exact isClosed_eq A.continuous B.continuous
  intro f
  let v := f.toLp 2 volume
  have hv : Integrable (⇑v) := f.integrable.congr (f.coeFn_toLp 2 volume).symm
  apply (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective
  change (𝓕⁻ (A v) : FourierLp) = 𝓕⁻ (B v)
  apply Lp.ext
  filter_upwards [h v hv,g v hv] with x hx gx
  exact hx.2.trans gx.2.symm

theorem single {f a : Space3 → ℂ} (hf : Measurable f) {M : ℝ} (hf' : ∀ x, ‖f x‖ ≤ M)
    (ha : Measurable a) {N : ℝ} (ha' : ∀ k, ‖a k‖ ≤ N) :
    FlightFrameLeftAction (fun x k => f x * a k)
      (flightFramePositionOp f ∘L flightFrameMomentumOp a) := by
  intro u hu
  let v := flightFrameMomentumOp a u
  have hv : ⇑v =ᵐ[volume] fun k => a k * u k := (flight_frame_momentum_op ha ha').2 u
  have hi : Integrable (fun k => a k * u k) :=
    hu.bdd_mul ha.aestronglyMeasurable (.of_forall ha')
  have hInv := QG.Geometry.fourierInv_ae_eq_Lp (hi.congr hv.symm) (Lp.memLp v)
  rw [Lp.toLp_coeFn] at hInv
  filter_upwards [(flight_frame_position_op hf hf').2 v,hInv] with x hx hix
  intro y g
  let phase := fun k => cis ⟪k,y⟫_ℝ
  have hPhase : Continuous phase := by unfold phase cis; fun_prop
  have hInt : Integrable (fun k => phase k * (a k * u k)) :=
    hi.bdd_mul hPhase.aestronglyMeasurable (.of_forall fun k => by
      rw [show phase k = cis ⟪k,y⟫_ℝ by rfl,cis,Complex.norm_exp_I_mul_ofReal])
  have he : g = fun k => f y * (phase k * (a k * u k)) := by
    funext k
    dsimp only [g,phase]
    ring
  refine ⟨he.symm ▸ hInt.const_mul (f y),?_⟩
  rw [he,integral_const_mul,ContinuousLinearMap.comp_apply,hx,← hix,
    Real.fourierInv_congr_ae hv x,Real.fourierInv_eq']
  congr 1
  refine integral_congr_ae (.of_forall fun k => ?_)
  simp only [phase,cis,y,real_inner_smul_right,mul_comm Complex.I,smul_eq_mul]

theorem add (h : FlightFrameLeftAction F A) (g : FlightFrameLeftAction G B) :
    FlightFrameLeftAction (F+G) (A+B) := by
  intro u hu
  filter_upwards [h u hu,g u hu,Lp.coeFn_add (𝓕⁻ (A u)) (𝓕⁻ (B u))] with x hx gx hsum
  simp only [Pi.add_apply,add_mul,add_apply,FourierTransform.fourierInv_add,hsum]
  exact ⟨hx.1.add gx.1,by rw [hx.2,gx.2,integral_add hx.1 gx.1]⟩

theorem scale (h : FlightFrameLeftAction F A) (c : ℂ) :
    FlightFrameLeftAction (c • F) (c • A) := by
  intro u hu
  filter_upwards [h u hu,Lp.coeFn_smul c (𝓕⁻ (A u))] with x hx hc
  simp only [Pi.smul_apply,smul_eq_mul,mul_assoc,smul_apply,FourierTransform.fourierInv_smul,hc]
  exact ⟨hx.1.const_mul c,by rw [hx.2,integral_const_mul]⟩

theorem zero : FlightFrameLeftAction 0 0 := by
  intro u _
  filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure Space3)] with x hx
  simp only [Pi.zero_apply,zero_mul,zero_apply,FourierTransform.fourierInv_zero,hx,integral_zero,and_true]
  exact integrable_zero ..

theorem sum {ι : Type*} (s : Finset ι) {H : ι → Symbol} {C : ι → Op}
    (h : ∀ i ∈ s, FlightFrameLeftAction (H i) (C i)) :
    FlightFrameLeftAction (∑ i ∈ s, H i) (∑ i ∈ s, C i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end FlightFrameLeftAction

end QG.Scalar.Fields
