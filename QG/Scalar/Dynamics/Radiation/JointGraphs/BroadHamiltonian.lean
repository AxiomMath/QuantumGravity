import QG.Scalar.Dynamics.Radiation.JointGraphs.BroadEvolution
import Mathlib.Topology.Order.ProjIcc

/-! From the symmetric coefficients on a signed segment to the skew
velocity. A second form may be estimated at a different cost. -/

noncomputable section

open Filter Set
open scoped InnerProductSpace NNReal Topology

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {H : Hilbert} {J : Spectrum H}

local notation "Core" => movingEnergyCore J
local notation "EndJ" => Module.End ℂ Core
local notation "Auto" => Unitary H H

variable {E : Spectrum H} {T W : Module.End ℂ (movingEnergyCore J)} {p : ℕ} {M K : ℝ}

/-- Imaginary form before multiplying the Hamiltonian by the signed
imaginary time coefficient. Only joint cut inputs are tested. -/
def BroadImaginary (J E : Spectrum H) (p : ℕ)
    (T : Module.End ℂ (movingEnergyCore J)) (M : ℝ) : Prop :=
  ∀ (n : ℕ) (v : movingEnergyCore J), J.P (Iic (n:ℝ)) v.1 = v.1 →
    ∀ y z, Graph (E.power p) v.1 y → Graph (E.power ((p:ℝ)+p)) v.1 z →
      |(⟪z,(T v).1⟫_ℂ).im| ≤ M * ‖y‖^2

theorem BroadImaginary.mono (h : BroadImaginary J E p T M) (hm : M ≤ K) :
    BroadImaginary J E p T K :=
  fun n v hv y z hy hz =>
    (h n v hv y z hy hz).trans (mul_le_mul_of_nonneg_right hm (sq_nonneg _))

theorem BroadImaginary.add (h : BroadImaginary J E p T M) (g : BroadImaginary J E p W K) :
    BroadImaginary J E p (T + W) (M + K) := by
  intro n v hv y z hy hz
  rw [LinearMap.add_apply,Submodule.coe_add,inner_add_right,Complex.add_im,add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h n v hv y z hy hz) (g n v hv y z hy hz))

theorem BroadImaginary.smul (h : BroadImaginary J E p T M) (a : ℝ) :
    BroadImaginary J E p ((a:ℂ) • T) (|a| * M) := by
  intro n v hv y z hy hz
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,Complex.im_ofReal_mul,
    abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n v hv y z hy hz) (abs_nonneg _)

theorem BroadImaginary.sum {ι : Type*} (s : Finset ι) {T : ι → EndJ} {M : ι → ℝ}
    (h : ∀ i ∈ s, BroadImaginary J E p (T i) (M i)) :
    BroadImaginary J E p (∑ i ∈ s, T i) (∑ i ∈ s, M i) := by
  intro n v hv y z hy hz
  rw [LinearMap.sum_apply,Submodule.coe_sum,inner_sum,Complex.im_sum,Finset.sum_mul]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i hi => h i hi n v hv y z hy hz)

theorem BroadImaginary.form (h : BroadImaginary J E p T M) (a : ℝ) :
    BroadForm J E p ((Complex.I * (a:ℂ)) • T) (|a| * M) := by
  intro n v hv y z hy hz
  rw [LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_right,mul_assoc,
    Complex.I_mul_re,abs_neg,Complex.im_ofReal_mul,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n v hv y z hy hz) (abs_nonneg _)

/-- Estimates for one Hamiltonian on a time interval, at fixed physical scale. -/
structure BroadHamiltonian (J : Spectrum H) (I : Set ℝ)
    (A : ℝ → Module.End ℂ (movingEnergyCore J)) : Prop where
  symmetric : ∀ s ∈ I, LinearMap.IsSymmetric (A s)
  continuous : ∀ v : movingEnergyCore J, ContinuousOn (fun s => (A s v).1) I
  graph : ∀ m : ℕ, ∃ C ≥ (0:ℝ), ∀ s ∈ I, movingCoreBound (A s) m (m+3) C
  paired : ∀ p : ℕ, 1 ≤ p → ∃ C ≥ (0:ℝ), ∀ s ∈ I, BroadImaginary J J p (A s) C

variable {A B : ℝ → Module.End ℂ (movingEnergyCore J)} {I : Set ℝ}

theorem BroadHamiltonian.add (h : BroadHamiltonian J I A) (g : BroadHamiltonian J I B) :
    BroadHamiltonian J I (fun s => A s + B s) where
  symmetric s hs := (h.symmetric s hs).add (g.symmetric s hs)
  continuous v := (h.continuous v).add (g.continuous v)
  graph m := by
    obtain ⟨C,hC,ha⟩ := h.graph m
    obtain ⟨D,hD,hb⟩ := g.graph m
    exact ⟨C+D,add_nonneg hC hD,fun s hs => movingCoreBound_add (ha s hs) (hb s hs)⟩
  paired p hp := by
    obtain ⟨C,hC,ha⟩ := h.paired p hp
    obtain ⟨D,hD,hb⟩ := g.paired p hp
    exact ⟨C+D,add_nonneg hC hD,fun s hs => (ha s hs).add (hb s hs)⟩

/-- Extend the coefficients constantly beyond the ends. Derivatives at
both ends will be taken in the ambient time variable. -/
theorem BroadHamiltonian.velocity {t : ℝ} (hJ : J.nonnegative)
    (h : BroadHamiltonian J (uIcc 0 t) A) (a : ℝ) :
    ∃ T : ℝ → EndJ, BroadVelocity J T ∧
      ∀ s ∈ uIcc 0 t, T s = (Complex.I * (a:ℂ)) • A s := by
  let clamp : ℝ → uIcc 0 t := projIcc (min 0 t) (max 0 t) min_le_max
  let c := Complex.I * (a:ℂ)
  let T (s : ℝ) := c • A (clamp s).1
  refine ⟨T,⟨?_,?_,?_,?_⟩,?_⟩
  · intro s u v
    have hc : starRingEnd ℂ c = -c := by
      simp only [c,map_mul,Complex.conj_I,Complex.conj_ofReal,neg_mul]
    have he : ⟪(A (clamp s).1 u).1,v.1⟫_ℂ = ⟪u.1,(A (clamp s).1 v).1⟫_ℂ :=
      h.symmetric _ (clamp s).2 u v
    simp only [T,LinearMap.smul_apply,Submodule.coe_smul_of_tower,inner_smul_left,
      inner_smul_right,hc,he,neg_mul]
  · intro v
    have hC : Continuous (fun s => (A (clamp s).1 v).1) :=
      (h.continuous v).comp_continuous
        (continuous_subtype_val.comp (continuous_projIcc : Continuous clamp)) (fun s => (clamp s).2)
    exact continuous_const.smul hC
  · obtain ⟨C,hC,h0⟩ := h.graph 0
    obtain ⟨D,hD,h1⟩ := h.graph 1
    refine ⟨4,‖c‖*(C+D),by positivity,fun s => movingCoreBound_smul c ?_,
      fun s => movingCoreBound_smul c ?_⟩
    · exact movingCoreBound_mono (le_add_of_nonneg_right hD)
        (movingCoreBound_mono_input hJ (by decide : 0+3 ≤ 4) hC (h0 _ (clamp s).2))
    · exact movingCoreBound_mono (le_add_of_nonneg_left hC) (h1 _ (clamp s).2)
  · intro p hp
    obtain ⟨C,hC,hP⟩ := h.paired p hp
    exact ⟨|a| * C,by positivity,fun s => (hP _ (clamp s).2).form a⟩
  · intro s hs
    have he : clamp s = ⟨s,hs⟩ := projIcc_of_mem _ hs
    simp only [T,he,c]

end QG.Scalar.Dynamics.Radiation
