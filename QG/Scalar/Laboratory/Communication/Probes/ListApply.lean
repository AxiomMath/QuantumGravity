import QG.Scalar.Laboratory.Communication.Probes.ListFixed
import QG.Scalar.Laboratory.Communication.Probes.ListJoint

/-! The same permutation supplies the coherent symbol, both limiting
forms and all finite free-graph entries. Choose the joint bound before ρ. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {H : Hilbert} (c : Constants) (S : Sectors H)

theorem ListControl.price {F : ℕ → Shell m → ℂ} (h : ListControl a F)
    (R : Smoothing) (s : Spins m) (hl : 2 ≤ m) (hu : m ≤ 4) :
    MomentumPrice c S (signedEntry R a s F) := by
  obtain ⟨d,e,hm,⟨P⟩⟩ := exists_signSplit a
  have hde : d + e ≤ 4 := hm.le.trans hu
  obtain ⟨L,hL⟩ := h.limit
  obtain ⟨hMeas,C,hC,hDom⟩ := h.large R hL
  obtain ⟨B,hB,hJoint⟩ := P.joint_price c S R (hl.trans hm.ge) hde hC
  obtain ⟨D,hD,hFree⟩ := labSplitHigherNormal_energy_tendsto S c.quantum hde
  refine ⟨B,hB,?_⟩
  intro ρ hρ
  obtain ⟨A,hA,hFixed⟩ := h.fixed R P s hL hρ
  refine ⟨D * A,mul_nonneg hD hA,?_⟩
  intro r
  let K := fun n => P.kernel s (signedAverage R a (F n) ρ r)
  let Z := signedAverage R a L ρ r
  obtain ⟨hK,hn,hf,ht,hbound⟩ := hFixed r
  obtain ⟨U,T,hT,hU,hStage,hLimit⟩ := hFree K (P.kernel s Z) hn hf ht hbound
  refine ⟨d,e,K,P.kernel s Z,U,T,hK,fun n f g _ _ => P.symbol s R F ρ r n f g,
    hStage,hLimit,hU,?_,?_⟩
  · intro w
    have hEval : Continuous (fun V : Op H => V w) := continuous_id.clm_apply continuous_const
    exact (hEval.tendsto _).comp hT
  · intro hρ₂
    exact hJoint ρ hρ₂ s Z (signedAverage_measurable R a hMeas hρ r) (hDom ρ hρ₂ r) hf

end QG.Scalar.Measurements.Laboratory
