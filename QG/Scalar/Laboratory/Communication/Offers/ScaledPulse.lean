import QG.Scalar.Laboratory.Communication.Offers.ScaledReset
import QG.Scalar.Laboratory.Communication.Offers.ScaledBank
import QG.Scalar.Laboratory.Communication.Offers.AlignedSupply

/-! Equal pulse functions give equal Fourier coefficients. Dilation
transports each original ordinary and selected-bank pulse column. -/

noncomputable section
open Set
open scoped ENNReal Classical

namespace QG.Scalar.Measurements.Laboratory.ScaledPulse

open ScalarModel Boson Recognition Canonical.Timing Canonical.InstalledSupply
open ScalarModel.Lab (Ordinary Means Step Frequency pilotShift)
open ScaledLadders ScaledSpares ScaledReset AlignedReset AlignedSupply QG.Scalar.Laboratory

variable {c : Constants} {x : Realized c} {ι : Type} [Fintype ι]
  {w w' : Field x} {A : OscFrame w ι} {A' : OscFrame w' ι} {L : ℝ} {m r : ℕ}
  {O : Ordinary A} {O' : Ordinary A'} {s₀ s₁ ε : ℝ} {y : Means ι}
  {g : List (Step ι)} {slots slots' : List (ℝ × ℝ)}

variable {C : Circle O s₀ ε y g slots} {C' : Circle O' s₁ ε y g slots'}

theorem initial_eq (hψ : C'.ψ = C.ψ) (k : Frequency r) :
    C'.initial k = C.initial k := by
  unfold Circle.initial
  rw [hψ]

theorem weight_eq (hψ : C'.ψ = C.ψ) (r : ℕ) :
    C'.weight r = C.weight r := by
  simp only [Circle.weight, initial_eq hψ]

private theorem clockPulse_apply (T : Columns x.H (Clock r → ℕ))
    (C : Circle O s₀ ε y g slots) (s : Preset) (v : T.rem.E) :
    ordinaryClockPulse T C s v =
      ∑ k : Frequency r, (C.initial k / C.weight r) • T.V (occupiedClock (s, k) false) v := by
  simp only [ordinaryClockPulse, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap]

theorem clockPulse_scaling (S : Sectors x.H) (T : Columns x.H (Clock r → ℕ))
    (hψ : C'.ψ = C.ψ) (s : Preset) (v : T.rem.E) :
    ordinaryClockPulse (columns S L T) C' s v = S.scaling L (ordinaryClockPulse T C s v) := by
  erw [clockPulse_apply (columns S L T) C' s v, clockPulse_apply T C s v, map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [initial_eq hψ, weight_eq hψ, map_smul]
  rfl

theorem startClock_scaling (S : Sectors x.H) (hF : x.F = S.fock c.hbar) (hL : 0 < L)
    (B : DialBank x r) (hψ : C'.ψ = C.ψ) (s : Preset) (v : x.H.E) :
    startClock (ScaledBank.bank S hF hL B) C' s (S.scaling L v) =
      S.scaling L (startClock B C s v) := by
  simp only [startClock, ScaledBank.bank_V, carryAt, initial_eq hψ, weight_eq hψ, map_sum, map_smul]

variable (a : Shear c) (S : Sectors x.H) (b : WhiteBasis) (hx : x.θ.boundary = a.boundary S b)
  (hF : x.F = S.fock c.hbar) (hL : 0 < L)
  (hq : A'.q = dilate L ∘ A.q) (hp : A'.p = dilate L ∘ A.p)
  (F : Canonical.Spares.Frame O m) (e : ℕ ≃ Occupations ι m r)
  (T : Columns x.H (Clock r → ℕ))

local notation "O₁" => ordinary a S b hx hL hq hp O
local notation "F₁" => spareFrame a S b hx hL hq hp F
local notation "T₁" => columns S L T

include hF in
/-- The full ordinary pulse on the aligned occupation index uses the
same zero-clock coordinates, followed by physical dilation. -/
theorem ordinaryPulseState_vec_scaling
    (C : Circle O s₀ ε y g slots) (C₁ : Circle O₁ s₁ ε y g slots') (hψ : C₁.ψ = C.ψ)
    (hw : 0 < C.weight r) (hw₁ : 0 < C₁.weight r) (s : Preset)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0))
    (hZero₁ : ∀ i, pilotShift A' y ((ordinaryReset F₁ e).vec i) ∈ range ((T₁).V 0)) (i : ℕ) :
    (ordinaryPulseState F₁ e T₁ C₁ hw₁ s hZero₁).vec i =
      S.scaling L ((ordinaryPulseState F e T C hw s hZero).vec i) := by
  rw [ordinaryPulseState_vec, ordinaryPulseState_vec, ordinaryReset_vec_scaling a S b hx hF hL hq hp,
    pilotShift_scaling S hF hL hp]
  change ordinaryClockPulse T₁ C₁ s (((T₁).V 0).toContinuousLinearMap.adjoint
      (S.scaling L (pilotShift A y ((ordinaryReset F e).vec i)))) = _
  rw [columns_adjoint, clockPulse_scaling S T hψ, zeroClockCoordinate]

/-- The actual spare preparation square sum is invariant on the common
index under dilation. The two reset predicates hold at the same vacuum. -/
theorem prepared_iff
    (C : Circle O s₀ ε y g slots) (C₁ : Circle O₁ s₁ ε y g slots') (hψ : C₁.ψ = C.ψ)
    (hw : 0 < C.weight r) (hw₁ : 0 < C₁.weight r) (s : Preset) (B : DialBank x r)
    (hZero : ∀ i, pilotShift A y ((ordinaryReset F e).vec i) ∈ range (T.V 0))
    (hZero₁ : ∀ i, pilotShift A' y ((ordinaryReset F₁ e).vec i) ∈ range ((T₁).V 0)) :
    Canonical.Spares.prepared F₁ (ScaledBank.bank S hF hL B) C₁ s
      (ordinaryPulseState F₁ e T₁ C₁ hw₁ s hZero₁) (ordinaryReset F₁ e) ↔
    Canonical.Spares.prepared F B C s (ordinaryPulseState F e T C hw s hZero) (ordinaryReset F e) := by
  unfold Canonical.Spares.prepared
  simp only [ordinaryReset_reset, true_and]
  simp_rw [ordinaryPulseState_vec_scaling a S b hx hF hL hq hp F e T C C₁ hψ hw hw₁ s hZero hZero₁,
    ordinaryReset_vec_scaling a S b hx hF hL hq hp, pilotShift_scaling S hF hL hp,
    startClock_scaling S hF hL B hψ, ← map_sub, LinearIsometryEquiv.norm_map]

end QG.Scalar.Measurements.Laboratory.ScaledPulse
