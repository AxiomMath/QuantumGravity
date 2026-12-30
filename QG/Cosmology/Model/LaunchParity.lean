import QG.Cosmology.Model.PhaseDensity

/-! Volume VI · Oriented weights at launch and the scalar reserve parity calibration. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace ENNReal ComplexOrder ComplexConjugate
namespace QG.ScalarModel

open scoped Classical

namespace DS

variable {H : Hilbert} {p : Plane} {L : ℝ}

/-- The same early switch and launch notch are used for every terminal date. -/
structure Early (p : Plane) (L : ℝ) where
  ξ : ℝ → ℝ
  notch : ℝ → ℝ
  decay : Step (p.e.f.early / 2) p.e.f.early (1 - ξ)
  rise : Step 1 2 notch

def Early.factor (E : Early p L) (u : ℝ) :=
  if u < 1 then E.ξ (1-u)⁻¹ * E.notch (L^9 * |-Real.log (1-u) - start|) else 0

theorem Early.atCut (E : Early p L) (t : ℝ) :
    E.factor (date t) = E.ξ (a t) * E.notch (L^9 * |t - start|) := by
  have h : date t < 1 := sub_lt_self 1 (Real.exp_pos _)
  rw [factor, ite_eq_left h, date, sub_sub_cancel, x, Real.log_exp, neg_neg,
    ← Real.exp_neg, neg_neg, a]

theorem Early.quiet (E : Early p L) {t : ℝ} (h : L^9 * |t - start| ≤ 1) :
    E.factor (date t) = 0 := by
  rw [atCut, E.rise.2.2.1 _ h, mul_zero]

def flagBand (z : Slots L) : Set ℝ := ⋃ i, z.flag i

def reserveSign (I : Set ℝ) (f : Amp) : Amp :=
  fun k b => if b = sc ∧ ‖k‖ ∉ I then -f k b else f k b

def oddCount (N : Spectrum H) := N.P {r | ∃ n : ℕ, Odd n ∧ r = n}

def swapPartner (n : ℕ) := if Even n then n+1 else n-1

/-- Number columns for the spare scalar mode, normalized by its coherent
coefficients. The remaining oscillator factor is common to every column. -/
def modeColumns (F : Fock H 1) (h : Amp) (T : Columns H ℕ) : Prop :=
  ∀ f, Amplitude f → ∀ n,
    (T.V n).toContinuousLinearMap.adjoint (F.expVec f) =
      (pairAmp h f ^ n / Real.sqrt n.factorial) •
        (T.V 0).toContinuousLinearMap.adjoint (F.expVec f)

structure ReserveParity (F : Fock H 1) (R : Locator F L) where
  tensor : Set ℝ
  auxiliary : Set ℝ
  spare : Set ℝ
  split : tensor ⊆ R.slots.completion ∧ MeasurableSet tensor ∧
    (∃ l r, l < r ∧ auxiliary = Set.Ioo l r) ∧ auxiliary ⊆ reserve L ∧
    Disjoint auxiliary (R.slots.completion ∪ flagBand R.slots) ∧
    (∃ l r, l < r ∧ spare = Set.Ioo l r) ∧ spare ⊆ reserve L ∧
    Disjoint spare (R.slots.completion ∪ auxiliary ∪ flagBand R.slots)
  neutral : Set ℝ
  bands : neutral = tensor ∪ auxiliary ∪ flagBand R.slots
  separated : ∀ f, Amplitude f →
    R.cubes.spatial (reserveSign neutral f) =ᵐ[volume] signAmp (R.cubes.spatial f) ∧
    R.cubes.partner (reserveSign neutral f) =ᵐ[volume] signAmp (R.cubes.partner f)
  P : Unitary H H
  spectral : second F (reserveSign neutral) P
  N : Spectrum H
  count : additive F (fun k b => if b = sc ∧ ‖k‖ ∈ neutral then 1 else 0) N
  h : Amp
  mode : Amplitude h ∧ normAmp h = 1 ∧ scalarBand spare h =ᵐ[volume] h
  T : Columns H ℕ
  oscillator : modeColumns F h T
  odd : Op T.rem
  sector : ∀ n v, oddCount N (T.V n v) = T.V n (odd v)
  J : Unitary H H
  swap : ∀ n v, J (T.V n v) = T.V (swapPartner n) (odd v) + T.V n (v - odd v)
  involution : ∀ v, J (J v) = v
  vacuum : J F.o = F.o
  sign : ∀ f, Amplitude f → J.symm (P (J (F.expVec f))) = F.expVec (signAmp f)
  s : ℝ → ℝ
  profile : (∀ j : ℕ, ContDiff ℝ j s) ∧ (∀ t, s t ∈ Set.Icc 0 1) ∧ s start = 1 ∧
    ∀ t, 1 ≤ L^9 * |t - start| → s t = 0
  turn : ℝ → Unitary H H
  path : ∀ t v, turn t v = v + ((1 - cis (Real.pi * s t)) / 2) • (J v - v)
  flags : ∀ t z, Commute (unitaryOp (turn t)) (R.flags.proj z)

variable {F : Fock H 1} {R : Locator F L} (P : ReserveParity F R)

theorem ReserveParity.launch (v : H.E) : P.turn start v = P.J v := by
  have h : cis Real.pi = -1 := by
    rw [cis, mul_comm, Complex.exp_pi_mul_I]
  rw [P.path, P.profile.2.2.1, mul_one, h]
  norm_num

theorem ReserveParity.off {t : ℝ} (h : 1 ≤ L^9 * |t - start|) (v : H.E) :
    P.turn t v = v := by
  rw [P.path, P.profile.2.2.2 t h]
  simp [cis]

end DS

end QG.ScalarModel
