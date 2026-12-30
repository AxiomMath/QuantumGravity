import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterAssembly
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedOuterGenerator
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentAssembly
import QG.Scalar.BlackHoles.Binding.Occupation.OccupiedCoherentMotion

/-! Ordinary travelling Weyl displacement on the full physical moving graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel
open QG.ScalarModel.BH hiding Base
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.OccupiedOuterMotion

open MovingFillingFamilies
open MovingFieldGenerators (Base pairGenerators dense_pairGenerators)
open MovingCellInternal (internal split Allowed basis)
open OccupiedOuterRead (Sections)
open OccupiedOuterActions (act project act_indicator project_mem project_fix act_weyl)
open OccupiedOuterAssembly (lift lift_eq)
open OccupiedOuterCut (InBand)
open OccupiedOuterGenerator (profile profile_support profile_vanishes raw_product)
open OccupiedCoherentBlocks (residual)
open private indicatorMap from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingMarkerClosed

set_option maxHeartbeats 1400000

variable {c : Constants} (x : Realized c) {b : Radius} {p : Body.Calibration b}
    {C τ : ℝ} {m : ℕ} {N : RowCell m → ℕ} (F : Family p C τ m N) (a : ActiveCell m)
    {first : ℕ} (hN : 0 < N (rowCell a))
    (hmargin : C * a.val.scale ^ (-1 + 2 * τ : ℝ) ≤ r a.val.dyad / 2000)
    {R : ℝ} (h10 : 10 ≤ a.val.scaleIndex)
    (hlow : ∀ h, outerBand R h → h ∈ Body.low a.val.scale)

local notation "M" => N (rowCell a)
local notation "U₀" => Sections x.H M
local notation "base" => (volume : Measure Base)
local notation "P" => project x R M
local notation "J" => lift (first := first) x F a hN hmargin h10 hlow
local notation "I[" t ", " i ", " hs ", " hν "]" =>
  indicatorConstLp 2 hs hν (Split.pair (split x.H M) t (basis M i))

private theorem on_indicator {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞)
    (t : x.H.E) (i : Allowed M)
    (hu : ∀ᵐ z ∂base, ∀ k, InBand x R (I[t,i,hs,hν] z k))
    (f : Amp) (hf : Amplitude f) :
    ⟪x.F.expVec f, J I[t,i,hs,hν]⟫_ℂ =
      ⟪x.F.expVec f, t⟫_ℂ * residual f (profile F a c first s i (MovingFilling.size a.val)) := by
  rw [lift_eq x F a hN hmargin h10 hlow hu]
  exact OccupiedCoherentAssembly.inner_attachOccupations x.F
    (MovingBlockSymmetrization.movingBands_disjoint c a.val.scale) _ t
    (profile F a c first s i) (profile_vanishes F a c first h10 s i)
    (raw_product (first := first) x F a hN hmargin t i hs hν) f hf

variable {g : Amp} (hg : Amplitude g)
    (hsupp : ∀ᵐ k ∂volume, ¬ outerBand R (frequency c k) → g k = 0)

local notation "D" => unitaryOp (x.F.D g)
local notation "A" => act M D

include hg hsupp

private theorem displace_indicator {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞)
    (t : x.H.E) (i : Allowed M) :
    D (J (P I[t,i,hs,hν])) = J (A (P I[t,i,hs,hν])) := by
  have hu := project_mem x R I[t,i,hs,hν]
  have hv := act_weyl x R hg hsupp hu
  unfold project at hu hv ⊢
  rw [act_indicator] at hu hv ⊢
  rw [act_indicator] at hv ⊢
  let t' := OccupiedOuterCut.cut x R t
  refine OccupiedCoherentMotion.movingProduct x g hg hsupp
    (profile F a c first s i (MovingFilling.size a.val)) ?_
    (on_indicator (first := first) x F a hN hmargin h10 hlow hs hν t' i hu)
    (on_indicator (first := first) x F a hN hmargin h10 hlow hs hν (D t') i hv)
  intro q r hn
  obtain ⟨hh, hf, _⟩ := profile_support F a c first h10 s i _ q r hn
  exact ⟨fun j hj => hh j (hlow _ hj), fun j hj => hf j (hlow _ hj)⟩

/-- Displace inside the full band. Only the row compression, applied
after this identity, may discard an inadmissible part of the wave. -/
theorem displace (u : U₀) (hu : ∀ᵐ z ∂base, ∀ i, InBand x R (u z i)) :
    x.F.D g (J u) = J (A u) := by
  let T : U₀ →L[ℂ] x.H.E := ((D).comp J - (J).comp A).comp P
  have hI (v : (internal x.H M).E) (hv : v ∈ pairGenerators (first := first) x a hN)
      {s : Set Base} (hs : MeasurableSet s) (hν : volume s ≠ ∞) :
      T (indicatorConstLp 2 hs hν v) = 0 := by
    obtain ⟨⟨t,i⟩,rfl⟩ := hv
    exact sub_eq_zero.mpr (displace_indicator (first := first) x F a hN hmargin h10 hlow hg hsupp
      hs hν t i)
  let K := LinearMap.ker T.toLinearMap
  have hK : IsClosed (K : Set U₀) := isClosed_singleton.preimage T.continuous
  have he : u ∈ K := by
    refine Lp.induction (by simp) (fun w => w ∈ K) ?_ ?_ hK u
    · intro v s hs hν
      let L := indicatorMap (E := (internal x.H M).E) hs hν.ne
      let V := K.comap L.toLinearMap
      have hV : IsClosed (V : Set (internal x.H M).E) := hK.preimage L.continuous
      have hspan : Submodule.span ℂ (pairGenerators (first := first) x a hN) ≤ V :=
        Submodule.span_le.mpr fun w hw => hI w hw hs hν.ne
      exact closure_minimal hspan hV (dense_pairGenerators (first := first) x a hN v)
    · intro u v _ _ _ hu hv
      exact K.add_mem hu hv
  change D (J (P u)) - J (A (P u)) = 0 at he
  rw [project_fix x R hu] at he
  exact sub_eq_zero.mp he

end QG.Scalar.Binding.OccupiedOuterMotion
