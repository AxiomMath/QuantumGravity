import QG.Scalar.Dynamics.Einstein.Opening.OpeningProfileDirection

/-! The two lists in the retained global colour, using the same
shells for the scalar, velocity and radial motion. -/

noncomputable section
open Filter Set
open scoped Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel ScalarModel.BH Boson Fields Scattering Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {N : ℕ} (C : WickVertexCubeFamily N)
    (w : SplittingWindows N c) (δ a : ℝ) (j : ℕ) (M T : Finset ℕ)
    {L : ℝ} {f : Amp}

def openingSpeed (hL : 1 ≤ L) (hf : Amplitude f) : Amp :=
  (∑ i ∈ M, broadNearDirection C w δ a j hL hf i) + middleSpeed C w T hL hf

def openingForce (hL : 1 ≤ L) (hf : Amplitude f) : Amp :=
  (∑ i ∈ M, openingNearForce C w δ a j hL hf i) + middleSpeed C w T hL hf

def openingRate (L : ℝ) (f : Amp) : ℝ :=
  (∑ i ∈ M, -(L^2 * broadNearScalar C w δ a j L f i / c.hbar)) +
    ∑ i ∈ T, -(L^2 * (newtonCubicScalar C w i L f/L^2) / c.hbar)

def OpeningRetained (d j : ℕ) (b : Bool) (L : ℝ) (M T : Finset ℕ) : Prop :=
  ∃ I : Finset ℕ, (∀ i, i ∈ I ↔ newtonRawKeep d b j i ∧ r (d+i) ≤ L^32) ∧
    M = (I.filter fun i => r (d+i) < L^(102/100:ℝ)).filter
      (fun i => L^(98/100:ℝ) ≤ r (d+i)) ∧
    T = I.filter (fun i => L^(102/100:ℝ) ≤ r (d+i))

theorem opening_retained (d j : ℕ) (b : Bool) (L : ℝ) :
    ∃ M T, OpeningRetained d j b L M T := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  obtain ⟨n,hn⟩ := eventually_atTop.mp (hr.eventually_gt_atTop (L^32))
  let I := (Finset.range n).filter fun i => newtonRawKeep d b j i ∧ r (d+i) ≤ L^32
  refine ⟨_,_,I,?_,rfl,rfl⟩
  intro i
  unfold I
  rw [Finset.mem_filter,Finset.mem_range]
  exact ⟨And.right,fun hi => ⟨lt_of_not_ge fun h => hi.2.not_gt (hn (d+i) (by omega)),hi⟩⟩

variable {d : ℕ} {j M T} {b : Bool}

theorem OpeningRetained.near (h : OpeningRetained d j b L M T) {i : ℕ} (hi : i ∈ M) :
    L^(98/100:ℝ) ≤ r (d+i) ∧ r (d+i) ≤ L^32 := by
  obtain ⟨I,hI,rfl,_⟩ := h
  obtain ⟨hK,hMin⟩ := Finset.mem_filter.mp hi
  exact ⟨hMin, ((hI i).mp (Finset.mem_filter.mp hK).1).2⟩

theorem OpeningRetained.far (h : OpeningRetained d j b L M T) {i : ℕ} (hi : i ∈ T) :
    L^(102/100:ℝ) ≤ r (d+i) ∧ r (d+i) ≤ L^32 := by
  obtain ⟨I,hI,_,rfl⟩ := h
  obtain ⟨hi,hMin⟩ := Finset.mem_filter.mp hi
  exact ⟨hMin, ((hI i).mp hi).2⟩

theorem OpeningRetained.symbol (h : OpeningRetained w.d j b L M T)
    (hL : 1 ≤ L) (hf : Amplitude f) :
    BroadSymbol C w δ a j b hL hf (openingRate C w δ a j M T L f)
      (openingSpeed C w δ a j M T hL hf) := by
  obtain ⟨I,hI,rfl,rfl⟩ := h
  exact ⟨I,hI,rfl,rfl⟩

end QG.Scalar.Dynamics.Einstein
