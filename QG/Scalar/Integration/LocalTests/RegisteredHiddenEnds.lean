import QG.Scalar.Integration.LocalTests.RegisteredHiddenMatrix
import QG.Scalar.Integration.Splitting.RegisteredHiddenPatch
import QG.Scalar.Integration.LocalTests.RegisteredHiddenTest
import QG.Scalar.Integration.Splitting.RegisteredOuterEscape

/-! Both ordered inverse colours approach the same unitary on every
escaping core input. The comparison uses the two common hidden sums
with the same time, slabs, corrected boundaries and colour order. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Integration.RegisteredSplitting.ColourSeries

open ScalarModel ScalarModel.BH Boson Fields Scattering Witness
open Scattering.RadialRegistration (base)
open private install_ordered from QG.Scalar.Integration.LocalTests.RegisteredColourPair

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
variable {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
variable {T T₀ Tg : Bool → ℕ → Op completedHilbert} {C B : ℝ} {out : Bool}
variable {U V U₀ Ug : Unitary completedHilbert completedHilbert}

private theorem bare_difference (c : Constants) (visible first : ℕ) (stage : ℕ → ℕ)
    (hC : 0 ≤ C) : Difference c visible first stage 0 C := by
  have hZero (j : ℕ) : difference c visible stage 0 j = 0 := by
    simp only [difference, Pi.zero_apply, mul_zero, zero_mul]
  constructor
  · intro j _
    rw [hZero]
    exact IsSelfAdjoint.zero _
  · intro j _ n v _
    rw [hZero, zero_apply]
    exact ⟨map_zero _, by rw [norm_zero]; positivity⟩
  · intro j _ M v
    simp only [Pi.zero_apply, smul_zero]
    exact ((M.realAction_apply (base c) 0).symm.trans (map_zero _)).symm

/-- Inverse order is colour one followed by colour zero. Approximating
both colours on the same span permits the first action to feed the second. -/
theorem Ordered.common_inverse (h : Ordered c s visible first stage K near T C B U)
    (hV : Ordered c s visible first stage K near 0 C B V) (hB : 0 < B)
    (hTest : HiddenTest c s visible first stage K near B out) :
    CommonAction out (hiddenFamilies c visible stage K B)
      (unitaryOp U.symm) (unitaryOp V.symm) := by
  have hPair {b : Bool} {X Y : Unitary completedHilbert completedHilbert}
      (hX : Installed c s visible first stage (K b) near (T b) C B X)
      (hY : Installed c s visible first stage (K b) near 0 C B Y) :
      CommonAction out (hiddenFamilies c visible stage K B)
        (unitaryOp X.symm) (unitaryOp Y.symm) := by
    refine hX.common_inverse (K := K) (b := b) hY hB ?_
    intro A hA g g' t
    exact Interval.common_inverse (K := K) (b := b) hB hA g g'
      (fun _ hj _ hu => hTest.polarized hB hj hu) t
  obtain ⟨_, _, rfl, hx, hy⟩ := h
  obtain ⟨_, _, rfl, hx', hy'⟩ := hV
  exact (hPair (b := false) hx hx').inverse_trans (hPair (b := true) hy hy')

/-- A single comparison unitary works for both signs and every input.
Only the position tests on the meeting visible words survive. -/
theorem Ordered.free_comparison (h₀ : Ordered c s visible first stage K near T₀ C B U₀)
    (hg : Ordered c s visible first stage K near Tg C B Ug)
    (hC : 0 ≤ C) (hK : ∀ i, Hidden c visible (K i) C)
    (hNear : Position c first near) (hB : B ∈ Ioc 0 (c.mass * r visible))
    (hTest : ∀ out, HiddenTest c s visible first stage K near B out) :
    ∃ V : FactorMap (elementaryBoundary c), Ordered c s visible first stage K near 0 C B V.map ∧
      ∀ out v, v ∈ collisionCore (base c) →
        let u := fun t => (base c).F.free t v
        let Y : Unitary completedHilbert completedHilbert := V.map
        Tendsto (fun t => U₀.symm (u t) - Y.symm (u t)) (times out) (𝓝 0) ∧
        Tendsto (fun t => Ug.symm (u t) - Y.symm (u t)) (times out) (𝓝 0) := by
  obtain ⟨X, hX, _, _⟩ := install_ordered (T := 0) s hC hK hNear
    (fun _ => bare_difference c visible first stage hC) hB
  refine ⟨X, hX, ?_⟩
  intro sign v hv u Y
  have hu := hidden_free visible stage K B hv
  exact ⟨(h₀.common_inverse hX hB.1 (hTest sign)).2 u hu,
    (hg.common_inverse hX hB.1 (hTest sign)).2 u hu⟩

end QG.Scalar.Integration.RegisteredSplitting.ColourSeries
