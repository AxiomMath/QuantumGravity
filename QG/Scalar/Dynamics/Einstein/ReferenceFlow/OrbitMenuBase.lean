import QG.Scalar.Dynamics.Radiation.Shares.BroadReach
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadMenuBase

/-! The laboratory menus for compact families of unit-strength Schwartz labels. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Radiation Approximation
open Boson.Labels (fieldScale)
open private weightAmp_real_smul from QG.Scalar.Fields.Operators.MarkedMovingDisplacement

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- A single family of totally bounded menus eventually contains the weighted
laboratory readings of every compact family of Schwartz labels. -/
theorem orbit_menu_base (c : Constants) :
    ∃ B : ℕ → Set RealFrameAmbient, (∀ n, TotallyBounded (B n)) ∧ (∀ n, 0 ∈ B n) ∧
      ∀ {L : ℕ → ℝ} {z : ℕ → Label} {K : Set Label}, Tendsto L atTop atTop →
        IsCompact K → (∀ n, z n ∈ K) → ∀ᶠ i in atTop,
          broadLabRead (L i) (amplitude c.hbar (z i)) ∈ B ⌈L i⌉₊ := by
  obtain ⟨tests,hTests⟩ := gauge_lists (fun _ => 2)
  let W := weightAmp (labelWeight 2)
  let Q (n : ℕ) : Set RealFrameAmbient := (fun z => ampLp (W (amplitude c.hbar z))) '' tests.sets 0 n
  have hTotal (n : ℕ) : TotallyBounded (Q n) := by
    have hScale : 0 < ‖fieldScale c.hbar‖ := by
      unfold fieldScale
      exact norm_pos_iff.mpr (inv_ne_zero (Complex.ofReal_ne_zero.mpr
        (Real.sqrt_pos.2 (mul_pos (by norm_num) c.quantum)).ne'))
    apply tb_lipschitz (hTests 0 n) (mul_pos (by norm_num : (0:ℝ) < 8) hScale)
    intro z _ w _
    have hz := weighted_amplitude_valid 2 c.quantum z
    have hw := weighted_amplitude_valid 2 c.quantum w
    rw [dist_eq_norm, dist_eq_norm, ← ampLp_sub hz hw, ampLp_norm (amplitude_sub hz hw),
      ← weightAmp_sub, ← amplitude_sub_label, ← map_sub]
    exact amplitude_gauge c.quantum 2 (z-w)
  let S (n : ℕ) : Set RealFrameAmbient := {u | ∃ s ∈ Icc (-(n:ℝ)) (n:ℝ), ∃ f : Amp,
    Amplitude f ∧ ampLp f ∈ Q n ∧ ampLp (s • f) = u}
  let D (n : ℕ) : Set RealFrameAmbient := {u | ∃ l ∈ Icc (1:ℝ) (n:ℝ), ∃ f : Amp,
    Amplitude f ∧ Amplitude (W f) ∧ ampLp (W f) ∈ S n ∧ ampLp (W (dilate l f)) = u}
  have hD (n : ℕ) : TotallyBounded (D n) :=
    broad_compact_dilation (broad_compact_smul (hTotal n) (n:ℝ)) (n:ℝ)
  refine ⟨fun n => {0} ∪ D n, fun n => (totallyBounded_singleton (0 : RealFrameAmbient)).union (hD n),
    fun _ => Or.inl rfl, ?_⟩
  intro L z K hL hK hz
  let U (j : ℕ) := interior (tests.sets 0 j)
  have hCover : K ⊆ ⋃ j, U j := by
    intro q _
    obtain ⟨j,hj⟩ := tests.cover 0 q
    exact mem_iUnion.mpr ⟨j,mem_interior_iff_mem_nhds.mpr hj⟩
  have hMono : Monotone U := fun _ _ hj => interior_mono (tests.grows 0 hj)
  obtain ⟨k,hk⟩ := hK.elim_directed_cover U (fun _ => isOpen_interior) hCover hMono.directed_le
  filter_upwards [hL.eventually_ge_atTop 1, hL.eventually_ge_atTop (k:ℝ)] with i hl hi
  let l := L i
  let n := ⌈l⌉₊
  let f := amplitude c.hbar (z i)
  have hf : Amplitude f := amplitude_valid c.quantum (z i)
  have hfWeight : Amplitude (W f) := weighted_amplitude_valid 2 c.quantum (z i)
  have hIndex : k ≤ n := Nat.cast_le.mp (hi.trans (Nat.le_ceil l))
  have hIn : z i ∈ tests.sets 0 n := interior_subset (hMono hIndex (hk (hz i)))
  have hBound : |l| ≤ (n:ℝ) := (abs_of_nonneg (zero_le_one.trans hl)).trans_le (Nat.le_ceil l)
  have hWeightEq : W (l • f) = l • W f := weightAmp_real_smul _ _ _
  have hScaledWeight : Amplitude (W (l • f)) := by
    rw [hWeightEq]
    exact line_valid hfWeight l
  refine Or.inr ⟨l, ⟨hl, Nat.le_ceil l⟩, l • f, line_valid hf l, hScaledWeight, ?_, rfl⟩
  exact ⟨l, abs_le.mp hBound, W f, hfWeight, mem_image_of_mem _ hIn, congrArg ampLp hWeightEq.symm⟩

end QG.Scalar.Dynamics.Einstein
