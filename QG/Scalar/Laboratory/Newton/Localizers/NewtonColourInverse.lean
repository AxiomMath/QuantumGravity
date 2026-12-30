import QG.Scalar.Laboratory.Newton.Localizers.NewtonColourProjection
import QG.Scalar.Integration.LocalTests.RegisteredColourInstallation

/-! Both orientations of an installed colour on a narrow joint cut. -/

noncomputable section

open Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition Scattering
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open private stone_add stone_zero from QG.Scalar.Scattering.UpperClock.Operators.UpperGroupIntertwine
open private outer_projection_of_subset from QG.Scalar.Fields.Returns.Closing.RareReturnOuterDiagonalGraph

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 900000

private theorem colour_replace {H : Hilbert} (U V : Unitary H H) (x y : H.E) :
    ‖U x - V x‖ ≤ 2 * ‖x - y‖ + ‖U y - V y‖ := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U y) _).trans ?_
  refine (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub _ (V y) _)).trans ?_
  rw [← map_sub, U.norm_map, ← map_sub V, V.norm_map, norm_sub_rev y x]
  exact le_of_eq (by ring)

variable {c : Constants} {s : Schedule} {visible first : ℕ} {stage : ℕ → ℕ}
    {K : ℕ → ℕ → Op completedHilbert} {near T : ℕ → Op completedHilbert}
    {C B d t : ℝ} {A : Set ℝ} {v : completedHilbert.E}

/-- Transfer the comparison to the inverse by applying the direct
estimate to a joint cut of the inverse reference orbit. -/
theorem NewtonColourBounds.both (bounds : NewtonColourBounds c C d) (hd : 1 ≤ d)
    (D : Interval c s visible first stage K near T C A)
    (form : NewtonColourForm c D.generator d) (ht : |t| ≤ c.hbar⁻¹)
    (V : Unitary completedHilbert completedHilbert)
    (direct : ∀ w : completedHilbert.E, (base c).F.energy.P (newtonColourBand d 2) w = w →
      finiteCount (base c) ⌈d^8⌉₊ w → ‖V w - D.flow t w‖ ≤ 2 * (d^8)⁻¹ * ‖w‖)
    (hv : (base c).F.energy.P (newtonColourBand d 1) v = v)
    (hn : finiteCount (base c) ⌈d^4⌉₊ v) :
    ‖V v - D.flow t v‖ ≤ 4 * (d^8)⁻¹ * ‖v‖ ∧
    ‖V.symm v - D.flow (-t) v‖ ≤ 4 * (d^8)⁻¹ * ‖v‖ := by
  have hd₀ := zero_lt_one.trans_le hd
  have hδ : 0 ≤ (d^8)⁻¹ := by positivity
  constructor
  · have hv' := outer_projection_of_subset (base c).F.energy
      (I := newtonColourBand d 1) (J := newtonColourBand d 2) measurableSet_Icc
      measurableSet_Icc (newton_colour_mono hd₀ (by norm_num)) v
    rw [hv] at hv'
    have hn' := finiteCount_mono
      (show ⌈d^4⌉₊ ≤ ⌈d^8⌉₊ from Nat.ceil_mono (pow_le_pow_right₀ hd (by decide))) hn
    exact (direct v hv' hn').trans (by gcongr; norm_num)
  · obtain ⟨w,hw,hwn,hwN,herr⟩ := bounds.move D form (t := -t) (by rwa [abs_neg]) hv hn
    rw [← V.norm_map, map_sub, V.apply_symm_apply, norm_sub_rev]
    let u := D.flow (-t) v
    have he : D.flow t u = v := by
      unfold u
      rw [← D.inverse, LinearIsometryEquiv.apply_symm_apply]
    calc
      _ = ‖V u - D.flow t u‖ := by rw [he]
      _ ≤ 2 * ‖u - w‖ + ‖V w - D.flow t w‖ := colour_replace V (D.flow t) u w
      _ ≤ 2 * ((d^8)⁻¹ * ‖v‖) + 2 * (d^8)⁻¹ * ‖v‖ :=
        add_le_add (mul_le_mul_of_nonneg_left herr (by norm_num))
          ((direct w hw hwn).trans (mul_le_mul_of_nonneg_left hwN (by positivity)))
      _ = _ := by ring

/-- On the full window the inverse comparison costs exactly the
diagonal versus the inverse slab group. -/
theorem newton_colour_cancel (D : Blocks c s visible first stage K near T C B)
    (hB : 0 < B) (j : ℕ) {G : Spectrum completedHilbert}
    {U : ℝ → Unitary completedHilbert completedHilbert} (hU : Stone G U)
    (X : Unitary completedHilbert completedHilbert)
    (hOn : ∀ w, X ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) w) =
      D.boundary j t ((base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) w))
    (hv : (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) v = v) :
    ‖(X.trans (U t)).symm v - (D.full j).flow (-t) v‖ =
      ‖D.diagonal j (-t) v - U (-t) v‖ := by
  let F := D.full j
  let y := F.flow (-t) v
  have hy := (F.support ((rareReturn_outerDyadicBoundaryWindow_laws hB).1 j)).2 (-t) v
  rw [hv] at hy
  have hX := hOn y
  rw [show (base c).F.energy.P (rareReturn_outerDyadicBoundaryWindow B j) y = y from hy] at hX
  change X y = D.diagonal j (-t) (F.flow t (F.flow (-t) v)) at hX
  rw [stone_add F.stone, add_neg_cancel, stone_zero F.stone] at hX
  rw [← (X.trans (U t)).norm_map, map_sub, LinearIsometryEquiv.apply_symm_apply]
  change ‖v - U t (X y)‖ = _
  rw [hX, ← (U (-t)).norm_map, map_sub, stone_add hU, neg_add_cancel, stone_zero hU,
    norm_sub_rev]

end QG.Scalar.Laboratory
