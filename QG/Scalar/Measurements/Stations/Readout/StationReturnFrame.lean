import QG.Canonical.Stations
import QG.Scalar.Integration.Operations.Admission
import QG.Boson.AmpSpace

/-! The literal inverse-transported station axes and the laboratory lift. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition
open QG.Canonical.StationFlags QG.Canonical.Stations
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

private theorem stationReturnInverse_valid (S : Tangent) {f : Amp} (hf : Amplitude f) :
    Amplitude (S.inverse f) := by
  obtain ⟨_, h⟩ := S.continuous.2
  exact (h f hf).1

private theorem stationReturnInverse_pair (S : Tangent) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) :
    (pairAmp (S.inverse f) (S.inverse g)).im = (pairAmp f g).im := by
  rw [← S.symplectic _ _ (stationReturnInverse_valid S hf) (stationReturnInverse_valid S hg),
    realFrame_pair_congr (S.onto f hf).1 (S.onto g hg).1]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type} [Fintype ι]

theorem stationReturnedGroup_shift (S : History → Tangent) (z : Label)
    {L : ℝ} (hL : 0 < L) (t : ℝ) (T : OscFrame w ι) (I : Finset ι) :
    Shift (fun i : ↥I => returnedGroup w S z L t T I 0 (i,false))
      (fun i : ↥I => returnedGroup w S z L t T I 0 (i,true)) := by
  let U := S [(z,t+0)]
  let q (i : ↥I) := dilate L⁻¹ (T.q i.val)
  let p (i : ↥I) := dilate L⁻¹ (T.p i.val)
  have hq (i : ↥I) := dilate_valid (inv_pos.mpr hL) (T.skew.1 i.val).1
  have hp (i : ↥I) := dilate_valid (inv_pos.mpr hL) (T.skew.1 i.val).2
  change Shift (fun i => U.inverse (q i)) (fun i => U.inverse (p i))
  refine ⟨fun i => ⟨stationReturnInverse_valid U (hq i), stationReturnInverse_valid U (hp i)⟩,
    fun i j => ?_⟩
  rw [stationReturnInverse_pair U (hq i) (hq j), stationReturnInverse_pair U (hp i) (hp j),
    stationReturnInverse_pair U (hq i) (hp j)]
  simpa only [q, p, dilate_pair (inv_pos.mpr hL), Subtype.ext_iff] using T.skew.2 i.val j.val

omit [Fintype ι] in
theorem stationReturn_lift (lab : Apparatus x) (T : OscFrame w ι) (I : Finset ι)
    (G : ℝ → AxisIndex ↥I → Amp) (U : Unitary x.H x.H)
    (hU : ∀ (j : AxisIndex ↥I) (t : ℝ) (v : x.H.E), w.W (t • axis T (j.1.val,j.2)) (U v) = U (x.F.D (t • G 0 j) v)) :
    Nonempty (Return lab T I G) := by
  let V : Unitary lab.H lab.H := splitUnitary lab.split U (LinearIsometryEquiv.refl ℂ _)
  have hV (u : x.H.E) (v : lab.equipment.E) : V (lab.split.pair u v) = lab.split.pair (U u) v :=
    splitUnitary_pair _ _ _ _ _
  refine ⟨⟨V, fun B => ?_, fun j t => ?_⟩⟩
  · apply onTotal (pairTotal lab.split)
    rintro ⟨u,v⟩
    simp only [pullOp, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hV, lab.split.second]
    exact V.symm_apply_eq.mpr (hV u (B v)).symm
  · apply onTotal (pairTotal lab.split)
    rintro ⟨u,v⟩
    simp only [pullOp, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, hV, lab.split.first, hU]
    exact V.symm_apply_eq.mpr (hV (x.F.D (t • G 0 j) u) v).symm

end QG.Scalar.Measurements.Stations
