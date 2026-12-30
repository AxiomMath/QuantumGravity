import QG.Scalar.Measurements.Stations.Readout.StationReturnFrame
import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateMetaplecticRows
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalQuadraticFrameCoordinates

/-! Transport of Weyl lines and station returns on the original apparatus. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Witness QG.Recognition QG.Canonical.StationFlags
open scoped Classical

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open QG.Scalar.Laboratory (faceOneDate_phaseRows)
open QG.Scalar.Evaporation.TerminalQuadraticFrameCoordinates (amplitudeCombination)

theorem stationMoveReturn {ι : Type} [Fintype ι] {c : Constants} {x : Realized c}
    {w : Field x} {lab : Apparatus x} {T : OscFrame w ι} {I : Finset ι}
    {f g : ℝ → AxisIndex ↥I → Amp} (R : Return lab T I f)
    (U : Unitary x.H x.H)
    (h : ∀ j (t : ℝ) v, U (x.F.D (t • f 0 j) v) = x.F.D (t • g 0 j) (U v)) :
    ∃ Q : Return lab T I g, Q.identify =
      (QG.Scalar.Integration.splitUnitary lab.split U (LinearIsometryEquiv.refl ℂ _)).symm.trans R.identify := by
  let V : Unitary lab.H lab.H := splitUnitary lab.split U (LinearIsometryEquiv.refl ℂ _)
  have hV (u : x.H.E) (a : lab.equipment.E) :
      V (lab.split.pair u a) = lab.split.pair (U u) a := splitUnitary_pair _ _ _ _ _
  have hInv (u : x.H.E) (a : lab.equipment.E) :
      V.symm (lab.split.pair u a) = lab.split.pair (U.symm u) a := by
    apply V.symm_apply_eq.mpr
    rw [hV, U.apply_symm_apply]
  have hComp (A : Op lab.H) :
      pullOp (V.symm.trans R.identify) A = pullOp V.symm (pullOp R.identify A) := by
    apply ContinuousLinearMap.ext
    intro v
    rfl
  refine ⟨⟨V.symm.trans R.identify, ?_, ?_⟩, rfl⟩
  · intro B
    rw [hComp, R.equipment]
    apply onTotal (pairTotal lab.split)
    rintro ⟨u, a⟩
    simp only [pullOp, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_symm, hInv,
      lab.split.second, hV, U.apply_symm_apply]
  · intro j t
    rw [hComp, R.axes]
    apply onTotal (pairTotal lab.split)
    rintro ⟨u, a⟩
    simp only [pullOp, mul_apply_eq_comp, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry, LinearIsometryEquiv.symm_symm, hInv,
      lab.split.first, hV, h, U.apply_symm_apply]

theorem stationMoveLines {ι : Type} [Fintype ι] {c : Constants} {x : Realized c}
    (f g : AxisIndex ι → Amp) (U : Unitary x.H x.H)
    (h : ∀ a v, U (x.F.D (amplitudeCombination
      (faceOneDate_phaseRows (fun i => f (i,false)) (fun i => f (i,true))) a) v) =
      x.F.D (amplitudeCombination
      (faceOneDate_phaseRows (fun i => g (i,false)) (fun i => g (i,true))) a) (U v)) :
    ∀ j (t : ℝ) v, U (x.F.D (t • f j) v) = x.F.D (t • g j) (U v) := by
  have hSingle (r : ι ⊕ ι → Amp) (k : ι ⊕ ι) (t : ℝ) :
      amplitudeCombination r (WithLp.toLp 2 (Pi.single k t)) = t • r k := by
    simp [amplitudeCombination]
  intro j t v
  have hHalf (u : Amp) : (t/2 : ℝ) • ((2 : ℂ) • u) = t • u := by
    change ((↑(t/2) : ℂ) • ((2 : ℂ) • u)) = (t : ℂ) • u
    rw [smul_smul, show (↑(t/2) : ℂ) * 2 = (t : ℂ) by push_cast; ring]
  rcases j with ⟨i, _ | _⟩
  · simpa only [hSingle, faceOneDate_phaseRows, Sum.elim_inl, hHalf] using
      h (WithLp.toLp 2 (Pi.single (Sum.inl i) (t/2))) v
  · simpa only [hSingle, faceOneDate_phaseRows, Sum.elim_inr] using
      h (WithLp.toLp 2 (Pi.single (Sum.inr i) t)) v

end QG.Scalar.Measurements.Stations
