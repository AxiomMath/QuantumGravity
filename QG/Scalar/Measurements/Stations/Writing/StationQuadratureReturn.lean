import QG.Scalar.Measurements.Stations.Readout.StationSharpAxis
import QG.Scalar.Measurements.Stations.Pulses.StationQuadratureProjection
import QG.Scalar.BlackHoles.Records.Memory.Algebra
import QG.Scalar.Integration.Operations.Admission
import QG.Scalar.Fields.Operators.OrdinaryGraphLinear

/-! The returned ordinary quadrature lines on the sharp writer image. -/

noncomputable section

open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Boson QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Scalar.Fields
open QG.Scalar.Records (left_of_commute split_commute pairWith_adjoint)
open QG.Scalar.Integration (splitUnitary splitUnitary_pair)
open private response_moving_clock_deriv from QG.Scalar.Fields.Probes.Moments.ResponseClockComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

private theorem stationLeft_mul {H K L : Hilbert} (J : Split H K L) (A B : Op H) :
    J.left.pull A * J.left.pull B = J.left.pull (A * B) := by
  apply onTotal (pairTotal J)
  rintro ⟨a,b⟩
  simp only [mul_apply_eq_comp, J.first]

private theorem stationPull_apply {H : Hilbert} (U : Unitary H H) (B : Op H) (v : H.E) :
    pullOp U B v = U.symm (B (U v)) := rfl

private theorem stationPull_commute {H : Hilbert} (U : Unitary H H) {A B : Op H}
    (h : Commute A B) : Commute (pullOp U A) (pullOp U B) := by
  apply ContinuousLinearMap.ext
  intro v
  change pullOp U A (pullOp U B v) = pullOp U B (pullOp U A v)
  simp only [stationPull_apply, LinearIsometryEquiv.apply_symm_apply]
  exact congrArg U.symm (DFunLike.congr_fun h.eq (U v))

private theorem stationPull_symm {H : Hilbert} (U : Unitary H H) (B : Op H) :
    pullOp U (pullOp U.symm B) = B := by
  ext v
  simp only [stationPull_apply, LinearIsometryEquiv.symm_symm, LinearIsometryEquiv.symm_apply_apply]

private theorem stationPull_equipment {H K L : Hilbert} (J : Split H K L) (U : Unitary L L)
    (hU : ∀ B, pullOp U (J.right.pull B) = J.right.pull B) (B : Op K) :
    pullOp U.symm (J.right.pull B) = J.right.pull B := by
  calc
    _ = pullOp U.symm (pullOp U (J.right.pull B)) := congrArg (pullOp U.symm) (hU B).symm
    _ = _ := stationPull_symm U.symm (J.right.pull B)

private theorem stationReturn_product {H K L : Hilbert} (J : Split H K L) (U : Unitary L L)
    (hU : ∀ B, pullOp U (J.right.pull B) = J.right.pull B) (e : K.E) (he : ‖e‖ = 1) :
    ∃ A : Op H, ∀ a b, U (J.pair a b) = J.pair (A a) b := by
  have h : ∀ B, Commute (unitaryOp U) (J.right.pull B) := by
    intro B
    apply ContinuousLinearMap.ext
    intro v
    have hv := DFunLike.congr_fun (hU B) v
    change U.symm (J.right.pull B (U v)) = J.right.pull B v at hv
    exact (U.symm_apply_eq.mp hv).symm
  refine ⟨sandwich (pairWith J e) (unitaryOp U), fun a b => ?_⟩
  have hp := DFunLike.congr_fun (left_of_commute J e he _ h) (J.pair a b)
  rw [J.first] at hp
  exact hp.symm

private def stationOrdinaryLift {c : Constants} {x : Realized c} (lab : Apparatus x)
    (f : Amp) (t : ℝ) : Unitary lab.H lab.H :=
  splitUnitary lab.split (x.F.D (t • f)) (LinearIsometryEquiv.refl ℂ _)

private theorem stationOrdinaryLift_op {c : Constants} {x : Realized c} (lab : Apparatus x)
    (f : Amp) (t : ℝ) :
    unitaryOp (stationOrdinaryLift lab f t) = lab.split.left.pull (unitaryOp (x.F.D (t • f))) := by
  apply onTotal (pairTotal lab.split)
  rintro ⟨a,b⟩
  change stationOrdinaryLift lab f t (lab.split.pair a b) = _
  rw [stationOrdinaryLift, splitUnitary_pair, lab.split.first]
  rfl

variable {c : Constants} {x : Realized c} {w : Field x}
  {N : ℕ} {k : Scale N} {lab : Apparatus x} {T : OscFrame w k.Ports}
  {R : Columns lab.equipment (RegisterIndex k)}
  {I : Finset k.Ports} {key : Key k} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp} {encode : Iso k.Message lab.equipment}

private def stationReturnedSharp (D : Return lab T I G) (F : Unitary lab.H lab.H) :
    Unitary lab.H lab.H :=
  (D.identify.trans F).trans D.identify.symm

private theorem stationReturnedSharp_apply (D : Return lab T I G)
    (F : Unitary lab.H lab.H) (v : lab.H.E) :
    stationReturnedSharp D F v = pullOp D.identify (unitaryOp F) v := rfl

private theorem stationReturnedAxis_derivative (D : Return lab T I G)
    (M : LetterMoments R encode) (hF : Sharp lab T R I key F)
    (j : AxisIndex ↥I) (a : x.H.E) {β : Type} [Fintype β]
    (n : β → k.Ports → ℕ) (y : β → Key k → Bool) (v : β → R.rem.E) (d : β → ℂ)
    {e z : lab.equipment.E} (he : ‖e‖ = 1)
    (heq : e = ∑ b, d b • R.V (n b,y b) (v b))
    (hz : Graph (M.quad (j.1.val,j.2)).operator e z) :
    HasDerivAt
      (fun t => stationOrdinaryLift lab (G 0 j) (Real.sqrt 2 * t)
        (stationReturnedSharp D F (lab.split.pair a e)))
      (Complex.I • stationReturnedSharp D F (lab.split.pair a z)) 0 := by
  obtain ⟨C,hC⟩ := stationReturn_product lab.split D.identify D.equipment e he
  obtain ⟨A,hWave,hA⟩ := stationSpectrumOnLeft lab.split (w.Φ (axis T (j.1.val,j.2)))
  have hGraph : Graph A.operator (F (lab.split.pair (C a) e))
      ((Real.sqrt 2)⁻¹ • F (lab.split.pair (C a) z)) := by
    rw [heq] at hz ⊢
    exact stationSharp_axis_graph M hF j A hA _ n y v d hz
  have hDeriv := ((stationWave_stone A).2 _ _).mpr hGraph
  let B := D.identify.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMove := (B.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hDeriv
  have hOrbit (t : ℝ) :
      B (stationWave A t (F (lab.split.pair (C a) e))) =
        stationOrdinaryLift lab (G 0 j) t (stationReturnedSharp D F (lab.split.pair a e)) := by
    have hp := DFunLike.congr_fun (D.axes j t) (stationReturnedSharp D F (lab.split.pair a e))
    rw [← stationOrdinaryLift_op] at hp
    have hValid : Amplitude (axis T (j.1.val,j.2)) := by
      rcases j with ⟨j,_|_⟩
      · exact (T.skew.1 _).1
      · exact (T.skew.1 _).2
    have hPhys : unitaryOp (w.W (t • axis T (j.1.val,j.2))) =
        (w.Φ (axis T (j.1.val,j.2))).bounded (wave t) :=
      ContinuousLinearMap.ext ((w.physical _ hValid).1 t)
    rw [hPhys, ← hWave] at hp
    change D.identify.symm (A.bounded (wave t) (F (lab.split.pair (C a) e))) = _
    simpa only [stationPull_apply, stationReturnedSharp, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, hC, unitaryOp,
      LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry] using hp
  have hMoved : HasDerivAt (fun t => stationOrdinaryLift lab (G 0 j) t
      (stationReturnedSharp D F (lab.split.pair a e)))
      ((Real.sqrt 2)⁻¹ • (Complex.I • stationReturnedSharp D F (lab.split.pair a z))) 0 := by
    change HasDerivAt (fun t => B (stationWave A t _))
      (B (Complex.I • ((Real.sqrt 2)⁻¹ • _))) 0 at hMove
    rw [← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul,
      smul_comm Complex.I ((Real.sqrt 2)⁻¹)] at hMove
    change HasDerivAt _ ((Real.sqrt 2)⁻¹ • (Complex.I • D.identify.symm (F (lab.split.pair (C a) z)))) 0 at hMove
    simpa only [hOrbit, stationReturnedSharp, LinearIsometryEquiv.trans_apply, hC] using hMove
  have hScale : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)
  have hScaled := (show HasDerivAt _ _ (Real.sqrt 2 * (0 : ℝ)) by simpa using hMoved).scomp 0 hScale
  change HasDerivAt (fun t => stationOrdinaryLift lab (G 0 j) (Real.sqrt 2 * t) _)
    (Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • _)) 0 at hScaled
  simpa only [smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))] using hScaled


private theorem stationOrdinary_commute (S : Sectors x.H) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (h : (pairAmp f g).im = 0)
    (s t : ℝ) :
    Commute (unitaryOp (S.displacement (s • f))) (unitaryOp (S.displacement (t • g))) := by
  have hp : (pairAmp (s • f) (t • g)).im = 0 := by
    change (pairAmp ((s : ℂ) • f) ((t : ℂ) • g)).im = 0
    rw [pair_smul_left, pair_smul_right, Complex.conj_ofReal]
    simp [Complex.mul_im, h]
  have hq : (pairAmp (t • g) (s • f)).im = 0 := by
    rw [← pair_conj, Complex.conj_im, hp, neg_zero]
  apply ContinuousLinearMap.ext
  intro v
  change S.displacement _ (S.displacement _ v) = S.displacement _ (S.displacement _ v)
  rw [S.displacement_mul (line_valid hf s) (line_valid hg t),
    S.displacement_mul (line_valid hg t) (line_valid hf s), ordinaryPhase, ordinaryPhase,
    hp, hq, add_comm (s • f)]

private theorem stationReturnedResidual_commutes (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (D : Return lab T I G) (hF : Sharp lab T R I key F)
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {r : Amp} (hr : Amplitude r) (hOrth : ∀ j, (pairAmp (G 0 j) r).im = 0) (t : ℝ) :
    Commute (unitaryOp (stationOrdinaryLift lab r t)) (unitaryOp (stationReturnedSharp D F)) := by
  let U := D.identify
  let V := unitaryOp (stationOrdinaryLift lab r t)
  let W := pullOp U.symm V
  have hW (B : Op lab.equipment) : Commute W (lab.split.right.pull B) := by
    have h := stationPull_commute U.symm (split_commute lab.split (unitaryOp (x.F.D (t • r))) B)
    rw [← stationOrdinaryLift_op, stationPull_equipment lab.split U D.equipment B] at h
    exact h
  let b := sandwich (pairWith lab.split e) W
  have hb : lab.split.left.pull b = W := left_of_commute lab.split e he W hW
  have hAxis (j : AxisIndex ↥I) (s : ℝ) :
      Commute (lab.split.left.pull (unitaryOp (w.W (s • axis T (j.1.val,j.2))))) W := by
    have hg : Amplitude (G 0 j) := by
      rcases j with ⟨j,_|_⟩
      · exact (hG.1 j).1
      · exact (hG.1 j).2
    have h := stationOrdinary_commute S hg hr (hOrth j) s t
    have hS' : x.F.D = S.displacement := by rw [hS]; rfl
    rw [← hS'] at h
    have hL := stationPull_commute U.symm (show
        Commute (lab.split.left.pull (unitaryOp (x.F.D (s • G 0 j)))) V by
      dsimp only [V]
      rw [stationOrdinaryLift_op]
      change _ * _ = _ * _
      rw [stationLeft_mul, stationLeft_mul, h.eq])
    rw [← D.axes] at hL
    change Commute (pullOp U.symm (pullOp U _)) W at hL
    have hBack (O : Op lab.H) : pullOp U.symm (pullOp U O) = O := by
      simpa only [LinearIsometryEquiv.symm_symm] using stationPull_symm U.symm O
    rwa [hBack] at hL
  have hB : ∀ i ∈ I, (∀ s : ℝ, Commute b (unitaryOp (w.W (s • T.q i)))) ∧
      (∀ s : ℝ, Commute b (unitaryOp (w.W (s • T.p i)))) := by
    have hDown (A : Op x.H) (h : Commute (lab.split.left.pull b) (lab.split.left.pull A)) :
        Commute b A := by
      apply ContinuousLinearMap.ext
      intro a
      have ha := DFunLike.congr_fun h.eq (lab.split.pair a e)
      simp only [mul_apply_eq_comp, lab.split.first] at ha
      have hs := congrArg (pairWith lab.split e).adjoint ha
      rw [pairWith_adjoint, pairWith_adjoint, inner_self_eq_norm_sq_to_K, he] at hs
      simpa only [one_pow, RCLike.ofReal_one, one_smul, mul_apply_eq_comp] using hs
    intro i hi
    constructor <;> intro s
    · apply hDown
      rw [hb]
      exact (hAxis (⟨i,hi⟩,false) s).symm
    · apply hDown
      rw [hb]
      exact (hAxis (⟨i,hi⟩,true) s).symm
  have hs := stationSharp_commutes_field hF b hB
  rw [hb] at hs
  have hh := stationPull_commute U hs
  rw [show W = pullOp U.symm V by rfl, stationPull_symm] at hh
  exact hh

end QG.Scalar.Measurements.Stations
