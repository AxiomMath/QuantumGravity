import QG.Scalar.Measurements.Stations.Readout.StationSharpPrefixGraph

/-! Transport the entangled selected-axis graph and unused equipment
operators through the literal returned identification. -/

noncomputable section
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Spectral
open QG.Canonical.StationFlags QG.Boson QG.Scalar.Fields
open QG.Scalar.Records (left_of_commute split_commute pairWith_adjoint)
open private stationPull_apply stationPull_commute stationPull_symm stationPull_equipment
  stationLeft_mul stationOrdinaryLift stationOrdinaryLift_op stationOrdinary_commute
  from QG.Scalar.Measurements.Stations.Writing.StationQuadratureReturn
open private stationScaledOrbit from QG.Scalar.Measurements.Stations.Readout.StationQuadrature

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 950000

variable {c : Constants} {x : Realized c} {w : Field x}
  {ι Key : Type} {lab : Apparatus x} {T : OscFrame w ι}
  {R : Columns lab.equipment (StationNumberLabel ι Key)}
  {I : Finset ι} {key : Key} {F : Unitary lab.H lab.H}
  {G : ℝ → AxisIndex ↥I → Amp}

def stationPrefixReturned (D : Return lab T I G) (F : Unitary lab.H lab.H) : Unitary lab.H lab.H :=
  (D.identify.trans F).trans D.identify.symm

theorem stationPrefixReturned_op (D : Return lab T I G) (F : Unitary lab.H lab.H) :
    unitaryOp (stationPrefixReturned D F) = pullOp D.identify (unitaryOp F) := rfl

private theorem stationPrefixIdentify_equipment (D : Return lab T I G) (B : Op lab.equipment) :
    Commute (unitaryOp D.identify) (lab.split.right.pull B) := by
  apply ContinuousLinearMap.ext
  intro v
  have hv := DFunLike.congr_fun (D.equipment B) v
  change D.identify.symm (lab.split.right.pull B (D.identify v)) = lab.split.right.pull B v at hv
  exact (D.identify.symm_apply_eq.mp hv).symm

theorem stationPrefixReturned_commutes_equipment (D : Return lab T I G) (B : Op lab.equipment)
    (hB : Commute (unitaryOp F) (lab.split.right.pull B)) :
    Commute (unitaryOp (stationPrefixReturned D F)) (lab.split.right.pull B) := by
  rw [stationPrefixReturned_op, ← D.equipment B]
  exact stationPull_commute D.identify hB

/-- The scaled ordinary returned axis differentiates to the original
bounded equipment quadrature on the actual entangled input. -/
theorem stationPrefixReturned_axis_derivative (D : Return lab T I G)
    (hF : StationSharpColumns (T := T) (R := R) (I := I) (key := key) F)
    (j : AxisIndex ↥I) (cap : ℕ) (v : lab.H.E)
    (hv : lab.split.right.pull (stationColumnProjection R {b | b.1 j.1.val ≤ cap}) v = v) :
    HasDerivAt (fun t => stationScaledOrbit lab (G 0 j) t (stationPrefixReturned D F v))
      (Complex.I • stationPrefixReturned D F
        (lab.split.right.pull (stationBoundedQuadrature R cap (j.1.val,j.2)) v)) 0 := by
  let P := stationColumnProjection R {b | b.1 j.1.val ≤ cap}
  let B := stationBoundedQuadrature R cap (j.1.val,j.2)
  have hv' : lab.split.right.pull P (D.identify v) = D.identify v := by
    have h := DFunLike.congr_fun (stationPrefixIdentify_equipment D P).eq v
    change D.identify (lab.split.right.pull P v) = lab.split.right.pull P (D.identify v) at h
    rw [hv] at h
    exact h.symm
  obtain ⟨A,hWave,hA⟩ := stationSpectrumOnLeft lab.split (w.Φ (axis T (j.1.val,j.2)))
  have hGraph := stationSharpPrefix_axis_graph hF j A hA cap (D.identify v) hv'
  have hDeriv := ((stationWave_stone A).2 _ _).mpr hGraph
  let J := D.identify.symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hMove := (J.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hDeriv
  have hValid : Amplitude (axis T (j.1.val,j.2)) := by
    rcases j with ⟨j,_|_⟩
    · exact (T.skew.1 _).1
    · exact (T.skew.1 _).2
  have hOrbit (t : ℝ) :
      J (stationWave A t (F (D.identify v))) =
        stationOrdinaryLift lab (G 0 j) t (stationPrefixReturned D F v) := by
    have hp := DFunLike.congr_fun (D.axes j t) (stationPrefixReturned D F v)
    rw [← stationOrdinaryLift_op] at hp
    have hPhys : unitaryOp (w.W (t • axis T (j.1.val,j.2))) =
        (w.Φ (axis T (j.1.val,j.2))).bounded (wave t) :=
      ContinuousLinearMap.ext ((w.physical _ hValid).1 t)
    rw [hPhys, ← hWave] at hp
    change D.identify.symm (A.bounded (wave t) (F (D.identify v))) = _
    simpa only [stationPull_apply, stationPrefixReturned, LinearIsometryEquiv.trans_apply,
      LinearIsometryEquiv.apply_symm_apply, unitaryOp, LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using hp
  have hB := DFunLike.congr_fun (stationPrefixIdentify_equipment D B).eq v
  change D.identify (lab.split.right.pull B v) = lab.split.right.pull B (D.identify v) at hB
  have hMoved : HasDerivAt (fun t => stationOrdinaryLift lab (G 0 j) t
      (stationPrefixReturned D F v))
      ((Real.sqrt 2)⁻¹ • (Complex.I • stationPrefixReturned D F (lab.split.right.pull B v))) 0 := by
    change HasDerivAt (fun t => J (stationWave A t _))
      (J (Complex.I • ((Real.sqrt 2)⁻¹ • F (lab.split.right.pull B (D.identify v))))) 0 at hMove
    rw [← hB, ← Complex.coe_smul, map_smul, map_smul, Complex.coe_smul,
      smul_comm Complex.I ((Real.sqrt 2)⁻¹)] at hMove
    exact hMove.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => (hOrbit t).symm)
  have hScale : HasDerivAt (fun t : ℝ => Real.sqrt 2 * t) (Real.sqrt 2) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (Real.sqrt 2)
  have hScaled := (show HasDerivAt _ _ (Real.sqrt 2 * (0 : ℝ)) by simpa using hMoved).scomp 0 hScale
  change HasDerivAt (fun t => stationScaledOrbit lab (G 0 j) t _)
    (Real.sqrt 2 • ((Real.sqrt 2)⁻¹ • _)) 0 at hScaled
  simpa only [smul_inv_smul₀ (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))] using hScaled

theorem stationPrefixReturned_residual_commutes (S : Sectors x.H)
    (hS : x.F = S.fock c.hbar) (D : Return lab T I G)
    (hF : ∀ B : Op x.H,
      (∀ i ∈ I, (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.q i)))) ∧
        (∀ t : ℝ, Commute B (unitaryOp (w.W (t • T.p i))))) →
      Commute (lab.split.left.pull B) (unitaryOp F))
    (e : lab.equipment.E) (he : ‖e‖ = 1)
    (hG : Shift (fun i => G 0 (i,false)) (fun i => G 0 (i,true)))
    {r : Amp} (hr : Amplitude r) (hOrth : ∀ j, (pairAmp (G 0 j) r).im = 0) (t : ℝ) :
    Commute (unitaryOp (stationOrdinaryLift lab r t)) (unitaryOp (stationPrefixReturned D F)) := by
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
  have hs := hF b hB
  rw [hb] at hs
  have hh := stationPull_commute U hs
  rw [show W = pullOp U.symm V by rfl, stationPull_symm] at hh
  exact hh

end QG.Scalar.Measurements.Stations
