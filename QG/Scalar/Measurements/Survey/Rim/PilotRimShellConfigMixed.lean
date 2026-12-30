import QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfiguration
import QG.Scalar.Geometry.Dirichlet.PerturbJet
import QG.Scalar.Geometry.Dirichlet.FlatTransverse
import QG.Scalar.Geometry.Dirichlet.TensorMomentum

/-! Cancellation of the two differentiated directions in the configuration and auxiliary block. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry
open Matrix

open private addTrace connBulk_addTrace derivativeSquare derivativeCross from QG.Geometry.Hamiltonian.FlatBulk
open private connectionFlux_flat from QG.Scalar.Geometry.Dirichlet.FlatTransverse
open private connection_scaled from QG.Scalar.Measurements.Survey.Rim.PilotRimShellConfiguration
open private connFlux_scaled from QG.Scalar.Geometry.Dirichlet.InverseDensity
open private quadraticRate from QG.Scalar.Geometry.Dirichlet.TensorMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private def flatConnection (A : Axis → Axis → Axis → ℝ) (a i j : Axis) : ℝ :=
  (A i a j + A j a i - A a i j) / 2

private theorem flatConnection_lin (A B : Axis → Axis → Axis → ℝ) :
    flatConnection (A+B) = flatConnection A + flatConnection B := by
  funext a i j
  simp only [flatConnection, Pi.add_apply]
  ring

private theorem flatConnection_rates (D : DensityRates) :
    connectionOfRates (1 : Mat3) D = flatConnection D.metricGrad := by
  funext a i j
  simp [connectionOfRates, Matrix.one_apply, flatConnection]

private theorem flux_add (C : Mat3) (G J : Axis → Axis → Axis → ℝ) (i : Axis) :
    connFlux C (G+J) i = connFlux C G i + connFlux C J i := by
  simp only [connFlux, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private theorem flux_scale (r : ℝ) (G : Axis → Axis → Axis → ℝ) (i : Axis) :
    connFlux (r • (1 : Mat3)) G i = r * connFlux 1 G i := by
  simp only [connFlux, Matrix.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum, mul_sub]

private theorem flux_one_tt (A : Axis → Axis → Axis → ℝ)
    (hs : ∀ i j k, A i j k = A i k j) (ht : ∀ i, (∑ j, A i j j) = 0)
    (hd : ∀ i, (∑ j, A j j i) = 0) (i : Axis) :
    connFlux 1 (flatConnection A) i = 0 := by
  have h₁ (j : Axis) : flatConnection A i j j = A j j i - A i j j / 2 := by
    rw [flatConnection, hs j i j]
    ring
  have h₂ (j : Axis) : flatConnection A j j i = A i j j / 2 := by
    rw [flatConnection]
    ring
  have hsym (a j k : Axis) : flatConnection A a j k = flatConnection A a k j := by
    rw [flatConnection,flatConnection,hs a k j]
    ring
  rw [connectionFlux_flat _ hsym]
  simp only [h₁,h₂,Finset.sum_sub_distrib, ← Finset.sum_div, hd, ht, zero_div, sub_zero]

/-- On a conformal slice with vanishing shift, the rate/rate part of the
configuration–auxiliary mixed density vanishes for every TT field.
The metric trace derivative and the lapse derivative cancel pointwise. -/
theorem rimShell_configurationMixedRates (c : Constants) (q : TT) (x : Space3)
    (H : DensityValues) {ψ : ℝ} (hψ : 0 < ψ) (hH : H.metric = ψ^4 • (1 : Mat3))
    (hShift : H.shift = 0) (j : AuxiliaryJetSpace) :
    let D : DensityRates := ⟨fun k i j => c.kappa * partialD (q.val i j) k x,0,0,0,0,0⟩
    let E := ratesOfJet j
    densityRatePair c H D E + densityRatePair c H E D = 0 := by
  intro D E
  let A := D.metricGrad
  let u := fun k : Axis => j (.inr ((false,none),k))
  let B := E.metricGrad
  have hs₀ (i j k : Axis) : (partialD (q.val j k) i x) = partialD (q.val k j) i x := by
    rw [(tt_spec q).1 j k]
  have hs (i j k : Axis) : A i j k = A i k j :=
    congrArg (c.kappa * ·) (hs₀ i j k)
  have ht (i : Axis) : (∑ j, A i j j) = 0 := by
    change (∑ j, c.kappa * partialD (q.val j j) i x) = 0
    rw [← Finset.mul_sum, ← partialD_sum _ (f := fun j y => q.val j j y)
      (fun j _ => SchwartzMap.differentiableAt _),
      show (fun y => ∑ j, q.val j j y) = (fun _ => 0) from funext (tt_spec q).2.1]
    simp [partialD]
  have hd (i : Axis) : (∑ j, A j j i) = 0 := by
    change (∑ j, c.kappa * partialD (q.val j i) j x) = 0
    rw [← Finset.mul_sum, (tt_spec q).2.2 i x, mul_zero]
  have hb : B = addTrace 0 A u := by
    funext i j k
    simp [B,E,ratesOfJet,addTrace,u]
  have hab : A+B = addTrace 1 A u := by
    funext i j k
    simp [hb,addTrace]
  have ha : A = addTrace 1 A 0 := by
    funext i j k
    simp [addTrace]
  have hAdd : connBulk 1 (flatConnection (A+B)) =
      connBulk 1 (flatConnection A) + connBulk 1 (flatConnection B) := by
    have hBulk (t : ℝ) (v : Axis → ℝ) :
        connBulk 1 (flatConnection (addTrace t A v)) =
          -(t^2 / 4) * derivativeSquare A + (t^2 / 2) * derivativeCross A +
            (∑ i, (v i)^2) / 2 :=
      connBulk_addTrace t A v hs ht hd
    calc
      _ = connBulk 1 (flatConnection (addTrace 1 A u)) := by rw [hab]
      _ = connBulk 1 (flatConnection (addTrace 1 A 0)) +
          connBulk 1 (flatConnection (addTrace 0 A u)) := by simp [hBulk]
      _ = _ := congrArg₂ (· + ·) (congrArg (connBulk 1 ∘ flatConnection) ha.symm)
        (congrArg (connBulk 1 ∘ flatConnection) hb.symm)
  have hi : H.metric⁻¹ = (ψ^4)⁻¹ • (1 : Mat3) := by
    apply Matrix.inv_eq_left_inv
    rw [hH, smul_mul_smul_comm, inv_mul_cancel₀ (pow_ne_zero 4 hψ.ne'), mul_one, one_smul]
  let C := Real.sqrt H.metric.det • H.metric⁻¹
  let s := (ψ^4)⁻¹
  let m := Real.sqrt H.metric.det * s
  have hc : C = m • (1 : Mat3) := by
    change Real.sqrt H.metric.det • H.metric⁻¹ = _
    rw [hi,smul_smul]
  have hg (F : DensityRates) :
      connectionOfRates H.metric⁻¹ F = fun a i j => s * flatConnection F.metricGrad a i j := by
    funext a i j
    rw [hi, ← flatConnection_rates F]
    simp only [connectionOfRates, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, s]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  let P := fun F => connBulk C (connectionOfRates H.metric⁻¹ F)
  let V := fun F i => connFlux C (connectionOfRates H.metric⁻¹ F) i
  have hPS (F : DensityRates) : P F = m*s^2 * connBulk 1 (flatConnection F.metricGrad) := by
    simp only [P,hc,hg,connection_scaled]
  have hVS (F : DensityRates) (i : Axis) :
      V F i = m*s * connFlux 1 (flatConnection F.metricGrad) i := by
    rw [show V F i = connFlux C (connectionOfRates H.metric⁻¹ F) i from rfl,
      hc,hg,flux_scale,connFlux_scaled]
    simp only [m]
    ring
  have hgrad : (D.shiftBy E 1).metricGrad = A+B := by
    funext k i j
    simp only [DensityRates.shiftBy,one_mul,Pi.add_apply,A,B]
  have hP : P (D.shiftBy E 1) = P D + P E := by
    simp only [hPS,hgrad,hAdd,mul_add]
    rfl
  have hV (i : Axis) : V (D.shiftBy E 1) i = V E i := by
    rw [hVS,hVS,hgrad]
    rw [flatConnection_lin,flux_add,flux_one_tt A hs ht hd,zero_add]
  have hShift₁ (F F' : DensityRates) (he : F.shiftGrad = F'.shiftGrad) :
      metricLieOfRates H F = metricLieOfRates H F' := by
    simp only [metricLieOfRates,hShift,Pi.zero_apply,zero_mul,zero_add,he]
  have hDiag : densityRatePair c H (D.shiftBy E 1) (D.shiftBy E 1) =
      densityRatePair c H D D + densityRatePair c H E E := by
    have hConn (F : DensityRates) :
        connectionPair (Real.sqrt H.metric.det • H.metric⁻¹)
          (connectionOfRates H.metric⁻¹ F) (connectionOfRates H.metric⁻¹ F) = P F := rfl
    have hFlux (F : DensityRates) (i : Axis) :
        connFlux (Real.sqrt H.metric.det • H.metric⁻¹)
          (connectionOfRates H.metric⁻¹ F) i = V F i := rfl
    have hMom : (D.shiftBy E 1).momentum = E.momentum := by
      simp [D,DensityRates.shiftBy]
    have hLapse : (D.shiftBy E 1).lapseGrad = E.lapseGrad := by
      simp [D,DensityRates.shiftBy]
    have hLie : metricLieOfRates H (D.shiftBy E 1) = metricLieOfRates H E :=
      hShift₁ _ _ (by simp [D,DensityRates.shiftBy])
    simp only [densityRatePair,hConn,hFlux,hP,hV,hMom,hLapse,hLie,hShift,Pi.zero_apply,
      zero_mul,Finset.sum_const_zero,add_zero]
    simp [D,E,ratesOfJet,DensityRates.shiftBy,dot3,add_div]
    ring
  have hp := quadraticRate c H D E 1
  rw [hDiag] at hp
  linarith


end QG.Scalar.Geometry.Dirichlet
