import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionOutsideBounds
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationPositionRowChart
import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationColumnAgreement

/-! Match the outside Fourier profiles to the original raw Fock row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Removal Recognition
open private countOneMode from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical

private theorem sectorFamily_cast (F : ∀ n, Sector n) {n m : ℕ} (h : n = m)
    (p : Shell m) (d : Spins m) :
    F n (p ∘ Fin.cast h) (d ∘ Fin.cast h) = F m p d := by
  subst m
  rfl

theorem responseCalibration_raw_joinOuter {H : Hilbert} (S : Sectors H)
    (n m : ℕ) (v : H.E) (u : Modes n) (w : Modes m)
    (q : ResponseCalibrationOutsideMode) :
    raw (S.wave (1+n+m) v) (responseCalibrationJoinOuter n (q,u)) w =
      (Real.sqrt (((n+m).factorial : ℝ) / m.factorial) : ℂ) *
        raw (S.wave (1+(n+m)) v) ((fun _ => q.1),q.2) (Removal.join u w) := by
  let f (k : ℕ) := S.wave k v
  have hj : responseCalibrationJoinOuter n (q,u) = Removal.join ((fun _ => q.1),q.2) u := by
    unfold responseCalibrationJoinOuter
    rw [MeasurableEquiv.trans_apply, joinEquiv_apply]
    rfl
  rw [hj]
  simp only [raw, Removal.join, Fin.append_assoc]
  change _ * f _ (Fin.append (fun _ : Fin 1 => q.1) (Fin.append u.1 w.1) ∘ _)
      (Fin.append q.2 (Fin.append u.2 w.2) ∘ _) = _ * (_ * f _ _ _)
  rw [sectorFamily_cast f (Nat.add_assoc 1 n m)]
  have hfactor :
      Real.sqrt (((1+n+m).factorial : ℝ) / m.factorial) =
        Real.sqrt (((n+m).factorial : ℝ) / m.factorial) *
          Real.sqrt (((1+(n+m)).factorial : ℝ) / (n+m).factorial) := by
    rw [← Real.sqrt_mul (by positivity), Nat.add_assoc 1 n m]
    congr 1
    field_simp
  rw [hfactor, Complex.ofReal_mul, mul_assoc]

variable {H : Hilbert} (S : Sectors H) (c : Constants) (r a : ℝ) (B : Set Space3)

def responseCalibrationPositionOutsideProfile (n m : ℕ) (mark : Option Bool)
    (v : H.E) (d : Spins 1) (z : (Modes n × Modes m) × Space3) : ℂ :=
  ∫ q, responseCalibrationOutsideColumn c r a B mark z.2 q *
    raw (S.wave (1+n+m) v) (responseCalibrationJoinOuter n ((q,d),z.1.1)) z.1.2

theorem responseCalibration_positionOutsideProfile_eq (n m : ℕ) (mark : Option Bool)
    (v : H.E) (d : Spins 1) (z : (Modes n × Modes m) × Space3) :
    responseCalibrationPositionOutsideProfile S c r a B n m mark v d z =
    (Real.sqrt (((n+m).factorial : ℝ) / m.factorial) : ℂ) *
      responseCalibrationOutsideMarkedCartesian c a r B mark (S.wave (1+(n+m)) v) d
        (Removal.join z.1.1 z.1.2,z.2) := by
  unfold responseCalibrationPositionOutsideProfile
  rw [← responseCalibration_outsideColumn_integral, ← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun q => ?_
  dsimp only
  rw [responseCalibration_raw_joinOuter]
  ring

theorem responseCalibration_positionOutsideProfile_bound {B' : Set Space3} (hB : MeasurableSet B')
    (ha : 0 < a) (hr : 0 ≤ r) (n m : ℕ) (mark : Option Bool) (v : H.E) :
    let P := responseCalibrationPositionOutsideProfile S c r a B' n m mark v
    let ν := (((dm n).prod (dm m)).prod (volume : Measure Space3))
    (∀ d, MemLp (P d) 2 ν) ∧
    (∑ d : Spins 1, ∫ z, ‖P d z‖^2 ∂ν) ≤
      (((n+m).factorial : ℝ) / m.factorial) *
      (responseCalibrationMarkCost c a mark)^2 *
        ((2 * c.hbar * (min 1 a⁻¹ * a) / r^2) * (1+(n+m) : ℕ) * (sectorInner
          (S.wave (1+(n+m)) v) (S.wave (1+(n+m)) v)).re) := by
  intro P ν
  let T (d : Spins 1) := responseCalibrationOutsideMarkedCartesian c a r B' mark
    (S.wave (1+(n+m)) v) d
  let J := (joinEquiv n m).prodCongr (MeasurableEquiv.refl Space3)
  have hJoin : MeasurePreserving (joinEquiv n m) ((dm n).prod (dm m)) (dm (n+m)) := by
    have he : (joinEquiv n m : Modes n × Modes m → Modes (n+m)) = Function.uncurry (@join n m) :=
      funext joinEquiv_apply
    exact he.symm ▸ join_preserving n m
  have hJ : MeasurePreserving J ν ((dm (n+m)).prod volume) := hJoin.prod (MeasurePreserving.id _)
  have hP (d : Spins 1) (z : (Modes n × Modes m) × Space3) :
      P d z = (Real.sqrt (((n+m).factorial : ℝ) / m.factorial) : ℂ) * T d (J z) := by
    dsimp only [P]
    rw [responseCalibration_positionOutsideProfile_eq]
    change _ = _ * responseCalibrationOutsideMarkedCartesian c a r B' mark
      (S.wave (1+(n+m)) v) d (joinEquiv n m z.1,z.2)
    rw [joinEquiv_apply]
  have h := responseCalibration_outsideMarkedCartesian_sector_bound c ha hr hB mark (S.valid (1+(n+m)) v)
  refine ⟨fun d => ?_, ?_⟩
  · have he : P d = fun z => (Real.sqrt (((n+m).factorial : ℝ) / m.factorial) : ℂ) * T d (J z) :=
      funext (hP d)
    rw [he]
    exact ((h.1 d).comp_measurePreserving hJ).const_mul _
  · have he (d : Spins 1) :
        (∫ z, ‖P d z‖^2 ∂ν) = (((n+m).factorial : ℝ) / m.factorial) *
          ∫ z, ‖T d z‖^2 ∂(dm (n+m)).prod volume := by
      simp_rw [hP, norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (by positivity : 0 ≤ ((n+m).factorial : ℝ) / m.factorial)]
      rw [integral_const_mul, hJ.integral_comp' (fun z => ‖T d z‖^2)]
    simp_rw [he]
    rw [← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.2 (by positivity)

end QG.Scalar.Fields
