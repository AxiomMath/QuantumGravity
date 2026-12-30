import QG.Scalar.Laboratory.Communication.WorkingSpace.MeterFourier
import QG.Scalar.Laboratory.Controls.LabJointPilots

/-! Each joint Gaussian character is the ordered product of the ten
single-axis lines specified by the meter's coordinate laws. -/

noncomputable section

open MeasureTheory
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Recognition Boson QG.Scalar.Laboratory

set_option autoImplicit false

variable {H : Hilbert}

private theorem meterBoundedChar_list (M : Spectral H Values) (l : List Values) :
    M.bounded (gaussChar l.sum) = (l.map (fun a => M.bounded (gaussChar a))).prod := by
  induction l with
  | nil =>
    simp only [List.sum_nil, gaussZero, List.map_nil, List.prod_nil]
    exact ContinuousLinearMap.ext fun v => boundedOne M v
  | cons a l ih =>
    rw [List.sum_cons, gaussAdd, List.map_cons, List.prod_cons, ← ih]
    exact ContinuousLinearMap.ext fun v => (boundedMul M (gaussBB a) (gaussBB l.sum) v).symm

/-- The character with only one nonzero coefficient uses exactly the
given marginal spectral resolution. -/
theorem meterBoundedChar_axis (M : Spectral H Values) (Q : Fin 10 → Spectrum H)
    (hAxes : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s)
    (i : Fin 10) (a : ℝ) :
    M.bounded (gaussChar (Pi.single i a)) = (Q i).bounded (wave (-a)) := by
  let N := (marginal M (measurable_pi_apply i)).spectral
  have hChar : gaussChar (Pi.single i a) = wave (-a) ∘ (fun y => y i) := by
    funext y
    simp only [gaussChar, wave, Function.comp_apply, Pi.single_apply, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, neg_mul, Complex.ofReal_neg]
    congr 1
    ring
  rw [hChar, ← marginalBounded M (measurable_pi_apply i) (waveBB (-a))]
  change N.bounded (wave (-a)) = _
  apply operatorDiag
  intro v
  have hLaw : N.law v = (Q i).law v := by
    let := N.finite v
    let := (Q i).finite v
    apply finiteMeasureExt
    intro s hs
    rw [N.mass v s hs, (Q i).mass v s hs]
    have h : N.P s = (Q i).P s := hAxes i s hs
    rw [h]
  rw [boundedDiag N (waveBB _), boundedDiag (Q i) (waveBB _), hLaw]

/-- The operator list is in ascending Fin order, with the sign of
each line fixed by the negative-sign Gaussian character. -/
theorem meterBoundedChar_ordered_axes (M : Spectral H Values) (Q : Fin 10 → Spectrum H)
    (hAxes : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s) (a : Values) :
    M.bounded (gaussChar a) = (List.ofFn fun i => (Q i).bounded (wave (-(a i)))).prod := by
  let l := List.ofFn fun i : Fin 10 => Pi.single i (a i)
  have hSum : l.sum = a := by
    dsimp only [l]
    rw [List.sum_ofFn]
    funext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    _ = M.bounded (gaussChar l.sum) := by rw [hSum]
    _ = _ := by
      simpa only [l, List.map_ofFn, Function.comp_def, meterBoundedChar_axis M Q hAxes] using
        meterBoundedChar_list M l

theorem meterBoundedChar_ordered_stone (M : Spectral H Values) (Q : Fin 10 → Spectrum H)
    (hAxes : ∀ i s, MeasurableSet s → M.P {y | y i ∈ s} = (Q i).P s)
    (U : Fin 10 → ℝ → Unitary H H) (hStone : ∀ i, Stone (Q i) (U i)) (a : Values) :
    M.bounded (gaussChar a) = (List.ofFn fun i => unitaryOp (U i (-(a i)))).prod := by
  have hLine (i : Fin 10) : (Q i).bounded (wave (-(a i))) = unitaryOp (U i (-(a i))) :=
    ContinuousLinearMap.ext fun v => ((hStone i).1 _ v).symm
  simp_rw [meterBoundedChar_ordered_axes M Q hAxes, hLine]

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} {L : Pilot ι}

/-- The ordinary meter uses the ten free-field lines in the supplied
joint pilot meters. -/
theorem labOrdinaryMeter_character_ordered (M : LabJointPilotMeters A L)
    (U : Fin 10 → ℝ → Unitary x.H x.H)
    (hStone : ∀ i, Stone (w.freeΦ (A.q (L i))) (U i)) (a : Values) :
    M.ordinary.bounded (gaussChar a) = (List.ofFn fun i => unitaryOp (U i (-(a i)))).prod :=
  meterBoundedChar_ordered_stone M.ordinary (fun i => w.freeΦ (A.q (L i))) M.ordinary_axes U hStone a

/-- The physical meter uses the ten interacting field lines read by
the actual dials. -/
theorem labPhysicalMeter_character_ordered (D : Dials A L)
    (U : Fin 10 → ℝ → Unitary x.H x.H)
    (hStone : ∀ i, Stone (w.Φ (A.q (L i))) (U i)) (a : Values) :
    D.joint.bounded (gaussChar a) = (List.ofFn fun i => unitaryOp (U i (-(a i)))).prod :=
  meterBoundedChar_ordered_stone D.joint (fun i => w.Φ (A.q (L i))) D.read U hStone a

end QG.Scalar.Measurements.Laboratory
