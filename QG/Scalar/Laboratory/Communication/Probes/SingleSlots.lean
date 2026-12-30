import QG.Scalar.Laboratory.Communication.Probes.PolarSlots
import QG.Scalar.Laboratory.Communication.Probes.ShearMode
import QG.Scalar.Laboratory.Communication.Probes.SingleFlight

/-! The second leg can be taken at the identity reflection. The
ordinary spatial axis has only a scalar amplitude, so its phase
there is i. The leading contraction coefficient is applied in
PlanePrices.normal. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

open ProbeTerm
open private phasedPlane from QG.Boson.Removal.Pair

variable {c : Constants} {K : Shell 3 → Spins 3 → ℂ} {R : Smoothing}

private theorem axis_phase (c : Constants) (u : Test) (j : Axis) (k : Space3) (a : Component) :
    let d := amplitude c.hbar (labSplitAxes c 1 u j.succ)
    legPhase false a * d k a = Complex.I * d k a := by
  cases a with
  | inl a => simp [labSplitAxes_amplitude, labSplitY]
  | inr a => cases a; simp [sc, legPhase]

private theorem scalar_phase (a b v d : ℂ) :
    3 * a * (b * v) * d = -3 * Complex.I * (a * b * (Complex.I * d) * v) := by
  linear_combination 3 * a * b * v * d * Complex.I_sq

private theorem single_slot (c : Constants) (K : Shell 3 → Spins 3 → ℂ)
    (R : Smoothing) (j : Axis) (s : Spins 3) (e : Bool) (n : ℕ)
    (p : ℝ × Space3) (f g : Amp) :
    let d := amplitude c.hbar (labSplitAxes c 1 (labSplitBump R n p.2) j.succ)
    let L := shearPlane c K R n p.2 s
    let F := slot e (freeFlight p.1 f) (freeFlight p.1 g)
    (∫ q, realPlane L q * F q.1 (s 1) * d q.2 (s 2)) =
      (-3 * Complex.I) * singleFlight c K R j s e n p f g := by
  intro d L F
  let W (q : MomentumPair) := realPlane L q * F q.1 (s 1) * d q.2 (s 2)
  change (∫ q, W q) = _
  rw [← (reflectPair_preserving e false).integral_comp' W, singleFlight, labSplitSingleFlight,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(reflectPair_preserving e false).quasiMeasurePreserving.ae
    (shearPlane_real c K R n p.2 s)] with q hq
  change realPlane L (reflectPair e false q) =
    3 * realPlane (labSplitWickProfile c K 1 0 s (transform (labSplitBump R n p.2)))
      (reflectPair e false q) at hq
  change realPlane L (reflectPair e false q) * F (reflectLeg e q.1) (s 1) * d q.2 (s 2) = _
  rw [hq]
  have hD : legPhase false (s 2) * d q.2 (s 2) = Complex.I * d q.2 (s 2) :=
    axis_phase c _ j _ _
  simp only [F, slot, labSplitWickMode, phasedPlane, labSplitLegConj, incident, Bool.not_false,
    ite_true]
  rw [reflectLeg_involutive, mul_assoc _ (legPhase false (s 2)), hD]
  exact scalar_phase _ _ _ _

theorem planeSingle_price {H : Hilbert} (S : Sectors H) {cut : ShearCut}
    {C : ℝ} (hC : 0 < C) (hK : ∀ s, Measurable fun k => K k s)
    (hlog : ∀ k s i, ‖K k s‖ * Real.sqrt ‖k 0‖ ≤ C * Real.log (2 + 2 / ‖k i‖))
    (hzero : ∀ k s, cut.weight k = 0 → K k s = 0)
    (hL : ∀ n r s, MemLp (shearPlane c K R n r s) 2 volume) (j : Axis) :
    SymbolPrice c S R (planeSingle c R j (shearPlane c K R)) := by
  let A (s : Spins 3) (e : Bool) :=
    (legCoefficient e * (-3 * Complex.I)) • singleFlight c K R j s e
  have hA (s : Spins 3) (e : Bool) : SymbolPrice c S R (A s e) :=
    (singleFlight_price S hC hK hlog hzero R j s e).smul _
  refine (SymbolPrice.sum Finset.univ (fun s => ∑ e, A s e)
    (fun s _ => SymbolPrice.sum Finset.univ (A s) (fun e _ => hA s e))).congr ?_
  intro n f g hf hg
  filter_upwards with p
  let d := amplitude c.hbar (labSplitAxes c 1 (labSplitBump R n p.2) j.succ)
  have hd : Amplitude d := amplitude_valid c.quantum _
  simp only [planeSingle, planes, Finset.sum_apply, A, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [openLeg, polar_left (hL n p.2 s) (freeFlight_valid p.1 hf) (freeFlight_valid p.1 hg)
    (s 1) (hd.1 (s 2))]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [single_slot, mul_assoc]

end QG.Scalar.Measurements.Laboratory
