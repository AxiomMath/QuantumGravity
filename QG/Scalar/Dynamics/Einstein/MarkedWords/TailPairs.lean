import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperReturns
import QG.Scalar.Dynamics.Einstein.Fluctuations.OrdinaryPairs
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
import QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice

/-! Separate off the laboratory energies below L^δ before invoking the two retained types
in `sp:II:letters`. -/

noncomputable section
open MeasureTheory Set

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_projection_contract response_projection_supported
  from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand
open private response_projection_complement from QG.Scalar.Fields.Probes.Moments.ResponseWaitTransport
open private positivePower_of_upper_support from QG.Scalar.Fields.Returns.Sharp.SharpReturnIncidentGraphPrice
open private graph_add from QG.Scalar.Scattering.Radial.RadialTranslateComposition

set_option autoImplicit false
set_option maxHeartbeats 1000000

variable {c : Constants} {x : Realized c} {w : Field x}
    {u v : x.H.E} {P Q M : ℝ} {letters : List (ResponseLetter x)}

private theorem insertion_add (h : ResponseWordInsertionBound w u P letters)
    (h' : ResponseWordInsertionBound w v Q letters) (hM : P + Q ≤ M) :
    ResponseWordInsertionBound w (u+v) M letters := by
  induction letters with
  | nil => trivial
  | cons i tail ih =>
    refine ⟨?_, ih h.2 h'.2⟩
    cases i with
    | inl _ => trivial
    | inr g =>
      obtain ⟨z,hz,hn⟩ := h.1
      obtain ⟨z',hz',hn'⟩ := h'.1
      refine ⟨z+z',?_, (norm_add_le _ _).trans ((add_le_add hn hn').trans hM)⟩
      rw [map_add]
      exact graph_add hz hz'

private theorem pair_add (h : ResponsePairPrice w u P letters)
    (h' : ResponsePairPrice w v Q letters) (hM : P + Q ≤ M) :
    ResponsePairPrice w (u+v) M letters := by
  intro front rear g hSplit
  obtain ⟨z,y,hz,hy,hn,hi⟩ := h front rear g hSplit
  obtain ⟨z',y',hz',hy',hn',hi'⟩ := h' front rear g hSplit
  refine ⟨z+z',y+y',?_,graph_add hy hy',
    (norm_add_le _ _).trans ((add_le_add hn hn').trans hM),insertion_add hi hi' hM⟩
  rw [map_add]
  exact graph_add hz hz'

private theorem finite_bands_projection (hv : v ∈ responseFiniteBands x.F.energy)
    {I : Set ℝ} (hI : MeasurableSet I) :
    x.F.energy.P I v ∈ responseFiniteBands x.F.energy := by
  obtain ⟨n,hn⟩ := hv
  let E := x.F.energy
  have he : E.P (band freq n) * E.P I = E.P I * E.P (band freq n) := by
    rw [← E.inter _ _ (bandMeas freqMeas n) hI, ← E.inter _ _ hI (bandMeas freqMeas n),
      inter_comm]
  refine ⟨n,?_⟩
  exact (DFunLike.congr_fun he v).trans (congrArg (E.P I) hn)

private theorem floor_power (m : ℕ) {δ L : ℝ} (hL : 1 ≤ L)
    (hd : 0 < δ) (hδ : δ * (m : ℝ) ≤ 1/15) :
    L^(3:ℝ) * (1+L^δ)^(m:ℝ) ≤ 2^m * L^(46/15:ℝ) := by
  have hLp := zero_lt_one.trans_le hL
  have hR := Real.one_le_rpow hL hd.le
  calc
    _ ≤ L^(3:ℝ) * (2 * L^δ)^(m:ℝ) := by
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (by positivity) (by linarith only [hR]) (Nat.cast_nonneg m))
        (Real.rpow_nonneg hLp.le _)
    _ = 2^m * L^(3 + δ * m) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (Real.rpow_nonneg hLp.le _),
        ← Real.rpow_mul hLp.le, Real.rpow_natCast, Real.rpow_add hLp]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hL (by linarith only [hδ])) (by positivity)

/-- The slack between 3 and 46/15 absorbs any fixed-order physical
price on one slowly growing laboratory interval. Only the rest of
the finite bands require the sharp returns. -/
theorem response_core_pairs_of_tail (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : FactorBounds f)
    (s : TestsAtMarks) (hs : FixedList s)
    (hTail : ∀ δ > (0 : ℝ), ResponseTailPairs w s δ) : ResponseCorePairs w s := by
  obtain ⟨m,C,hC,hOrd⟩ := response_ordinary_pairs w a S B hx hF h hFactors s hs
  let δ := (1/15:ℝ) / ((m:ℝ)+1)
  have hd : 0 < δ := by dsimp [δ]; positivity
  have hδ : δ * (m:ℝ) ≤ 1/15 := by
    have he : δ * ((m:ℝ)+1) = 1/15 := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hd.le).trans_eq he
  obtain ⟨D,hD,hSharp⟩ := hTail δ hd
  refine ⟨C * 2^m + D, by positivity,?_⟩
  intro L hL v hv y hy
  let E := x.F.energy
  let R := L^δ
  let u := E.P (Iic R) v
  let z := E.P (Ioi R) v
  have hSplit : u + z = v := by
    simpa only [compl_Iic] using response_projection_complement (x := x) (Iic R) measurableSet_Iic v
  have hE := (freeOrbit x.F c.quantum).positive
  have hCap : ∀ᵐ r ∂E.law u, r ≤ R := response_projection_supported E measurableSet_Iic v
  have hR : 0 ≤ R := Real.rpow_nonneg (zero_le_one.trans hL) _
  obtain ⟨p,hp,hpN⟩ := positivePower_of_upper_support E hE (Nat.cast_nonneg m) hR hCap
  have hSupport : ∀ᵐ r ∂E.law z, L^δ ≤ r :=
    (response_projection_supported E (measurableSet_Ioi (a := R)) v).mono
      fun _ hr => (mem_Ioi.mp hr).le
  have hz := projectionGraph (measurableSet_Ioi (a := R)) (powerMeas (46/15)) hy
  have h1 := hOrd L hL u p hp
  have h2 := hSharp L hL z (finite_bands_projection hv measurableSet_Ioi) hSupport _ hz
  have hLow : ‖u‖ ≤ ‖y‖ := (response_projection_contract E measurableSet_Iic v).trans
    (powerExpansive hE (by norm_num) hy)
  have hHigh := response_projection_contract E (measurableSet_Ioi (a := R)) y
  have hL₀ := zero_le_one.trans hL
  rw [← hSplit]
  refine pair_add h1 h2 ?_
  rw [add_mul,add_mul]
  refine add_le_add ?_ (mul_le_mul_of_nonneg_left hHigh (by positivity))
  calc
    _ ≤ C * L^(3:ℝ) * ((1+R)^(m:ℝ) * ‖y‖) :=
      mul_le_mul_of_nonneg_left
        (hpN.trans (mul_le_mul_of_nonneg_left hLow (by positivity))) (by positivity)
    _ = C * (L^(3:ℝ) * (1+R)^(m:ℝ)) * ‖y‖ := by ring
    _ ≤ C * (2^m * L^(46/15:ℝ)) * ‖y‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (floor_power m hL hd hδ) hC) (norm_nonneg _)
    _ = _ := by ring

end QG.Scalar.Fields
