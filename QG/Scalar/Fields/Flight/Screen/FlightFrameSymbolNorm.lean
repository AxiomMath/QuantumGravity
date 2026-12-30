import QG.Scalar.Fields.Flight.Screen.FlightFrameEnvelopePrice
import QG.Scalar.Fields.Flight.Screen.FlightFrameSymbol

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open scoped SchwartzMap

local notation "Phase" => Space3 × Space3

open private grazingSymbol_weightedConstant grazingSymbol_weighted_deriv
  from QG.Scalar.Measurements.Survey.Launches.PilotGrazingSymbolBound

theorem flight_frame_symbol_norm (n k : ℕ) {c : ℝ} (hc : 0 < c)
    (order : ℕ → ℕ) (T : ℕ → ℝ) (hT : ∀ i, 0 ≤ T i)
    (S : ℕ × ℕ → ℝ) (hS : ∀ j, 0 ≤ S j) :
    ∃ R ≥ (1:ℝ), ∀ {l : ℝ}, 1 ≤ l → ∀ {y p : Space3} {m A : amplitudeSpace}
      {D : Phase → ℂ} {G : Component → Component → Phase → ℂ},
    PilotGrazingSymbolBounds l c k 2 order T D →
    (∀ a b, PilotGrazingSymbolBounds l c k 0 order T (G a b)) →
    FlightFrameSymbol n S l y p D G m A → ‖m‖ ≤ R ∧ ‖A‖ ≤ R*l^2 := by
  obtain ⟨J, hJ, hEnvelope⟩ := flight_frame_envelope_price k hc order T hT S hS
  obtain ⟨C, hC, hL2⟩ := pilotGrazingSeries_L2
  let B := max J (grazingSymbol_weightedConstant S 3 0)
  have hB : 0 ≤ B := (zero_le_one.trans hJ).trans (le_max_left _ _)
  let N : ℝ := (n : ℝ) + 1
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let P := Real.sqrt (Fintype.card Component)
  have hP : ‖flightFrameProject‖ ≤ P := flight_grazing_project.choose_spec.1
  have hP₀ : 0 ≤ P := Real.sqrt_nonneg _
  let R := max 1 (P * (C * (N * B)))
  have hR : P * (C * (N * B)) ≤ R := le_max_right _ _
  refine ⟨R, le_max_left _ _, ?_⟩
  intro l hl y p m A D G hD hG hSymbol
  obtain ⟨Z, q, g, u, w, _, hg, hu, hw, hm, hA⟩ := hSymbol
  have hl₀ : 0 < l := zero_lt_one.trans_le hl
  let density := l * Real.sqrt l
  have hDensity : 0 ≤ density := mul_nonneg hl₀.le (Real.sqrt_nonneg _)
  let ε : ℂ := ((l⁻¹ : ℝ) : ℂ)
  have hε : ‖ε‖ ≤ 1 := by
    dsimp only [ε]
    rw [Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hl₀.le)]
    exact inv_le_one_of_one_le₀ hl
  let X (z : Space3) := l • (z - y)
  let phase (z : Space3) := (density : ℂ) * grazingCarrierPhase (l ^ 2 • p) (z - y)
  have hPhase (z : Space3) : ‖phase z‖ = density := by
    dsimp only [phase]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hDensity, grazingCarrierPhase,
      Complex.norm_exp_I_mul_ofReal, mul_one]
  let series (v : ℕ → Space3 → ℂ) (z : Space3) :=
    phase z * ∑ i ∈ Finset.range (n + 1), ε ^ i * v i (X z)
  have hRow {b : ℝ} (hb : 0 ≤ b) (row : Component → Lp ℂ 2 (volume : Measure Space3))
      (v : ℕ → Component → Space3 → ℂ)
      (hRep : ∀ a, ⇑(row a) =ᵐ[volume] series (fun i => v i a))
      (hWeight : ∀ i ≤ n, ∀ a x, (1 + ‖x‖) ^ 3 * ‖v i a x‖ ≤ b) :
      ‖row‖ ≤ C * (N * b) := by
    have hNb := mul_nonneg hN hb
    apply (pi_norm_le_iff_of_nonneg (mul_nonneg (zero_le_one.trans hC) hNb)).mpr
    intro a
    let f := series (fun i => v i a)
    have hf : AEStronglyMeasurable f volume := (Lp.aestronglyMeasurable (row a)).congr (hRep a)
    have hBound (z : Space3) : (1 + ‖X z‖) ^ 3 * ‖f z‖ ≤ density * (N * b) := by
      change (1 + ‖X z‖) ^ 3 *
        ‖phase z * ∑ i ∈ Finset.range (n + 1), ε ^ i * v i a (X z)‖ ≤ density * (N * b)
      rw [norm_mul, hPhase, mul_left_comm _ density]
      apply mul_le_mul_of_nonneg_left _ hDensity
      let weight := (1 + ‖X z‖) ^ 3
      have hweight : 0 ≤ weight := by dsimp only [weight]; positivity
      calc
        _ ≤ weight * ∑ i ∈ Finset.range (n + 1), ‖v i a (X z)‖ := by
          apply mul_le_mul_of_nonneg_left _ hweight
          refine norm_sum_le_of_le _ (fun i _ => ?_)
          rw [norm_mul, norm_pow]
          exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hε)
        _ = ∑ i ∈ Finset.range (n + 1), weight * ‖v i a (X z)‖ := Finset.mul_sum _ _ _
        _ ≤ ∑ _i ∈ Finset.range (n + 1), b := Finset.sum_le_sum (fun i hi =>
          hWeight i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a (X z))
        _ = N * b := by simp [N]
    obtain ⟨h, hBoundLp⟩ := hL2 hl₀ hNb y f hf hBound
    have he : row a = h.toLp f := Lp.ext ((hRep a).trans h.coeFn_toLp.symm)
    rw [he]
    exact hBoundLp
  have huRep (a : Component) :
      ⇑(u a) =ᵐ[volume] series (fun i x => g i a x) := by
    apply (hu a).trans (Eventually.of_forall fun z => ?_)
    rw [pilotGrazingSeries]
    change _ = phase z * ∑ i ∈ Finset.range (n + 1), ε ^ i * g i a (X z)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [(hg i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) a).1]
    change ε ^ i * (phase z * _) = phase z * (ε ^ i * _)
    rw [mul_left_comm]
  have huNorm : ‖u‖ ≤ C * (N * B) := by
    refine hRow hB u (fun i a x => g i a x) huRep (fun i hi a x => ?_)
    have h := grazingSymbol_weighted_deriv S hS (δ := 1) zero_le_one (g i a)
      (fun j => by simpa only [mul_one] using (hg i hi a).2 j) 3 0 x
    rw [norm_iteratedFDeriv_zero, mul_one] at h
    exact h.trans (le_max_right _ _)
  have hwNorm : ‖w‖ ≤ C * (N * (B * l ^ 2)) := by
    refine hRow (mul_nonneg hB (sq_nonneg l)) w
      (fun i a => pilotGrazingEnvelopeAction l D G (g i) a) hw (fun i hi a x => ?_)
    exact (hEnvelope hl (g i) (fun a j => (hg i hi a).2 j) hD hG a x).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg l))
  rw [hm, hA]
  constructor
  · exact (flightFrameProject.le_opNorm u).trans
      ((mul_le_mul hP huNorm (norm_nonneg _) hP₀).trans hR)
  · calc
      _ ≤ ‖flightFrameProject‖ * ‖w‖ := flightFrameProject.le_opNorm w
      _ ≤ P * (C * (N * (B * l ^ 2))) := mul_le_mul hP hwNorm (norm_nonneg _) hP₀
      _ = (P * (C * (N * B))) * l ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hR (sq_nonneg l)

end QG.Scalar.Fields
