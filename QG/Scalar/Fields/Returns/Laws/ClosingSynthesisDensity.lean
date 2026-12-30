import QG.Scalar.Fields.Operators.MomentumFlights
import QG.Scalar.Fields.Returns.Laws.FiniteClosingForces
import QG.Scalar.Geometry.Dirichlet.StrongBounds
import QG.Scalar.Geometry.Flow.WordNorm

/-! Reduction of canonical return density to instantaneous momentum-force approximation. -/

noncomputable section

namespace QG.Scalar.Fields
open ScalarModel Boson Canonical.BH.RegularFlow
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private theorem zero_weight_valid {v : Amp} (hv : Amplitude v) : X 0 v := by
  suffices xWeight 0 v = v by
    simpa only [X, this] using hv
  funext k
  simp [xWeight, weightedAmp]

private theorem freeFlight_coordinate_norm_le (t : ℝ) (v : Phase) :
    ‖phaseFreeFlight t v‖ ≤ ‖v‖ := by
  have h : ‖phaseFreeFlight t‖ ≤ 1 := mulPhase_opNorm _ _
  exact ((phaseFreeFlight t).le_opNorm v).trans
    (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h (norm_nonneg v))

/-- Instantaneous force approximation in the pure momentum space implies the
exact duration and scalar-impulse density clause of `Canonical.Radiation`.
The hypothesis concerns finite sums of forces of actual annular labels. -/
theorem returnWave_density_of_momentumForces {c : Constants} {x : Realized c}
    (B : Canonical.Background x)
    (hforce : ∀ p : Amp, Amplitude p → realMate p = -p → ∀ η > (0 : ℝ),
      ∃ zs : List Label, (∀ z ∈ zs, Annular (amplitude c.hbar z)) ∧
        (TensorOnly p → ∀ z ∈ zs, ScalarOnly (amplitude c.hbar z)) ∧
        ‖(zs.map (initialClosingForce B)).sum - coordinates 0 p‖ < η)
    {T : ℝ} (hT : 0 < T) {y : Amp} (hy : Amplitude y) {ε : ℝ} (hε : 0 < ε) :
    ∃ d r, Forward d ∧ duration d = T ∧ closing c d ∧ Canonical.ReturnWave B d r ∧
      normAmp (toEnergy c r - y) < ε ∧ (TensorOnly y → scalarList c d) := by
  let C := Real.sqrt (Fintype.card Component)
  have hC : 0 < C := Real.sqrt_pos.2 (by exact_mod_cast Fintype.card_pos)
  let η := ε / (5 * C)
  have hη : 0 < η := by positivity
  let t₁ := T / 3
  let t₂ := 2 * T / 3
  have ht₁ : 0 < t₁ := by dsimp [t₁]; linarith
  have ht₂ : t₁ < t₂ := by dsimp [t₁, t₂]; linarith
  have htT : t₂ ≤ T := by dsimp [t₂]; linarith
  obtain ⟨p, q, hp, hq, hpr, hqr, hTensor, hApprox⟩ :=
    momentumFlights_approx (a := T-t₁) (b := T-t₂) (by linarith) hy hη
  obtain ⟨zs, hzs, hzsScalar, hzApprox⟩ := hforce p hp hpr η hη
  obtain ⟨ws, hws, hwsScalar, hwApprox⟩ := hforce q hq hqr η hη
  obtain ⟨d, r, hd, hF, hClo, hS, hr, hrApprox⟩ :=
    finiteClosingForces_at_two_dates B zs ws hzs hws ht₁ ht₂ htT hη
  let G := phaseFreeFlight (T-t₁)
  let H := phaseFreeFlight (T-t₂)
  let U := (zs.map (initialClosingForce B)).sum
  let V := (ws.map (initialClosingForce B)).sum
  let w := freeFlight (T-t₁) p + freeFlight (T-t₂) q
  have hw := zero_weight_valid (amplitude_add (freeFlight_valid (T-t₁) hp)
    (freeFlight_valid (T-t₂) hq))
  have hx := zero_weight_valid hy
  have hR := hr.2.1 0
  have hCoord := (coordinates_norm_le_xNorm (x_sub hw hx)).trans_lt
    (by rwa [xNorm_zero_eq_normAmp])
  rw [coordinates_sub hw hx, show coordinates 0 w = G (coordinates 0 p) + H (coordinates 0 q) by
    unfold w G H
    rw [coordinates_add (zero_weight_valid (freeFlight_valid _ hp))
      (zero_weight_valid (freeFlight_valid _ hq)), phaseFreeFlight_coordinates _ (zero_weight_valid hp),
      phaseFreeFlight_coordinates _ (zero_weight_valid hq)]] at hCoord
  have hz : ‖G (U - coordinates 0 p)‖ < η := (freeFlight_coordinate_norm_le _ _).trans_lt hzApprox
  have hw' : ‖H (V - coordinates 0 q)‖ < η := (freeFlight_coordinate_norm_le _ _).trans_lt hwApprox
  have heq : coordinates 0 (toEnergy c r) - coordinates 0 y =
      (coordinates 0 (toEnergy c r) - (G U + H V)) + G (U - coordinates 0 p) +
        H (V - coordinates 0 q) + (G (coordinates 0 p) + H (coordinates 0 q) - coordinates 0 y) := by
    rw [map_sub, map_sub]
    abel
  have htotal : ‖coordinates 0 (toEnergy c r) - coordinates 0 y‖ < 4 * η := by
    rw [heq]
    refine (norm_add_le _ _).trans_lt ?_
    have h₁ := norm_add_le (coordinates 0 (toEnergy c r) - (G U + H V)) (G (U - coordinates 0 p))
    have h₂ := norm_add_le ((coordinates 0 (toEnergy c r) - (G U + H V)) + G (U - coordinates 0 p))
      (H (V - coordinates 0 q))
    change ‖coordinates 0 (toEnergy c r) - (G U + H V)‖ < η at hrApprox
    linarith
  have hb := xNorm_le_coordinates (x_sub hR hx)
  rw [xNorm_zero_eq_normAmp, coordinates_sub hR hx] at hb
  refine ⟨d, r, hF, hd, hClo, hr, hb.trans_lt ?_, fun h => hS (hzsScalar (hTensor h).1) (hwsScalar (hTensor h).2)⟩
  change C * ‖coordinates 0 (toEnergy c r) - coordinates 0 y‖ < ε
  refine (mul_lt_mul_of_pos_left htotal hC).trans ?_
  dsimp [η]
  calc
    C * (4 * (ε / (5 * C))) = 4 * ε / 5 := by field_simp
    _ < ε := by linarith

end QG.Scalar.Fields
