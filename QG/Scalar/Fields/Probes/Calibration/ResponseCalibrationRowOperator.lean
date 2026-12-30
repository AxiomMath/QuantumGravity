import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationRowEnergy

/-! Bounded realization and exact signed commutator of a Cartesian position row. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Removal Recognition

private theorem row_modes_out (k l m : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun p : ResponseCalibrationRowModes k l m => (p.1.1,p.2))
      (responseCalibrationRowMeasure k l m) ((dm (1+l)).prod (dm m)) := by
  let _ : SFinite (dm (1+l)) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite (dm (1+k)) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite (dm m) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite ((dm (1+l)).prod (dm (1+k))) := Measure.prod.instSFinite
  exact MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.quasiMeasurePreserving_fst (μ := dm (1+l)) (ν := dm (1+k)))
    (MeasurePreserving.id (dm m)).quasiMeasurePreserving

private theorem row_modes_in (k l m : ℕ) :
    Measure.QuasiMeasurePreserving
      (fun p : ResponseCalibrationRowModes k l m => (p.1.2,p.2))
      (responseCalibrationRowMeasure k l m) ((dm (1+k)).prod (dm m)) := by
  let _ : SFinite (dm (1+l)) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite (dm (1+k)) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite (dm m) := @instSFiniteOfSigmaFinite _ _ _ (instSigmaFiniteModesDm _)
  let _ : SFinite ((dm (1+l)).prod (dm (1+k))) := Measure.prod.instSFinite
  exact MeasureTheory.QuasiMeasurePreserving.prodMap
    (Measure.quasiMeasurePreserving_snd (μ := dm (1+l)) (ν := dm (1+k)))
    (MeasurePreserving.id (dm m)).quasiMeasurePreserving

private theorem row_raw_wave_ae {n m : ℕ}
    {P : Shell (n+m) → Prop} (hP : ∀ᵐ z ∂volume, P z) :
    ∀ᵐ p : Modes n × Modes m ∂(dm n).prod (dm m), P (Removal.join p.1 p.2).1 :=
  ((Measure.quasiMeasurePreserving_fst (ν := (Measure.count : Measure (Spins (n+m))))).comp
    (join_preserving n m).quasiMeasurePreserving).ae hP

private theorem row_raw_add {H : Hilbert} (S : Sectors H) (n m : ℕ) (x y : H.E) :
    ∀ᵐ p : Modes n × Modes m ∂(dm n).prod (dm m),
      raw (S.wave (n+m) (x+y)) p.1 p.2 =
        raw (S.wave (n+m) x) p.1 p.2 + raw (S.wave (n+m) y) p.1 p.2 := by
  filter_upwards [row_raw_wave_ae (n := n) (m := m) (S.wave_add (n+m) x y)] with p hp
  simp only [raw, congrFun hp, Pi.add_apply, mul_add]

private theorem row_raw_smul {H : Hilbert} (S : Sectors H) (n m : ℕ) (z : ℂ) (x : H.E) :
    ∀ᵐ p : Modes n × Modes m ∂(dm n).prod (dm m),
      raw (S.wave (n+m) (z • x)) p.1 p.2 = z * raw (S.wave (n+m) x) p.1 p.2 := by
  filter_upwards [row_raw_wave_ae (n := n) (m := m) (S.wave_smul (n+m) z x)] with p hp
  simp only [raw, congrFun hp, Pi.smul_apply, smul_eq_mul]
  ring

variable {k l m : ℕ} {H : Hilbert} (S : Sectors H) (c : Constants) (r D : ℝ)
    (ω : Fin l ⊕ Fin k ≃ Fin 5)

/-- A local Cartesian coefficient at a position. Cut both ends at the
original full energy level, with the two original endpoint sectors and the
same unchanged spectator column. The seven-place mark acts on its incident
momentum before localization. -/
def responseCalibrationRowIntegrand
    (K : Space3 → Modes (1+l) → Modes (1+k) → ℂ) (place : Option ResponseCalibrationSevenSlots)
    (x y : H.E) (b : Space3) (p : ResponseCalibrationRowModes k l m) : ℂ :=
  if responseCalibrationEndpointEnergy c r p.1.1 p.2 ∈ Icc 0 D ∧
      responseCalibrationEndpointEnergy c r p.1.2 p.2 ∈ Icc 0 D then
    K b p.1.1 p.1.2 * conj (raw (S.wave (1+l+m) y) p.1.1 p.2) *
      raw (S.wave (1+k+m) x) p.1.2 p.2 *
      (match place with
      | none => 1
      | some j => ∏ i : ResponseCalibrationSevenSlots,
          (responseCalibrationEnergyMark c
            (responseCalibrationSevenMark (responseCalibrationRowSigns ω) j i)
            (responseCalibrationRowMomentums ω p i) : ℂ))
  else 0

abbrev ResponseCalibrationPositionKernel (k l : ℕ) := Space3 → Modes (1+l) → Modes (1+k) → ℂ

/-- The momentum integrations precede the position integration. This allows
the spatial oscillations of the outside waves before taking the integral
in the common position. -/
def responseCalibrationPositionRow (K : ResponseCalibrationPositionKernel k l)
    (place : Option ResponseCalibrationSevenSlots) (x y : H.E) : ℂ :=
  ∫ b, ∫ p, responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b p
    ∂responseCalibrationRowMeasure k l m

/-- For the unmarked shell the two caps in the integral are exactly the
canonical spectral projections on its two physical endpoints. -/
theorem responseCalibration_positionRow_cut (K : ResponseCalibrationPositionKernel k l)
    (x y : H.E) :
    let P := responseCalibrationRowCut S c r D
    responseCalibrationPositionRow (m := m) S c r D ω K none x y =
      ∫ b, ∫ p : ResponseCalibrationRowModes k l m, K b p.1.1 p.1.2 *
        conj (raw (S.wave (1+l+m) (P y)) p.1.1 p.2) *
          raw (S.wave (1+k+m) (P x)) p.1.2 p.2 ∂responseCalibrationRowMeasure k l m := by
  intro P
  unfold responseCalibrationPositionRow
  apply integral_congr_ae
  filter_upwards with b
  apply integral_congr_ae
  have ho := (row_modes_out k l m).ae (responseCalibration_rowCut_raw S c r D (1+l) m y)
  have hi := (row_modes_in k l m).ae (responseCalibration_rowCut_raw S c r D (1+k) m x)
  filter_upwards [ho, hi] with p ho hi
  change raw (S.wave (1+l+m) (P y)) p.1.1 p.2 = _ at ho
  change raw (S.wave (1+k+m) (P x)) p.1.2 p.2 = _ at hi
  by_cases hy : responseCalibrationEndpointEnergy c r p.1.1 p.2 ∈ Icc 0 D <;>
    by_cases hx : responseCalibrationEndpointEnergy c r p.1.2 p.2 ∈ Icc 0 D <;>
    simp [responseCalibrationRowIntegrand, ho, hi, hy, hx]

/-- Analytic assumptions on the explicit row integrals. They contain no
operator identification or commutator assumption. -/
structure ResponseCalibrationPositionRowBounds (K : ResponseCalibrationPositionKernel k l) (C : ℝ) : Prop where
  nonnegative : 0 ≤ C
  momenta : ∀ place (x y : H.E), ∀ᵐ b ∂volume,
    Integrable (responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b)
      (responseCalibrationRowMeasure k l m)
  position : ∀ place (x y : H.E), Integrable fun b =>
    ∫ p, responseCalibrationRowIntegrand (m := m) S c r D ω K place x y b p
      ∂responseCalibrationRowMeasure k l m
  bound : ∀ x y : H.E, ‖responseCalibrationPositionRow (m := m) S c r D ω K none x y‖ ≤ C * ‖x‖ * ‖y‖

variable (K : ResponseCalibrationPositionKernel k l) {C : ℝ}
    (hK : ResponseCalibrationPositionRowBounds (m := m) S c r D ω K C)

local notation "F" => responseCalibrationPositionRow (m := m) S c r D ω K none

include hK in
private theorem positionRow_add_in (x u y : H.E) : F (x+u) y = F x y + F u y := by
  unfold responseCalibrationPositionRow
  rw [← integral_add (hK.position none x y) (hK.position none u y)]
  apply integral_congr_ae
  filter_upwards [hK.momenta none x y, hK.momenta none u y] with b hx hu
  rw [← integral_add hx hu]
  apply integral_congr_ae
  filter_upwards [(row_modes_in k l m).ae (row_raw_add S (1+k) m x u)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · simp only [ha, mul_add, mul_one]
  · simp

include hK in
private theorem positionRow_add_out (x y v : H.E) : F x (y+v) = F x y + F x v := by
  unfold responseCalibrationPositionRow
  rw [← integral_add (hK.position none x y) (hK.position none x v)]
  apply integral_congr_ae
  filter_upwards [hK.momenta none x y, hK.momenta none x v] with b hy hv
  rw [← integral_add hy hv]
  apply integral_congr_ae
  filter_upwards [(row_modes_out k l m).ae (row_raw_add S (1+l) m y v)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · simp only [ha, map_add, mul_add, add_mul, mul_one]
  · simp

private theorem positionRow_smul_in (z : ℂ) (x y : H.E) : F (z • x) y = z * F x y := by
  unfold responseCalibrationPositionRow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(row_modes_in k l m).ae (row_raw_smul S (1+k) m z x)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · rw [ha]; ring
  · simp

private theorem positionRow_smul_out (z : ℂ) (x y : H.E) : F x (z • y) = conj z * F x y := by
  unfold responseCalibrationPositionRow
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with b
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [(row_modes_out k l m).ae (row_raw_smul S (1+l) m z y)] with p ha
  unfold responseCalibrationRowIntegrand
  split
  · rw [ha, map_mul]; ring
  · simp

private def positionRowDual (x : H.E) : StrongDual ℂ H.E :=
  let L : H.E →ₗ[ℂ] ℂ :=
    { toFun := fun y => conj (F x y)
      map_add' y v := by rw [positionRow_add_out S c r D ω K hK, map_add]
      map_smul' z y := by rw [positionRow_smul_out, map_mul, Complex.conj_conj, RingHom.id_apply, smul_eq_mul] }
  L.mkContinuous (C * ‖x‖) fun y => by
    change ‖conj (F x y)‖ ≤ C * ‖x‖ * ‖y‖
    rw [Complex.norm_conj]
    exact hK.bound x y

private def positionRowVector (x : H.E) : H.E :=
  (InnerProductSpace.toDual ℂ H.E).symm (positionRowDual S c r D ω K hK x)

private theorem inner_positionRowVector (x y : H.E) :
    ⟪y, positionRowVector S c r D ω K hK x⟫_ℂ = F x y := by
  rw [← inner_conj_symm, positionRowVector, InnerProductSpace.toDual_symm_apply]
  exact Complex.conj_conj _

private def positionRowOp : Op H := by
  let L : H.E →ₗ[ℂ] H.E :=
    { toFun := positionRowVector S c r D ω K hK
      map_add' x u := by
        apply ext_inner_left ℂ
        intro y
        change ⟪y, positionRowVector S c r D ω K hK (x+u)⟫_ℂ =
          ⟪y, positionRowVector S c r D ω K hK x + positionRowVector S c r D ω K hK u⟫_ℂ
        rw [inner_add_right, inner_positionRowVector, inner_positionRowVector,
          inner_positionRowVector, positionRow_add_in S c r D ω K hK]
      map_smul' z x := by
        apply ext_inner_left ℂ
        intro y
        change ⟪y, positionRowVector S c r D ω K hK (z • x)⟫_ℂ =
          ⟪y, z • positionRowVector S c r D ω K hK x⟫_ℂ
        rw [inner_smul_right, inner_positionRowVector, inner_positionRowVector, positionRow_smul_in] }
  refine L.mkContinuous C fun x => ?_
  change ‖positionRowVector S c r D ω K hK x‖ ≤ C * ‖x‖
  rw [positionRowVector, LinearIsometryEquiv.norm_map]
  apply ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hK.nonnegative (norm_nonneg x))
  intro y
  change ‖conj (F x y)‖ ≤ C * ‖x‖ * ‖y‖
  rw [Complex.norm_conj]
  exact hK.bound x y

/-- The bounded, `r²`-scaled local shell on the given original occupation.
It is the Riesz operator of the unmarked integrated Cartesian row. -/
def responseCalibrationLocalShell : Op H :=
  ((r^2 : ℝ) : ℂ) • positionRowOp S c r D ω K hK

theorem responseCalibration_localShell_inner (x y : H.E) :
    ⟪y, responseCalibrationLocalShell S c r D ω K hK x⟫_ℂ = ((r^2 : ℝ) : ℂ) * F x y := by
  change ⟪y, ((r^2 : ℝ) : ℂ) • positionRowVector S c r D ω K hK x⟫_ℂ = _
  rw [inner_smul_right, inner_positionRowVector]

private theorem positionRow_integrand_commutator {D : ℝ} (hD : 0 ≤ D) (hr : r ≠ 0)
    (x y : H.E) (b : Space3) :
    let E := responseCalibrationRowEnergy S c r D
    let G := responseCalibrationRowIntegrand (m := m) S c r D ω K
    ∀ᵐ p ∂responseCalibrationRowMeasure k l m,
      (r : ℂ) * (G none x (E y) b p - G none (E x) y b p) =
        ∑ j : ResponseCalibrationSevenSlots, G (some j) x y b p := by
  intro E G
  have ho := (row_modes_out k l m).ae (responseCalibration_rowEnergy_raw S c r hD (1+l) m y)
  have hi := (row_modes_in k l m).ae (responseCalibration_rowEnergy_raw S c r hD (1+k) m x)
  filter_upwards [ho,hi] with p ho hi
  let eY := responseCalibrationEndpointEnergy c r p.1.1 p.2
  let eX := responseCalibrationEndpointEnergy c r p.1.2 p.2
  change raw (S.wave (1+l+m) (E y)) p.1.1 p.2 =
    responseCalibrationRowEnergySymbol D eY * raw (S.wave (1+l+m) y) p.1.1 p.2 at ho
  change raw (S.wave (1+k+m) (E x)) p.1.2 p.2 =
    responseCalibrationRowEnergySymbol D eX * raw (S.wave (1+k+m) x) p.1.2 p.2 at hi
  let M (j : ResponseCalibrationSevenSlots) := ∏ i : ResponseCalibrationSevenSlots,
    responseCalibrationEnergyMark c (responseCalibrationSevenMark (responseCalibrationRowSigns ω) j i)
      (responseCalibrationRowMomentums ω p i)
  by_cases hcap : responseCalibrationEndpointEnergy c r p.1.1 p.2 ∈ Icc 0 D ∧
      responseCalibrationEndpointEnergy c r p.1.2 p.2 ∈ Icc 0 D
  · have hdelta : (r : ℂ) * ((eY : ℂ) - (eX : ℂ)) = ∑ j, (M j : ℂ) := by
      exact_mod_cast responseCalibration_rowEnergy_difference c hr ω p
    have hprod (j : ResponseCalibrationSevenSlots) : ((M j : ℝ) : ℂ) =
        ∏ i : ResponseCalibrationSevenSlots, (responseCalibrationEnergyMark c
          (responseCalibrationSevenMark (responseCalibrationRowSigns ω) j i)
          (responseCalibrationRowMomentums ω p i) : ℂ) := by
      push_cast [M]
      rfl
    have hY : responseCalibrationRowEnergySymbol D eY = (eY : ℂ) := indicator_of_mem hcap.1 _
    have hX : responseCalibrationRowEnergySymbol D eX = (eX : ℂ) := indicator_of_mem hcap.2 _
    simp only [G, responseCalibrationRowIntegrand, ite_eq_left hcap, ho, hi, hY, hX,
      map_mul, Complex.conj_ofReal, mul_one, ← hprod, ← Finset.mul_sum, ← hdelta]
    ring
  · simp only [G, responseCalibrationRowIntegrand, ite_eq_right hcap, sub_self, mul_zero, Finset.sum_const_zero]

include hK in
private theorem positionRow_integrated_commutator (hD : 0 ≤ D) (hr : r ≠ 0) (x y : H.E) :
    let E := responseCalibrationRowEnergy S c r D
    (r : ℂ) * (F x (E y) - F (E x) y) =
      ∑ j : ResponseCalibrationSevenSlots,
        responseCalibrationPositionRow (m := m) S c r D ω K (some j) x y := by
  intro E
  unfold responseCalibrationPositionRow
  rw [← integral_sub (hK.position none x (E y)) (hK.position none (E x) y),
    ← integral_const_mul, ← integral_finsetSum _ (fun j _ => hK.position (some j) x y)]
  apply integral_congr_ae
  filter_upwards [hK.momenta none x (E y), hK.momenta none (E x) y,
    ae_all_iff.mpr (fun j : ResponseCalibrationSevenSlots => hK.momenta (some j) x y)] with b h₁ h₂ h₃
  rw [← integral_sub h₁ h₂, ← integral_const_mul, ← integral_finsetSum _ (fun j _ => h₃ j)]
  exact integral_congr_ae (positionRow_integrand_commutator S c r ω K hD hr x y b)

/-- Exact local shell commutator with every signed mark on its original leg.
The normalization `r²` in the shell and the divisor in the physical free
energy leave the common prefactor `r`. -/
theorem responseCalibration_localShell_commutator (hD : 0 ≤ D) (hr : r ≠ 0) (x y : H.E) :
    let E := responseCalibrationRowEnergy S c r D
    let A := responseCalibrationLocalShell S c r D ω K hK
    ⟪y, (E.comp A - A.comp E) x⟫_ℂ = (r : ℂ) * ∑ j : ResponseCalibrationSevenSlots,
      responseCalibrationPositionRow (m := m) S c r D ω K (some j) x y := by
  intro E A
  have hE : E.adjoint = E := responseCalibration_rowEnergy_adjoint S c r hD
  change ⟪y, E (A x) - A (E x)⟫_ℂ = _
  rw [inner_sub_right, ← E.adjoint_inner_left, hE]
  simp only [A, responseCalibration_localShell_inner, ← mul_sub, Complex.ofReal_pow]
  rw [pow_two, mul_assoc, positionRow_integrated_commutator S c r D ω K hK hD hr x y]

end QG.Scalar.Fields
