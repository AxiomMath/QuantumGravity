import QG.Scalar.Dynamics.Radiation.Counting.LargeChargeDyadic
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointLower
import QG.Scalar.Dynamics.Radiation.Counting.LargePhysicalEndpointSpatial

/-! Raw low-dyad charge graphs at the installed free-energy centre. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Laboratory
open private chargeCoordinateGraph from QG.Scalar.Dynamics.Radiation.Counting.LargeChargeProducts
open private at4_linear continuous_chargeCoord from QG.Scalar.Fields.Returns.Laws.CoherentPhysicalCharge
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private xWeight_zero from QG.Scalar.Geometry.Dirichlet.FluxLaw

/-- The normalized label gives the same displacement as the reached
amplitude multiplied by L, for either sign of the strength. -/
theorem lowDyad_displacement_label_eq (c : Constants) (L : ℝ) {b : ℝ} (hb : b ≠ 0) (y : Amp) :
    (L * b ^ 2) • toAmp c ((b ^ 2)⁻¹ • y) = L • toAmp c y := by
  funext k
  simp only [toAmp, weightedAmp, Pi.smul_apply, smul_smul]
  congr 1
  calc
    _ = L * (b ^ 2 * (b ^ 2)⁻¹) * (Real.sqrt (c.hbar * ‖k‖))⁻¹ := by ring
    _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero 2 hb), mul_one]

private theorem amp_of_labelWeight_one {g : Amp} (hg : Amplitude (weightAmp (labelWeight 1) g)) :
    Amplitude g := by
  let w (k : Space3) := (labelWeight 1 k)⁻¹
  have hw : Measurable w := (LabelBounds.measurable_labelWeight 1).inv
  have hOne (k : Space3) : 1 ≤ labelWeight 1 k := by
    unfold labelWeight
    exact one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _)))
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg _) _))
  have hB (k : Space3) : |w k| ≤ 1 := by
    rw [abs_of_nonneg (inv_nonneg.mpr ((zero_le_one : (0 : ℝ) ≤ 1).trans (hOne k)))]
    exact inv_le_one_of_one_le₀ (hOne k)
  have hEq : weightedAmp (weightAmp (labelWeight 1) g) w = g := by
    funext k
    change (labelWeight 1 k)⁻¹ • (labelWeight 1 k • g k) = g k
    exact inv_smul_smul₀ ((zero_lt_one : (0 : ℝ) < 1).trans_le (hOne k)).ne' _
  rw [← hEq]
  exact weighted_amp_of_bound hg hw zero_le_one hB

private theorem rms_raw_coordinate_graph {c : Constants} {x : Realized c}
    {b : ℝ} (hb : b ≠ 0) (C : Four) (i : Index) {v w : x.H.E}
    (h : let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
      Graph (chargeCoordinateSpectrum x.C.charge (T := T) (by dsimp [T]; fun_prop) i).operator v w) :
    Graph (chargeComponent x i) v (b ^ 2 • w + at4 C i • v) := by
  let T (p : Four) := (b ^ 2)⁻¹ • (p - C)
  have hT : Measurable T := by dsimp [T]; fun_prop
  let f (p : Four) : ℂ := (at4 (T p) i : ℂ)
  have hf : Measurable f := Complex.continuous_ofReal.measurable.comp
    ((continuous_chargeCoord i).measurable.comp hT)
  have hSpec := (chargeCoordinateGraph x.C.charge hT i v w).mp h
  have hAdd := graphAdd (hf.const_smul (↑(b ^ 2) : ℂ)) measurable_const
    (graphSmul hf hSpec (↑(b ^ 2) : ℂ)) (graphConst x.C.charge v (at4 C i : ℂ))
  have hSymbol : (↑(b ^ 2) : ℂ) • f + (fun _ => (at4 C i : ℂ)) = fun p => (at4 p i : ℂ) := by
    funext p
    change (↑(b ^ 2) : ℂ) * ↑(at4 (T p) i) + (at4 C i : ℂ) = (at4 p i : ℂ)
    rw [← Complex.ofReal_mul, ← Complex.ofReal_add]
    congr 1
    dsimp only [T]
    rw [at4_linear, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero 2 hb), one_mul, sub_add_cancel]
  have hComponent : chargeComponent x i = x.C.charge.mult (fun p => (at4 p i : ℂ)) := by
    refine Fin.cases ?_ (fun _ => rfl) i
    exact jointEnergy x.C
  rwa [hSymbol, ← hComponent] at hAdd

/-- The free-centred charge of the actual installed column. The first
comoving graph pays for both the linear field and the free diagonal.
The particle comparison on this reached column is priced in physical
energy units. -/
theorem lowDyad_installed_raw_charge {c : Constants} {x : Realized c} (F : Factors x)
    (S : Sectors x.H) (hF : x.F = S.fock c.hbar) :
    ∃ B > (0 : ℝ), ∀ {L b : ℝ}, 0 < L → b ≠ 0 → ∀ (y : Amp), SmoothEnergy y →
      ∀ (u : x.H.E) {M Z raw : ℝ}, 0 ≤ raw →
      let g := toAmp c ((b ^ 2)⁻¹ • y)
      let p (i : Index) := fun k => at4 (quantum c k) i
      let s := L * b ^ 2
      let U := (S.displacement (s • g)).trans (S.scaling L)
      let I := F.radial
      let J := (U.trans I).trans x.energyMap.symm
      let v := J.symm u
      let E := (S.fock c.hbar).energy
      Amplitude g →
      (∀ i, Amplitude (weightAmp (labelWeight 1) (weightAmp (p i) g)) ∧
        normAmp (weightAmp (labelWeight 1) (weightAmp (p i) g)) ≤ M) →
      E.graphBound 1 v Z →
      (∀ {e : x.H.E}, Graph x.F.energy.operator (U v) (U e) → ∃ err,
        Graph x.F.energy.operator (I (U v)) (I (U (e + err))) ∧ ‖err‖ ≤ raw) →
      CenteredChargeBound x (L • ((normAmp y)^2, flux y)) u ((B * M * b ^ 2 + L⁻¹) * Z + raw) := by
  obtain ⟨B₀,hB₀,hField⟩ := free_vertical_graph_price S c.quantum 0
  obtain ⟨B₁,hB₁,hSpace⟩ := fittedEndpoint_spatial_installed_price F S hF 0
  let B := max B₀ B₁
  refine ⟨B,hB₀.trans_le (le_max_left _ _),?_⟩
  intro L b hL hb y hy u M Z raw hRaw g p s U I J v E hg hLabel hV hCompare
  obtain ⟨z,hz,hzN⟩ := hV
  have hZ : 0 ≤ Z := (norm_nonneg z).trans hzN
  have hM : 0 ≤ M := (Real.sqrt_nonneg _).trans (hLabel 0).2
  have hu : SmoothEnergy ((b ^ 2)⁻¹ • y) := by
    intro m
    have hW : xWeight m ((b ^ 2)⁻¹ • y) = (b ^ 2)⁻¹ • xWeight m y := by
      funext k
      exact smul_comm (bracket k ^ m) ((b ^ 2)⁻¹) (y k)
    rw [X, hW]
    exact line_valid (hy m) _
  have hy₀ : Amplitude y := by simpa only [X,xWeight_zero] using hy 0
  have hgq (i : Index) : Amplitude (weightAmp (p i) g) := amp_of_labelWeight_one (hLabel i).1
  have hgω : Amplitude (weightAmp (fun k => c.hbar * ‖k‖) g) := hgq 0
  have hgq₁ (i : Index) : Amplitude (weightAmp (p i) (weightAmp (labelWeight 1) g)) := by
    convert (hLabel i).1 using 1
    funext k
    exact smul_comm (↑(p i k) : ℂ) (↑(labelWeight 1 k) : ℂ) (g k)
  let C : Four := L • ((normAmp y)^2, flux y)
  let T (q : Four) := (b ^ 2)⁻¹ • (q - C)
  have hT : Measurable T := by dsimp [T]; fun_prop
  have hs : 0 < s := mul_pos hL (sq_pos_of_ne_zero hb)
  have hb₂ : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hOut : J v = u := J.apply_symm_apply u
  have hLInv : b ^ 2 * s⁻¹ = L⁻¹ := by dsimp only [s]; field_simp
  have hUnit : b ^ 2 * (b ^ 2)⁻¹ = 1 := mul_inv_cancel₀ hb₂.ne'
  have hPrice {a : x.H.E} (h : ‖a‖ ≤ (B * M + s⁻¹) * ‖z‖ + (b ^ 2)⁻¹ * raw) :
      ‖b ^ 2 • a‖ ≤ (B * M * b ^ 2 + L⁻¹) * Z + raw := by
    rw [norm_smul, Real.norm_of_nonneg hb₂.le]
    calc
      _ ≤ b ^ 2 * ((B * M + s⁻¹) * ‖z‖ + (b ^ 2)⁻¹ * raw) := mul_le_mul_of_nonneg_left h hb₂.le
      _ = (B * M * b ^ 2 + L⁻¹) * ‖z‖ + raw := by
        rw [mul_add, ← mul_assoc, ← mul_assoc, mul_add, hLInv, ← mul_assoc, hUnit, one_mul]
        ring
      _ ≤ _ := by gcongr
  have hFinish (i : Index) {a : x.H.E}
      (ha : Graph (chargeCoordinateSpectrum x.C.charge hT i).operator (J v) (J a))
      (hN : ‖a‖ ≤ (B * M + s⁻¹) * ‖z‖ + (b ^ 2)⁻¹ * raw) :
      ∃ w, Graph (chargeComponent x i) u w ∧ ‖w - at4 C i • u‖ ≤ (B * M * b ^ 2 + L⁻¹) * Z + raw := by
    have h := rms_raw_coordinate_graph hb C i ha
    rw [hOut] at h
    refine ⟨_,h,?_⟩
    rw [add_sub_cancel_right, ← Complex.coe_smul, ← J.map_smul, J.norm_map, Complex.coe_smul]
    exact hPrice hN
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · let A := (oneDateLadder_exists S (hgq 0)).some
    have hz₁ : Graph ((S.fock c.hbar).energy.power ((0+1 : ℕ) : ℝ)) v z := by
      simpa only [Nat.zero_add,Nat.cast_one] using hz
    have hW : Amplitude (weightAmp (labelWeight (0+1)) (weightAmp (p 0) g)) := (hLabel 0).1
    obtain ⟨f,fy,hf,hfy,hfN⟩ := hField (hgq 0) hW A hz₁
    have hfy' : f = fy := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hfy)
    have hfN' : ‖f‖ ≤ B * M * ‖z‖ := by
      rw [hfy']
      exact hfN.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul (le_max_left B₀ B₁) (hLabel 0).2 (Real.sqrt_nonneg _)
          (hB₀.le.trans (le_max_left B₀ B₁))) (norm_nonneg _))
    obtain ⟨q,qy,hq,hqy,hqN⟩ := free_coordinate_graph_price S c.quantum 0 0 hz₁
    have hqy' : q = qy := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hqy)
    rw [← hqy'] at hqN
    have hEnergy {e : x.H.E} (h : Graph x.F.energy.operator (U v) (U e)) :
        ∃ err, Graph x.F.energy.operator (I (U v)) (I (U (e+err))) ∧ E.graphBound 0 err raw := by
      obtain ⟨err,herr,hErrN⟩ := hCompare h
      exact ⟨err,herr,err,(powerZero E err err).mpr rfl,hErrN⟩
    obtain ⟨err,⟨ey,hey,hErrN⟩,hGraph⟩ := fittedEndpoint_lower_time_installed F S hF hL hb y hy₀ hu
      0 raw hg hgω (hgq 0) (hgq₁ 0) A hz hf hq (fun h => by simpa only [Nat.cast_zero] using hEnergy h)
    have hey' : err = ey := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hey)
    rw [← hey'] at hErrN
    apply hFinish 0 hGraph
    calc
      _ ≤ (‖f‖ + s⁻¹ * ‖q‖) + ‖err‖ := by
        change ‖f + (↑s⁻¹ : ℂ) • q + err‖ ≤ _
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        refine (norm_add_le _ _).trans_eq ?_
        rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hs.le)]
      _ ≤ (B * M * ‖z‖ + s⁻¹ * ‖z‖) + (b ^ 2)⁻¹ * raw := by gcongr
      _ = _ := by rw [add_mul]
  · let A := (oneDateLadder_exists S (hgq j.succ)).some
    have hz₁ : Graph ((S.fock c.hbar).energy.power ((0+1 : ℕ) : ℝ)) v z := by
      simpa only [Nat.zero_add,Nat.cast_one] using hz
    obtain ⟨a,_,za,_,_,ha,_,hza,hzaN,_,_,_,_⟩ := hSpace j hL hb y ((normAmp y)^2) hu hg hgω
      (hgq j.succ) (hgq₁ j.succ) (hLabel j.succ).1 A hz₁
    have hza' : a = za := (powerZero E _ _).mp (by simpa only [Nat.cast_zero] using hza)
    rw [← hza'] at hzaN
    apply hFinish j.succ ha
    have hCost : B₁ * normAmp (weightAmp (labelWeight 1) (weightAmp (p j.succ) g)) ≤ B * M :=
      mul_le_mul (le_max_right B₀ B₁) (hLabel j.succ).2 (Real.sqrt_nonneg _)
        (hB₁.le.trans (le_max_right B₀ B₁))
    have hN : ‖a‖ ≤ (B * M + s⁻¹) * ‖z‖ :=
      hzaN.trans (mul_le_mul_of_nonneg_right (add_le_add hCost le_rfl) (norm_nonneg _))
    exact hN.trans (le_add_of_nonneg_right (mul_nonneg (inv_nonneg.mpr hb₂.le) hRaw))

end QG.Scalar.Dynamics.Radiation
