import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitLocalSupport
import QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitCount
import QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling

/-! Joint graph estimates for the original ordered collision rows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral Scattering Canonical.CellRegion Canonical.RadialDelay
open private reached_wait_tail_power from QG.Scalar.Fields.Returns.Gap.RareReturnGapClosingComparisonReachedWaitRegistration
open private rareReturn_graph_tsum from QG.Scalar.Fields.Returns.Outgoing.RareReturnRadialShiftFlow
open private trialSoftRegion_energy from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialSoftShell

variable {c : Constants} {x : Realized c} {M₀ : UpperMesh}

private theorem joint_price_of_caps (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    {B N : ℝ} (hB : 0 ≤ B) (hN : 0 ≤ N) (m : ℕ) {v : x.H.E}
    (hEnergy : x.F.energy.P (Iic B) v = v)
    (hCount : x.F.number.P (Iic N) v = v) :
    (S.jointEnergy c.hbar 1).graphBound m v ((1+B+N)^m * ‖v‖) := by
  let W := shellEnergy c.hbar 1
  let E := W.spectral S
  let f (e : ℝ) := powerSymbol (m : ℝ) (min (B+N) (max 0 e))
  have hf : Measurable f := (powerMeas _).comp (measurable_const.min (measurable_const.max measurable_id))
  have hC : 0 ≤ (1+B+N)^m := by positivity
  have hBound (e : ℝ) : ‖f e‖ ≤ (1+B+N)^m := by
    have h₀ : 0 ≤ min (B+N) (max 0 e) := le_min (add_nonneg hB hN) (le_max_left _ _)
    simp only [f, powerSymbol, Real.rpow_natCast, Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ (1+min (B+N) (max 0 e))^m by positivity)]
    exact (pow_le_pow_left₀ (show 0 ≤ 1+min (B+N) (max 0 e) by positivity)
      (show 1+min (B+N) (max 0 e) ≤ 1+B+N by linarith [min_le_left (B+N) (max 0 e)]) m)
  let hBB : IsBoundedBorel f := ⟨hf, _, hBound⟩
  let w := E.bounded f v
  refine ⟨w, (W.spectral_graph S (powerMeas _) _ _).mpr ?_,
    ((E.bounded f).le_of_opNorm_le (boundedNorm E hBB hC hBound) v)⟩
  intro n
  have hEnergyWave := fock_energy_bounded_wave x.F (indBB (measurableSet_Iic (a := B))) n v
  rw [boundedInd _ measurableSet_Iic, hEnergy, hF] at hEnergyWave
  have hCountWave := x.F.count (Iic N) measurableSet_Iic n v
  rw [hCount, hF] at hCountWave
  filter_upwards [W.spectral_bounded S hBB n v, hEnergyWave, hCountWave]
    with k hw he hn
  rw [hw]
  by_cases h0 : S.wave n v k = 0
  · simp only [h0, smul_zero]
  have heB : (freeTotal c.hbar k).1 ≤ B := by
    by_contra! hlt
    have hi : (freeTotal c.hbar k).1 ∉ Iic B := hlt.not_ge
    change S.wave n v k = _ at he
    exact h0 (by simpa [ind, hi] using he)
  have hnN : (n : ℝ) ≤ N := by
    by_contra! hlt
    exact h0 (hn.trans (ite_eq_right hlt.not_ge))
  have hEnergy₀ : 0 ≤ (freeTotal c.hbar k).1 := by
    rw [freeTotal_time]
    exact Finset.sum_nonneg fun _ _ => by positivity [c.quantum.le]
  have hW : W.value n k = (freeTotal c.hbar k).1 + n := by
    simp only [W, shellEnergy_value, mul_one]
  simp only [f, hW, max_eq_right (add_nonneg hEnergy₀ (Nat.cast_nonneg n)),
    min_eq_right (add_le_add heB hnN)]

private theorem ordered_collision_caps (d : Design c M₀) (F : Profiles)
    (a start : ℝ) (i : ℕ) (χ : ℝ → ℝ) (V : Op x.H) (v : x.H.E) :
    let r := scale i
    let u := movingOrderedWait_collisionSandwich x d F a start i χ V v
    x.F.energy.P (Iic (2*(c.mass*a)*r)) u = u ∧ x.F.number.P (Iic (r^3)) u = u := by
  intro r u
  let P := movingOrderedWait_collisionProjection x d F a start i
  let W := x.F.energy.bounded (fun e => (χ (e / scale i) : ℂ))
  let z := W (V (W (P v)))
  have hu : u = P z := rfl
  have hE (n : ℕ) := fock_energy_bounded_wave x.F
    (indBB (measurableSet_Iic (a := 2*(c.mass*a)*r))) n u
  simp only [boundedInd _ measurableSet_Iic] at hE
  constructor
  · apply wave_extensionality x.F
    intro n
    filter_upwards [hE n, movingOrderedWait_collisionProjection_wave x d F a start i n z] with k he hp
    rw [he, hu, hp]
    by_cases hk : k ∈ movingOrderedWait_collisionRegion d F a start i n
    · have hIn := (trialSoftRegion_energy hk.1).2
      have hc : (freeTotal c.hbar k).1 ∈ Iic (2*(c.mass*a)*r) := by
        change (freeTotal c.hbar k).1 ≤ 2*(c.mass*a)*r
        exact hIn
      simp only [ite_eq_left hk, ind, indicator_of_mem hc, Pi.one_apply, one_smul]
    · simp only [ite_eq_right hk, smul_zero]
  · apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.count (Iic (r^3)) measurableSet_Iic n u,
      movingOrderedWait_collisionProjection_wave x d F a start i n z] with k hn hp
    rw [hn, hu, hp]
    by_cases hk : k ∈ movingOrderedWait_collisionRegion d F a start i n
    · exact ite_eq_left hk.2.1
    · simp only [ite_eq_right hk, ite_self]

private theorem ordered_collision_right_tail (d : Design c M₀) (F : Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) (χ : ℝ → ℝ) (V : Op x.H) :
    let C := movingOrderedWait_collisionSandwich x d F a start i χ V
    C * x.F.energy.P (Ioi ((c.mass*a)*scale i/4)) = C := by
  intro C
  let B := trialShell (c.mass*a) i
  let R := (c.mass*a)*scale i/4
  have hB : MeasurableSet B := measurableSet_Icc
  have hp : B ∩ Ioi R = B := by
    apply inter_eq_left.mpr
    intro e he
    have hb : (c.mass*a)*scale i/2 ≤ e := he.1
    have hpos : 0 < (c.mass*a)*scale i := by
      unfold scale
      positivity [Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)]
    show R < e
    dsimp only [R]
    linarith
  have hRight : C * x.F.energy.P B = C :=
    (movingOrderedWait_collisionSandwich_support x d F a start i χ V).2
  calc
    _ = (C * x.F.energy.P B) * x.F.energy.P (Ioi R) := by rw [hRight]
    _ = C * x.F.energy.P B := by
      rw [mul_assoc, ← x.F.energy.inter _ _ hB measurableSet_Ioi, hp]
    _ = C := hRight

/-- Apply the same physical collision row after cutting its incident energy
from below. Its output count ceiling supplies the joint graph after the
original remaining signed flight and inverse dilation. -/
theorem rareReturn_closing_incident_collision_row_price (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) {L : ℝ} (hL : 0 < L)
    (d : Design c M₀) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    (i : ℕ) (χ : ℝ → ℝ) (V : Op x.H) (s : ℝ) (m k : ℕ) {v z : x.H.E}
    (hv : Graph (x.F.energy.power k) v z) :
    let r := scale i
    let C := movingOrderedWait_collisionSandwich x d F a start i χ V
    (S.jointEnergy c.hbar 1).graphBound m
      ((x.F.scaling L).symm (x.F.free s (C v)))
      ((1+L*(2*(c.mass*a)*r)+r^3)^m * ‖C‖ *
        (1+(c.mass*a)*r/4)^(-(k : ℝ)) * ‖z‖) := by
  intro r C
  let R := (c.mass*a)*r/4
  let B := 2*(c.mass*a)*r
  let w := C v
  let D := (x.F.scaling L).symm
  let u := D (x.F.free s w)
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have hR : 0 ≤ R := by dsimp [R, r, scale]; positivity
  have hB : 0 ≤ B := by dsimp [B, r, scale]; positivity
  have hr : 0 ≤ r := by dsimp [r, scale]; positivity
  have hv' : Graph (x.F.energy.power (0 + (k : ℝ))) v z := by simpa only [zero_add] using hv
  obtain ⟨y, hy, hyN⟩ := reached_wait_tail_power x.F.energy
    (freeOrbit x.F c.quantum).positive hR (Nat.cast_nonneg k) hv'
  have hCut : ‖x.F.energy.P (Ioi R) v‖ ≤ (1+R)^(-(k : ℝ))*‖z‖ :=
    (powerZero _ _ _).mp hy ▸ hyN
  have hw : ‖w‖ ≤ ‖C‖*((1+R)^(-(k : ℝ))*‖z‖) := by
    have hRight := DFunLike.congr_fun
      (ordered_collision_right_tail d F ha start i χ V (x := x)) v
    change C (x.F.energy.P (Ioi R) v) = w at hRight
    rw [← hRight]
    exact (C.le_opNorm _).trans (mul_le_mul_of_nonneg_left hCut (norm_nonneg _))
  obtain ⟨hEC, hNC⟩ := ordered_collision_caps (x := x) d F a start i χ V v
  have hEfree : x.F.energy.P (Iic B) (x.F.free s w) = x.F.free s w := by
    rw [show x.F.free s w = x.F.energy.bounded (forward c.hbar s) w from rfl,
      ← boundedInd _ measurableSet_Iic, boundedMul _ (indBB measurableSet_Iic) (forwardBB _ _),
      mul_comm, ← boundedMul _ (forwardBB _ _) (indBB measurableSet_Iic), boundedInd _ measurableSet_Iic]
    exact congrArg (x.F.energy.bounded (forward c.hbar s)) hEC
  have hNfree : x.F.number.P (Iic (r^3)) (x.F.free s w) = x.F.free s w := by
    apply wave_extensionality x.F
    intro n
    filter_upwards [x.F.count (Iic (r^3)) measurableSet_Iic n (x.F.free s w),
      x.F.count (Iic (r^3)) measurableSet_Iic n w,
      fock_energy_bounded_wave x.F (forwardBB c.hbar s) n w] with q h₁ h₂ h₃
    change x.F.wave n (x.F.free s w) q = _ at h₃
    rw [hNC] at h₂
    rw [h₁, h₃]
    split_ifs with hd
    · rfl
    · rw [h₂.trans (ite_eq_right hd), smul_zero]
  have hE' : x.F.energy.P (Iic (L*B)) u = u := by
    apply (x.F.scaling L).injective
    rw [rareReturn_reached_comoving_cap S hF hL, mul_comm L B, mul_div_cancel_right₀ _ hL.ne',
      LinearIsometryEquiv.apply_symm_apply, hEfree]
  have hN' : x.F.number.P (Iic (r^3)) u = u := by
    apply (x.F.scaling L).injective
    rw [← QG.Scalar.Integration.fock_number_scaling x.F hL measurableSet_Iic]
    dsimp only [u, D]
    rw [LinearIsometryEquiv.apply_symm_apply, hNfree]
  obtain ⟨p, hp, hpN⟩ := joint_price_of_caps S hF (mul_nonneg hL.le hB) (pow_nonneg hr 3) m hE' hN'
  have hu : ‖u‖ = ‖w‖ := by
    change ‖D (x.F.free s w)‖ = ‖w‖
    rw [D.norm_map, ← translations_time x.F]
    exact (translations x.F.charge c.hbar (-s, 0)).norm_map w
  refine ⟨p, hp, hpN.trans ?_⟩
  rw [hu]
  exact (mul_le_mul_of_nonneg_left hw (by positivity)).trans_eq (by ring)



/-- Any column supported below a row's input energy floor has zero action
under that same physical collision row and every signed free flight. -/
theorem rareReturn_closing_incident_collision_capped_zero (d : Design c M₀) (F : Profiles)
    {a : ℝ} (ha : 0 < a) (start : ℝ) (i : ℕ) (χ : ℝ → ℝ) (V : Op x.H)
    {B : ℝ} (hB : B ≤ c.mass*a*scale i/4) {v : x.H.E}
    (hv : x.F.energy.P (Iic B) v = v) (s : ℝ) :
    movingOrderedWait_collisionSandwich x d F a start i χ V (x.F.free s v) = 0 := by
  let E := x.F.energy
  let C := movingOrderedWait_collisionSandwich x d F a start i χ V
  let R := c.mass*a*scale i/4
  have hPart : E.P (Ioi R) v = 0 := by
    have hv' : E.P (Iic B) v = v := hv
    have hDisjoint : Ioi R ∩ Iic B = ∅ :=
      Set.disjoint_left.mpr (fun _ ha hb => (hb.trans hB).not_gt ha) |>.inter_eq
    have hEmpty : E.P (∅ : Set ℝ) v = 0 := (lawZero E MeasurableSet.empty v).mp measure_empty
    calc
      _ = (E.P (Ioi R) * E.P (Iic B)) v := by
        change E.P (Ioi R) v = E.P (Ioi R) (E.P (Iic B) v)
        rw [hv']
      _ = 0 := by rw [← E.inter _ _ measurableSet_Ioi measurableSet_Iic, hDisjoint, hEmpty]
  have hFree : E.P (Ioi R) (x.F.free s v) = 0 := by
    change E.P (Ioi R) (E.bounded (forward c.hbar s) v) = 0
    rw [← boundedInd _ measurableSet_Ioi, boundedMul _ (indBB measurableSet_Ioi) (forwardBB _ _),
      mul_comm, ← boundedMul _ (forwardBB _ _) (indBB measurableSet_Ioi), boundedInd _ measurableSet_Ioi,
      hPart, map_zero]
  have hRight := DFunLike.congr_fun (ordered_collision_right_tail d F ha start i χ V (x := x))
    (x.F.free s v)
  change C (E.P (Ioi R) (x.F.free s v)) = _ at hRight
  rw [hFree, map_zero] at hRight
  exact hRight.symm

private theorem ordered_collision_scalar_price {L a r K w R₀ : ℝ}
    (hL : 1 ≤ L) (ha : 0 < a) (hr : 1 ≤ r) (hCut : L^2 ≤ r)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (hR₀ : 0 ≤ R₀) (hRow : R₀ ≤ K*r) (m j : ℕ) :
    let k := 3*m+j+2
    (1+L*(2*a*r)+r^3)^m * R₀ * (1+a*r/4)^(-(k : ℝ)) * w ≤
      ((2+2*a)^m * K * (a/4)⁻¹^k * (L^m/(L^2)^j) * w) * r⁻¹ := by
  intro k
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hr₀ : 0 < r := zero_lt_one.trans_le hr
  have hrr : r ≤ r^3 := by
    simpa only [pow_one] using (pow_le_pow_right₀ hr (by decide : 1 ≤ 3))
  have hC : 0 ≤ (2+2*a)^m := by positivity
  have hOut : 1+L*(2*a*r)+r^3 ≤ (2+2*a)*L*r^3 := by
    have h₁ : 1 ≤ L*r^3 := one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hr)
    have h₂ : r^3 ≤ L*r^3 := le_mul_of_one_le_left (by positivity) hL
    have h₃ := mul_le_mul_of_nonneg_left hrr (show 0 ≤ L*(2*a) by positivity)
    nlinarith only [h₁, h₂, h₃]
  have hIn : (1+a*r/4)^(-(k : ℝ)) ≤ (a/4)⁻¹^k * r⁻¹^k := by
    have hh : a/4*r ≤ 1+a*r/4 := by linarith
    calc
      _ ≤ (a/4*r)^(-(k : ℝ)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hh (neg_nonpos.mpr (Nat.cast_nonneg k))
      _ = _ := by
        rw [Real.rpow_neg (by positivity), Real.rpow_natCast, mul_pow, mul_inv, inv_pow, inv_pow]
  have hPow : ((2+2*a)*L*r^3)^m = (2+2*a)^m * L^m * r^(3*m) := by
    rw [mul_pow, mul_pow, pow_mul]
  have hProd : r^(3*m) * r * r⁻¹^k = r⁻¹^j * r⁻¹ := by
    dsimp only [k]
    rw [pow_add _ (3*m+j), pow_add _ (3*m), inv_pow, ← div_eq_mul_inv, pow_two]
    field_simp [hr₀.ne']
  have hRatio : r⁻¹^j ≤ ((L^2)^j)⁻¹ := by
    rw [← inv_pow]
    exact pow_le_pow_left₀ (inv_nonneg.mpr hr₀.le) (inv_anti₀ (by positivity) hCut) j
  calc
    _ ≤ ((2+2*a)*L*r^3)^m * (K*r) * ((a/4)⁻¹^k * r⁻¹^k) * w := by
      gcongr
    _ = ((2+2*a)^m * K * (a/4)⁻¹^k * L^m * w) * (r⁻¹^j * r⁻¹) := by
      rw [hPow, ← hProd]
      ring
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      calc
        _ ≤ ((2+2*a)^m * K * (a/4)⁻¹^k * L^m * w) * (((L^2)^j)⁻¹ * r⁻¹) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hRatio (inv_nonneg.mpr hr₀.le)) (by positivity)
        _ = _ := by ring

/-- The hard collision contribution on the literal compensated orbit is zero
through the laboratory cutoff. Above it the full dyadic sum pays an arbitrary
inverse power of the cutoff from the incident energy moment. Both signed
free flights have their original times. The price is for the joint graph on
the original symmetric Lebesgue sectors. -/
theorem rareReturn_closing_incident_collision_sum (A : Shear c) (S : Sectors x.H)
    (hF : x.F = S.fock c.hbar) (B : WhiteBasis) {δ M L : ℝ}
    (hδ : 0 < δ) (hM : 0 ≤ M) (hL : 1 ≤ L)
    {g : Amp} (hg : Amplitude g)
    (hBand : ∀ k, ¬(δ/L ≤ ‖k‖ ∧ ‖k‖ ≤ M/L) → g k = 0)
    {opening : x.H.E}
    (hOpening : HasDerivAt (fun b : ℝ => A.W S B ((b : ℂ) • g) S.vac) opening 0)
    (d : Design c M₀) (F : Profiles) {a : ℝ} (ha : 0 < a) (start : ℝ)
    (hEdge : ∀ i : ℕ, scale i ≤ L^2 →
      (c.hbar/c.mass) * (2*(1+M)*rareReturn_annularLog δ L/L) <
        (scale i)^(-(1/3) : ℝ))
    (χ : ℕ → ℝ → ℝ) (V : ℕ → Op x.H) {K : ℝ} (hK : 0 ≤ K)
    (b t σ : ℝ) (m j : ℕ) :
    let k := 3*m+j+2
    let a₀ := c.mass*a
    let u := A.W S B ((b : ℂ) • g) S.vac - S.vac - (b : ℂ) • opening
    let C i := movingOrderedWait_collisionSandwich x d F a start i (χ i) (V i)
    (∀ i, ‖C i‖ ≤ K*scale i) →
    ∀ {v₀ z}, Graph (x.F.energy.power k) v₀ z →
    let v := x.F.free (t*σ) u
    (∀ i, L^2 < scale i → C i v = C i (x.F.free (t*σ) v₀)) →
    Summable (fun i => C i v) ∧
      (S.jointEnergy c.hbar 1).graphBound m
        ((x.F.scaling L).symm (x.F.free (t-t*σ) (∑' i, C i v)))
        (2*((2+2*a₀)^m * K * (a₀/4)⁻¹^k * (L^m/(L^2)^j) * ‖z‖)) := by
  intro k a₀ u C hC v₀ z hz v hHigh
  have hL₀ : 0 < L := zero_lt_one.trans_le hL
  have hMass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  have ha₀ : 0 < a₀ := mul_pos hMass ha
  let D := (x.F.scaling L).symm
  let U := translations x.F.charge c.hbar (-(t-t*σ), 0)
  let transport := unitaryOp (U.trans D)
  have hTransport (u : x.H.E) : transport u = D (x.F.free (t-t*σ) u) :=
    congrArg D (translations_time x.F _ u)
  let r (i : ℕ) := scale i
  let w (i : ℕ) := transport (C i v)
  let M := (2+2*a₀)^m * K * (a₀/4)⁻¹^k * (L^m/(L^2)^j) * ‖z‖
  have hM₀ : 0 ≤ M := by dsimp [M]; positivity
  have hFree : Graph (x.F.energy.power k) (x.F.free (t*σ) v₀) (x.F.free (t*σ) z) :=
    boundedPreserves (powerMeas _) (forwardBB _ _) hz
  have hRow (i : ℕ) : (S.jointEnergy c.hbar 1).graphBound m (w i) (M*(1/2 : ℝ)^i) := by
    by_cases hi : r i ≤ L^2
    · have h0 : C i v = 0 := rareReturn_closing_incident_collision_zero A S hF B hδ hM hL₀ hg
        hBand hOpening d F a start i (hEdge i hi) (χ i) (V i) b (t*σ)
      refine ⟨0, ?_, by rw [norm_zero]; positivity⟩
      simp only [w, h0, map_zero]
      exact graphMem.mpr (Submodule.zero_mem _)
    · obtain ⟨y, hy, hyN⟩ := rareReturn_closing_incident_collision_row_price S hF hL₀
        d F ha start i (χ i) (V i) (t-t*σ) m k hFree
      refine ⟨y, ?_, hyN.trans ?_⟩
      · change Graph _ (transport (C i v)) y
        rw [hHigh i (lt_of_not_ge hi), hTransport]
        exact hy
      change _ ≤ M * (1/2 : ℝ)^i
      have hNorm : ‖x.F.free (t*σ) z‖ = ‖z‖ := by
        rw [← translations_time x.F]
        exact (translations x.F.charge c.hbar (-(t*σ), 0)).norm_map z
      rw [hNorm]
      have hr : 1 ≤ r i := one_le_pow₀ (by norm_num)
      exact (ordered_collision_scalar_price hL ha₀ hr (le_of_not_ge hi) hK
        (norm_nonneg z) (norm_nonneg (C i)) (hC i) m j).trans_eq
          (by simp only [M, k, r, scale, inv_pow, one_div])
  choose y hy hyN using hRow
  have hCnorm (i : ℕ) : ‖C i v‖ ≤ M*(1/2 : ℝ)^i := by
    obtain ⟨q, hq, hqN⟩ := powerMono (S.joint_nonnegative c.quantum zero_le_one)
      (Nat.cast_nonneg m) (hy i)
    have h0 : w i = q := (powerZero _ _ _).mp hq
    have hNorm : ‖w i‖ = ‖C i v‖ := (U.trans D).norm_map _
    rw [← hNorm, h0]
    exact hqN.trans (hyN i)
  have hMajor := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)).mul_left M
  have hCsum := Summable.of_norm_bounded hMajor hCnorm
  have hWsum : Summable w := (hCsum.hasSum.mapL transport).summable
  have hYnorm : Summable (fun i => ‖y i‖) := hMajor.of_nonneg_of_le (fun _ => norm_nonneg _) hyN
  refine ⟨hCsum, ∑' i, y i, ?_, ?_⟩
  · have hGraph := rareReturn_graph_tsum (powerClosed _ _) hWsum hYnorm.of_norm hy
    rw [show (∑' i, w i) = transport (∑' i, C i v) from
      hWsum.hasSum.unique (hCsum.hasSum.mapL transport)] at hGraph
    simpa only [hTransport] using hGraph
  · refine (norm_tsum_le_tsum_norm hYnorm).trans
      ((hYnorm.tsum_le_tsum hyN hMajor).trans_eq ?_)
    rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num : 0 ≤ (1/2 : ℝ)) (by norm_num)]
    ring

end QG.Scalar.Fields
