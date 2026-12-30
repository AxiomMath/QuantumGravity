import QG.ScalarModel.Causal
import QG.Scalar.Geometry.Spacetime.ADMAlgebra
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The pointwise ADM cone and the signed velocities of the first-order wave system. The
curve estimates use the existing causal pieces. -/

noncomputable section

open Filter MeasureTheory Set Matrix
open scoped Topology Interval Matrix

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Geometry.ADM

/-- The spatial metric pairing, in coordinate vectors. -/
def admSpatialPair (h : Mat3) (u v : Axis → ℝ) : ℝ := u ⬝ᵥ (h *ᵥ v)

/-- The closed coordinate velocity ellipsoid based at the negative shift. -/
def admVelocities (h : Mat3) (N : ℝ) (V : Axis → ℝ) : Set (Axis → ℝ) :=
  {u | admSpatialPair h (u + V) (u + V) ≤ N ^ 2}

/-- The reconstructed ADM bilinear form completes the spatial square. -/
theorem adm_metricPair (h : Mat3) (N : ℝ) (V : Axis → ℝ) (hh : h.IsSymm) (v w : Four) :
    metricPair (assemble h N V) v w = -(N ^ 2) * v.1 * w.1 +
      admSpatialPair h ((fun j => v.2 j) + v.1 • V) ((fun j => w.2 j) + w.1 • V) := by
  let Y := h *ᵥ ((fun j => w.2 j) + w.1 • V)
  have he : (assemble h N V) *ᵥ at4 w =
      Fin.cases (-(N ^ 2) * w.1 + ∑ j, V j * Y j) Y := by
    rw [assemble_mulVec h N V hh (at4 w)]
    have hv : (fun j : Axis => at4 w j.succ + V j * at4 w 0) =
        (fun j => w.2 j) + w.1 • V := by
      funext j
      exact congrArg (w.2 j + ·) (mul_comm _ _)
    rw [hv]
    rfl
  have hm : metricPair (assemble h N V) v w = at4 v ⬝ᵥ ((assemble h N V) *ᵥ at4 w) := by
    simp only [metricPair, mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [hm, he, dotProduct, Fin.sum_univ_succ]
  change v.1 * (-(N ^ 2) * w.1 + ∑ j, V j * Y j) + ∑ j, v.2 j * Y j =
    -(N ^ 2) * v.1 * w.1 + admSpatialPair h ((fun j => v.2 j) + v.1 • V)
      ((fun j => w.2 j) + w.1 • V)
  simp only [admSpatialPair, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul,
    Finset.sum_add_distrib, mul_add, Finset.mul_sum, ← mul_assoc, Y]
  ring

/-- Positive-time tangents are metric causal exactly when their coordinate
velocity lies in the closed ADM ellipsoid. -/
theorem adm_metricPair_nonpos_iff_velocity (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.IsSymm) (v : Four) (ht : 0 < v.1) :
    metricPair (assemble h N V) v v ≤ 0 ↔
      (fun j => v.2 j / v.1) ∈ admVelocities h N V := by
  let u := (fun j => v.2 j / v.1) + V
  have he : (fun j => v.2 j) + v.1 • V = v.1 • u := by
    funext j
    change v.2 j + v.1 * V j = v.1 * (v.2 j / v.1 + V j)
    field_simp [ht.ne']
  rw [adm_metricPair h N V hh, he]
  change _ ↔ admSpatialPair h u u ≤ N ^ 2
  simp only [admSpatialPair, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  have hpos : 0 < v.1 ^ 2 := sq_pos_of_pos ht
  rw [show -(N ^ 2) * v.1 * v.1 + v.1 * (v.1 * (u ⬝ᵥ h *ᵥ u)) =
      v.1 ^ 2 * ((u ⬝ᵥ h *ᵥ u) - N ^ 2) by ring, ← mul_zero (v.1 ^ 2),
    mul_le_mul_iff_right₀ hpos, sub_nonpos]

/-- The symbol of the second-order wave operator in the coordinate conormal.
Its null directions have the two speeds appearing in the first-order system. -/
theorem adm_inverse_symbol (h : Mat3) (N : ℝ) (V : Axis → ℝ)
    (hh : h.PosDef) (hN : 0 < N) (d : Form4) :
    let n : Axis → ℝ := fun j => d j.succ
    d ⬝ᵥ ((assemble h N V)⁻¹ *ᵥ d) =
      admSpatialPair h⁻¹ n n - ((d 0 - V ⬝ᵥ n) / N) ^ 2 := by
  let n : Axis → ℝ := fun j => d j.succ
  let b := (d 0 - V ⬝ᵥ n) / N
  change d ⬝ᵥ ((assemble h N V)⁻¹ *ᵥ d) = admSpatialPair h⁻¹ n n - b ^ 2
  have he : (assemble h N V)⁻¹ *ᵥ d = Fin.cases (-b / N) (h⁻¹ *ᵥ n + (b / N) • V) := by
    rw [inv_assemble_mulVec h N V hh hN d]
    dsimp only
    funext j
    refine Fin.cases rfl (fun j => ?_) j
    change (h⁻¹ *ᵥ n) j + V j * b / N = (h⁻¹ *ᵥ n) j + b / N * V j
    ring
  rw [he]
  conv_lhs => rw [dotProduct, Fin.sum_univ_succ]
  change d 0 * (-b / N) + n ⬝ᵥ (h⁻¹ *ᵥ n + (b / N) • V) = _
  rw [dotProduct_add, dotProduct_smul, dotProduct_comm n V]
  simp only [admSpatialPair, smul_eq_mul, b]
  field_simp [hN.ne']
  ring

private theorem adm_quadratic_nonneg {h : Mat3} (hh : h.PosDef) (u : Axis → ℝ) :
    0 ≤ admSpatialPair h u u := by
  simpa only [star_trivial, admSpatialPair] using hh.posSemidef.dotProduct_mulVec_nonneg u

private theorem adm_quadratic_pos {h : Mat3} (hh : h.PosDef) {u : Axis → ℝ} (hu : u ≠ 0) :
    0 < admSpatialPair h u u := by
  simpa only [star_trivial, admSpatialPair] using hh.dotProduct_mulVec_pos hu

private theorem adm_pair_CauchySchwarz {h : Mat3} (hh : h.PosDef) (u v : Axis → ℝ) :
    admSpatialPair h u v ^ 2 ≤ admSpatialPair h u u * admSpatialPair h v v := by
  simpa only [star_trivial, pow_two, admSpatialPair] using hh.star_dotProduct_mulVec_mul_le u v

private theorem adm_inverse_vector {h : Mat3} (hh : h.PosDef) (n : Axis → ℝ) :
    h *ᵥ (h⁻¹ *ᵥ n) = n := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hh.det_pos.ne'), one_mulVec]

/-- The extremal directional speed relative to the shift. -/
def admDirectionalSpeed (h : Mat3) (N : ℝ) (n : Axis → ℝ) : ℝ :=
  N * Real.sqrt (admSpatialPair h⁻¹ n n)

/-- Both directional support inequalities for the reconstructed velocity
ellipsoid, for every coordinate conormal. -/
theorem adm_velocity_support {h : Mat3} {N : ℝ} {V : Axis → ℝ}
    (hh : h.PosDef) (hN : 0 ≤ N) (n : Axis → ℝ) {u : Axis → ℝ}
    (hu : u ∈ admVelocities h N V) :
    |n ⬝ᵥ u + n ⬝ᵥ V| ≤ admDirectionalSpeed h N n := by
  let w := h⁻¹ *ᵥ n
  have hw : h *ᵥ w = n := adm_inverse_vector hh n
  have hq : admSpatialPair h w w = admSpatialPair h⁻¹ n n := by
    rw [admSpatialPair, hw, dotProduct_comm]
    rfl
  have hpair : admSpatialPair h (u + V) w = n ⬝ᵥ u + n ⬝ᵥ V := by
    rw [admSpatialPair, hw, dotProduct_comm, dotProduct_add]
  have hb := adm_pair_CauchySchwarz hh (u + V) w
  rw [hpair, hq] at hb
  have hq' := hq ▸ adm_quadratic_nonneg hh w
  have hs := Real.sq_sqrt hq'
  have hbound := hb.trans (mul_le_mul_of_nonneg_right hu hq')
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hN (Real.sqrt_nonneg _))).mp
  rw [sq_abs, mul_pow, hs]
  exact hbound

/-- Both support planes are attained, including the zero conormal. -/
theorem adm_velocity_support_attained {h : Mat3} {N : ℝ} {V : Axis → ℝ}
    (hh : h.PosDef) (n : Axis → ℝ) :
    ∃ upper ∈ admVelocities h N V, ∃ lower ∈ admVelocities h N V,
      n ⬝ᵥ upper = -(n ⬝ᵥ V) + admDirectionalSpeed h N n ∧
      n ⬝ᵥ lower = -(n ⬝ᵥ V) - admDirectionalSpeed h N n := by
  by_cases hn : n = 0
  · refine ⟨-V, ?_, -V, ?_, ?_⟩
    · change admSpatialPair h (-V + V) (-V + V) ≤ N ^ 2
      simpa [admSpatialPair] using sq_nonneg N
    · change admSpatialPair h (-V + V) (-V + V) ≤ N ^ 2
      simpa [admSpatialPair] using sq_nonneg N
    · simp [hn, admDirectionalSpeed, admSpatialPair]
  let w := h⁻¹ *ᵥ n
  have hw : h *ᵥ w = n := adm_inverse_vector hh n
  have hw' : w ≠ 0 := fun hw' => hn (by simpa only [hw', mulVec_zero] using hw.symm)
  let s := Real.sqrt (admSpatialPair h⁻¹ n n)
  have hq : admSpatialPair h w w = admSpatialPair h⁻¹ n n := by
    rw [admSpatialPair, hw, dotProduct_comm]
    rfl
  have hs : 0 < s := Real.sqrt_pos.mpr (hq ▸ adm_quadratic_pos hh hw')
  have hsq : s ^ 2 = admSpatialPair h⁻¹ n n := Real.sq_sqrt (hq ▸ adm_quadratic_nonneg hh w)
  have hvel (r : ℝ) (hr : r ^ 2 = N ^ 2) : (r / s) • w - V ∈ admVelocities h N V := by
    change admSpatialPair h ((r / s) • w - V + V) ((r / s) • w - V + V) ≤ N ^ 2
    rw [sub_add_cancel]
    have he : admSpatialPair h ((r / s) • w) ((r / s) • w) = (r / s) ^ 2 * admSpatialPair h w w := by
      simp only [admSpatialPair, mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [he, hq, ← hsq, ← mul_pow, div_mul_cancel₀ _ hs.ne', hr]
  have hvalue (r : ℝ) : n ⬝ᵥ ((r / s) • w - V) = r * s - n ⬝ᵥ V := by
    rw [dotProduct_sub, dotProduct_smul]
    change r / s * admSpatialPair h⁻¹ n n - n ⬝ᵥ V = _
    rw [← hsq]
    field_simp [hs.ne']
  refine ⟨(N / s) • w - V, hvel N rfl, (-N / s) • w - V, hvel (-N) (neg_sq _), ?_, ?_⟩
  · rw [hvalue, admDirectionalSpeed]
    change N * s - n ⬝ᵥ V = -(n ⬝ᵥ V) + N * s
    ring
  · rw [hvalue, admDirectionalSpeed]
    change -N * s - n ⬝ᵥ V = -(n ⬝ᵥ V) - N * s
    ring

/-- Normal derivative, spatial gradient and undifferentiated field. -/
abbrev ADMFirstOrderState := ℝ × (Axis → ℝ) × ℝ

/-- The signed velocity symbol, with all derivatives on the left of the wave
equations. The shift term is `-n · V` on all three slots. -/
def admWaveSymbol (h : Mat3) (N : ℝ) (V n : Axis → ℝ)
    (U : ADMFirstOrderState) : ADMFirstOrderState :=
  (-(n ⬝ᵥ V) * U.1 - N * admSpatialPair h⁻¹ n U.2.1,
    (-(n ⬝ᵥ V)) • U.2.1 - (N * U.1) • n,
    -(n ⬝ᵥ V) * U.2.2)

/-- Polarized energy of one scalar wave block. -/
def admWaveEnergyPair (h : Mat3) (U Z : ADMFirstOrderState) : ℝ :=
  U.1 * Z.1 + admSpatialPair h⁻¹ U.2.1 Z.2.1 + U.2.2 * Z.2.2

/-- The directional wave symbol is symmetric for the ADM wave energy. -/
theorem adm_wave_symbol_symmetric {h : Mat3} (hh : h.PosDef) (N : ℝ) (V n : Axis → ℝ)
    (U Z : ADMFirstOrderState) :
    admWaveEnergyPair h U (admWaveSymbol h N V n Z) =
      admWaveEnergyPair h Z (admWaveSymbol h N V n U) := by
  have hs := isHermitian_iff_isSymm.mp hh.inv.1
  simp only [admWaveEnergyPair, admWaveSymbol, admSpatialPair, mulVec_sub, mulVec_smul,
    dotProduct_sub, dotProduct_smul, smul_eq_mul,
    hs.dotProduct_mulVec_comm (x := U.2.1) (y := n),
    hs.dotProduct_mulVec_comm (x := Z.2.1) (y := n),
    hs.dotProduct_mulVec_comm (x := Z.2.1) (y := U.2.1)]
  ring

private theorem adm_wave_cross_term {A : Mat3} (hA : A.PosDef) (n w : Axis → ℝ) (b : ℝ) :
    |2 * b * admSpatialPair A n w| ≤
      Real.sqrt (admSpatialPair A n n) * (b ^ 2 + admSpatialPair A w w) := by
  let a := Real.sqrt (admSpatialPair A n n)
  let r := Real.sqrt (admSpatialPair A w w)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have ha₂ : a ^ 2 = admSpatialPair A n n := Real.sq_sqrt (adm_quadratic_nonneg hA n)
  have hr₂ : r ^ 2 = admSpatialPair A w w := Real.sq_sqrt (adm_quadratic_nonneg hA w)
  have hp : |admSpatialPair A n w| ≤ a * r := by
    apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg ha hr)).mp
    rw [sq_abs, mul_pow, ha₂, hr₂]
    exact adm_pair_CauchySchwarz hA n w
  have hbr : 2 * |b| * r ≤ b ^ 2 + admSpatialPair A w w := by
    have hb := sq_nonneg (|b| - r)
    nlinarith only [hb, hr₂, sq_abs b]
  calc
    _ = 2 * |b| * |admSpatialPair A n w| := by rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2 : ℝ))]
    _ ≤ 2 * |b| * (a * r) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ = a * (2 * |b| * r) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hbr ha

/-- Directional energy flux lies between the two exact support velocities of
the causal ellipsoid times the ADM symmetrizer. -/
theorem adm_wave_flux_bound {h : Mat3} (hh : h.PosDef) {N : ℝ} (hN : 0 ≤ N)
    (V n : Axis → ℝ) (U : ADMFirstOrderState) :
    |admWaveEnergyPair h U (admWaveSymbol h N V n U) + (n ⬝ᵥ V) * admWaveEnergyPair h U U| ≤
      admDirectionalSpeed h N n * admWaveEnergyPair h U U := by
  have hs := isHermitian_iff_isSymm.mp hh.inv.1
  have he : admWaveEnergyPair h U (admWaveSymbol h N V n U) +
      (n ⬝ᵥ V) * admWaveEnergyPair h U U = -(N * (2 * U.1 * admSpatialPair h⁻¹ n U.2.1)) := by
    simp only [admWaveEnergyPair, admWaveSymbol, admSpatialPair, mulVec_sub, mulVec_smul,
      dotProduct_sub, dotProduct_smul, smul_eq_mul, hs.dotProduct_mulVec_comm (x := U.2.1) (y := n)]
    ring
  have hq := adm_wave_cross_term hh.inv n U.2.1 U.1
  have hrad := Real.sqrt_nonneg (admSpatialPair h⁻¹ n n)
  rw [he, abs_neg, abs_mul, abs_of_nonneg hN, admDirectionalSpeed,
    mul_assoc N (Real.sqrt (admSpatialPair h⁻¹ n n))]
  apply mul_le_mul_of_nonneg_left _ hN
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ hrad)
  dsimp [admWaveEnergyPair]
  nlinarith [sq_nonneg U.2.2]

/-- A boundary with normal velocity at most the lowest support-plane velocity
has a nonpositive outward contribution to the wave energy inequality. -/
theorem adm_wave_moving_boundary_flux {h : Mat3} (hh : h.PosDef) {N : ℝ} (hN : 0 ≤ N)
    (V n : Axis → ℝ) (U : ADMFirstOrderState) {v : ℝ}
    (hv : v ≤ -(n ⬝ᵥ V) - admDirectionalSpeed h N n) :
    v * admWaveEnergyPair h U U - admWaveEnergyPair h U (admWaveSymbol h N V n U) ≤ 0 := by
  have hE : 0 ≤ admWaveEnergyPair h U U := by
    unfold admWaveEnergyPair
    nlinarith only [sq_nonneg U.1, sq_nonneg U.2.2, adm_quadratic_nonneg hh.inv U.2.1]
  have hflux := (abs_le.mp (adm_wave_flux_bound hh hN V n U)).1
  have hb := mul_le_mul_of_nonneg_right hv hE
  rw [sub_mul, neg_mul] at hb
  linarith

/-- The undifferentiated component travels at the middle signed speed. -/
theorem adm_wave_middle_eigenvector (h : Mat3) (N : ℝ) (V n : Axis → ℝ) :
    admWaveSymbol h N V n (0, 0, 1) = (-(n ⬝ᵥ V)) • ((0, 0, 1) : ADMFirstOrderState) := by
  simp [admWaveSymbol, admSpatialPair]

/-- For a nonzero conormal the other two speeds are attained by the
longitudinal gradient and normal derivative modes. -/
theorem adm_wave_extreme_eigenvectors {h : Mat3} (hh : h.PosDef) (N : ℝ)
    (V n : Axis → ℝ) (hn : n ≠ 0) :
    let s := Real.sqrt (admSpatialPair h⁻¹ n n)
    admWaveSymbol h N V n (s, -n, 0) =
        (-(n ⬝ᵥ V) + admDirectionalSpeed h N n) • ((s, -n, 0) : ADMFirstOrderState) ∧
      admWaveSymbol h N V n (s, n, 0) =
        (-(n ⬝ᵥ V) - admDirectionalSpeed h N n) • ((s, n, 0) : ADMFirstOrderState) := by
  let s := Real.sqrt (admSpatialPair h⁻¹ n n)
  change admWaveSymbol h N V n (s, -n, 0) = _ ∧ admWaveSymbol h N V n (s, n, 0) = _
  have hsq := Real.sq_sqrt (adm_quadratic_pos hh.inv hn).le
  change s ^ 2 = admSpatialPair h⁻¹ n n at hsq
  have hneg : admSpatialPair h⁻¹ n (-n) = -admSpatialPair h⁻¹ n n := by
    rw [admSpatialPair, mulVec_neg, dotProduct_neg]
    rfl
  constructor <;> apply Prod.ext
  · change -(n ⬝ᵥ V) * s - N * admSpatialPair h⁻¹ n (-n) = (-(n ⬝ᵥ V) + N * s) * s
    rw [hneg, ← hsq]
    ring
  · apply Prod.ext
    · funext j
      change -(n ⬝ᵥ V) * (-n j) - N * s * n j = (-(n ⬝ᵥ V) + N * s) * (-n j)
      ring
    · change -(n ⬝ᵥ V) * 0 = (-(n ⬝ᵥ V) + N * s) * 0
      ring
  · change -(n ⬝ᵥ V) * s - N * admSpatialPair h⁻¹ n n = (-(n ⬝ᵥ V) - N * s) * s
    rw [← hsq]
    ring
  · apply Prod.ext
    · funext j
      change -(n ⬝ᵥ V) * n j - N * s * n j = (-(n ⬝ᵥ V) - N * s) * n j
      ring
    · change -(n ⬝ᵥ V) * 0 = (-(n ⬝ᵥ V) - N * s) * 0
      ring

/-- Pointwise speed bound from a uniform lapse, shift and spatial ellipticity
bound. The zero-time tangent is included. -/
theorem adm_tangent_speed {h : Mat3} {N Nmax κ B : ℝ} {V : Space3}
    (hh : h.IsSymm) (hN : 0 ≤ N) (hNmax : N ≤ Nmax) (hκ : 0 < κ)
    (hB : ‖V‖ ≤ B)
    (hcoer : ∀ u : Space3, (κ * ‖u‖) ^ 2 ≤ admSpatialPair h (fun j => u j) (fun j => u j))
    {v : Four} (ht : 0 ≤ v.1)
    (hv : metricPair (assemble h N (fun j => V j)) v v ≤ 0) :
    ‖v.2‖ ≤ (Nmax / κ + B) * v.1 := by
  let u := v.2 + v.1 • V
  rw [adm_metricPair h N (fun j => V j) hh] at hv
  change -(N ^ 2) * v.1 * v.1 + admSpatialPair h (fun j => u j) (fun j => u j) ≤ 0 at hv
  have hu := hcoer u
  have hu₀ : κ * ‖u‖ ≤ N * v.1 := by
    apply (sq_le_sq₀ (mul_nonneg hκ.le (norm_nonneg _)) (mul_nonneg hN ht)).mp
    rw [mul_pow]
    nlinarith only [hu, hv]
  have hn : ‖u‖ ≤ (Nmax / κ) * v.1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hκ, mul_comm ‖u‖]
    exact hu₀.trans (mul_le_mul_of_nonneg_right hNmax ht)
  calc
    ‖v.2‖ = ‖u - v.1 • V‖ := by dsimp only [u]; rw [add_sub_cancel_right]
    _ ≤ ‖u‖ + ‖v.1 • V‖ := norm_sub_le _ _
    _ = ‖u‖ + ‖V‖ * v.1 := by rw [norm_smul, Real.norm_of_nonneg ht, mul_comm v.1]
    _ ≤ (Nmax / κ + B) * v.1 := by
      rw [add_mul]
      exact add_le_add hn (mul_le_mul_of_nonneg_right hB ht)

private theorem causalPiece_of_speed {g : Metric4} {I : Set ℝ} {C : ℝ} {p q : Four}
    (hlocal : ∀ z : Four, z.1 ∈ I → ∀ v : Four, 0 ≤ v.1 → metricPair (g z) v v ≤ 0 →
      ‖v.2‖ ≤ C * v.1) (hpq : causalPiece g I p q) :
    p.1 ≤ q.1 ∧ ‖q.2 - p.2‖ ≤ C * (q.1 - p.1) := by
  obtain ⟨f, h0, h1, hf, hcone⟩ := hpq
  let b : ℝ → ℝ := fun t => (deriv f t).1
  let w : ℝ → Space3 := fun t => (deriv f t).2
  have hb : Continuous b := hf.continuous_deriv_one.fst
  have hw : Continuous w := hf.continuous_deriv_one.snd
  have hdiff (t : ℝ) := (hf.differentiable one_ne_zero t).hasDerivAt
  have htime : (∫ t in (0 : ℝ)..1, b t) = q.1 - p.1 := by
    rw [← h0, ← h1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hdiff t).fst) (hb.intervalIntegrable 0 1)
  have hspace : (∫ t in (0 : ℝ)..1, w t) = q.2 - p.2 := by
    rw [← h0, ← h1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => (hdiff t).snd) (hw.intervalIntegrable 0 1)
  have hle : (0 : ℝ) ≤ 1 := zero_le_one
  constructor
  · apply sub_nonneg.mp
    rw [← htime]
    exact intervalIntegral.integral_nonneg hle (fun t ht => (hcone t ht).2.1)
  · rw [← hspace, ← htime, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm hle).trans ?_
    refine intervalIntegral.integral_mono_on hle (hw.norm.intervalIntegrable 0 1)
      ((continuous_const.mul hb).intervalIntegrable 0 1) (fun t ht => ?_)
    exact hlocal (f t) (hcone t ht).1 (deriv f t) (hcone t ht).2.1 (hcone t ht).2.2

/-- An ambient coordinate speed bound for the existing causal relation. -/
theorem reaches_of_speed_bound {g : Metric4} {I : Set ℝ} {C : ℝ} {p q : Four}
    (hlocal : ∀ z : Four, z.1 ∈ I → ∀ v : Four, 0 ≤ v.1 → metricPair (g z) v v ≤ 0 →
      ‖v.2‖ ≤ C * v.1) (hpq : Reaches g I p q) :
    p.1 ≤ q.1 ∧ ‖q.2 - p.2‖ ≤ C * (q.1 - p.1) := by
  induction hpq with
  | refl => simp
  | @tail q r _ hqr ih =>
    obtain ⟨ht, hqr⟩ := causalPiece_of_speed hlocal hqr
    refine ⟨ih.1.trans ht, ?_⟩
    calc
      ‖r.2 - p.2‖ = ‖(r.2 - q.2) + (q.2 - p.2)‖ := congrArg norm (by abel)
      _ ≤ ‖r.2 - q.2‖ + ‖q.2 - p.2‖ := norm_add_le _ _
      _ ≤ C * (r.1 - q.1) + C * (q.1 - p.1) := add_le_add hqr ih.2
      _ = C * (r.1 - p.1) := by ring

/-- ADM specialization of the reachability bound, with the lapse, shift and
spatial ellipticity uniform on the given strip. -/
theorem reaches_ADM_speed_bound {g : Metric4} {I : Set ℝ}
    {h : Four → Mat3} {N : Four → ℝ} {V : Four → Space3} {Nmax κ B : ℝ} {p q : Four}
    (hκ : 0 < κ)
    (hmetric : ∀ z : Four, z.1 ∈ I → g z = assemble (h z) (N z) (fun j => V z j))
    (hcoeff : ∀ z : Four, z.1 ∈ I → (h z).IsSymm ∧ 0 ≤ N z ∧ N z ≤ Nmax ∧ ‖V z‖ ≤ B ∧
      ∀ u : Space3, (κ * ‖u‖) ^ 2 ≤ admSpatialPair (h z) (fun j => u j) (fun j => u j))
    (hpq : Reaches g I p q) :
    p.1 ≤ q.1 ∧ ‖q.2 - p.2‖ ≤ (Nmax / κ + B) * (q.1 - p.1) := by
  refine reaches_of_speed_bound (fun z hz v ht hv => ?_) hpq
  obtain ⟨hs, hN, hNmax, hB, hcoer⟩ := hcoeff z hz
  rw [hmetric z hz] at hv
  exact adm_tangent_speed hs hN hNmax hκ hB hcoer ht hv

end QG.Scalar.Fields
