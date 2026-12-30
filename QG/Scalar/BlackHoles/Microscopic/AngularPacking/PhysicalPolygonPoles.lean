import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonMirror
import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonScale

/-! Fixed body poles and their uniform transverse bound on the actual
shifted TT legs of the Volume V carrier. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Classical InnerProductSpace Matrix Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonPoles

open QG.Canonical.PolygonView
open PhysicalPolygonGauge (normalize patchMargin patchMargin_pos)
open private vec vec_coord centerHead centerLegs raw_center
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonGauge

private def bodyVector : Order :=
  Fin.snoc (fun k : Fin 15 => if k.val = 1 ∨ k.val = 2 then vec 1 0 0 else vec 0 1 0)
    (vec 2 (-115) 0)

private theorem bodyVector_nonzero (j : Fin 16) : bodyVector j ≠ 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · intro h
    rw [bodyVector, Fin.snoc_last] at h
    have h0 := congrArg (fun v : Space3 => v 0) h
    norm_num [vec_coord] at h0
  · simp only [bodyVector, Fin.snoc_castSucc]
    split_ifs
    · intro h
      have h0 := congrArg (fun v : Space3 => v 0) h
      norm_num [vec_coord] at h0
    · intro h
      have h1 := congrArg (fun v : Space3 => v 1) h
      norm_num [vec_coord] at h1

/-- One fixed unit polarizing vector for each leg, shared by both charts. -/
def pole (_ : Shape41) (j : Fin 16) : Space3 := unit (bodyVector j)

theorem pole_norm (z : Shape41) (j : Fin 16) : ‖pole z j‖ = 1 := by
  rw [pole, QG.Canonical.PolygonView.unit, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_nonneg (norm_nonneg _),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr (bodyVector_nonzero j))]

theorem pole_reflected (z : Shape41) (j : Fin 16) :
    pole (PhysicalPolygonMirror.mirror z) j = pole z j ∨
      pole (PhysicalPolygonMirror.mirror z) j = -pole z j :=
  Or.inl rfl

private theorem inner_vec (a b c d e f : ℝ) :
    ⟪vec a b c, vec d e f⟫_ℝ = a * d + b * e + c * f := by
  simp [PiLp.inner_apply, Fin.sum_univ_three, vec_coord, mul_comm, add_assoc]

private theorem inner_bodyVector (j : Fin 16) :
    ⟪centerLegs j, bodyVector j⟫_ℝ = 0 := by
  refine Fin.lastCases ?_ (fun k => ?_) j
  · rw [centerLegs, bodyVector, Fin.snoc_last, Fin.snoc_last]
    norm_num [inner_vec]
  · simp only [centerLegs, bodyVector, Fin.snoc_castSucc, centerHead]
    by_cases h1 : k.val = 1
    · simp [h1, inner_vec]
    · by_cases h2 : k.val = 2 <;> simp [h1, h2, inner_vec]

theorem center_inner_pole (j : Fin 16) :
    ⟪normalize PhysicalPolygonGauge.center j, pole PhysicalPolygonGauge.center j⟫_ℝ = 0 := by
  rw [PhysicalPolygonGauge.normalize, Pi.smul_apply, raw_center, pole, QG.Canonical.PolygonView.unit,
    real_inner_smul_left, real_inner_smul_right, inner_bodyVector, mul_zero, mul_zero]

private def transverseCore : Set Shape41 :=
  PhysicalPolygonGauge.patch ∩ {z | ∀ j, |⟪normalize z j, pole z j⟫_ℝ| < patchMargin / 4}

private theorem transverseCore_open : IsOpen transverseCore := by
  have h (j : Fin 16) : Continuous (fun z => |⟪normalize z j, pole z j⟫_ℝ|) :=
    (((continuous_apply j).comp PhysicalPolygonGauge.continuous_normalize).inner
      continuous_const).abs
  unfold transverseCore
  simp only [Set.ofPred_forall]
  exact PhysicalPolygonGauge.patch_open.inter
    (isOpen_iInter_of_finite fun j => isOpen_lt (h j) continuous_const)

/-- The positive gauge patch on which every pole has a transverse margin. -/
def positivePatch : Set Shape41 := transverseCore ∩ {z | 0 < z 0}

theorem positivePatch_open : IsOpen positivePatch :=
  transverseCore_open.inter (isOpen_lt continuous_const (continuous_apply 0))

theorem positivePatch_subset : positivePatch ⊆ PhysicalPolygonMirror.positivePatch :=
  fun _ hz => ⟨hz.1.1, hz.2⟩

theorem positivePatch_axis_pos {z : Shape41} (hz : z ∈ positivePatch) : 0 < z 0 :=
  hz.2

theorem positivePatch_nonempty : positivePatch.Nonempty := by
  let z := PhysicalPolygonGauge.center
  have hc : z ∈ transverseCore :=
    ⟨PhysicalPolygonGauge.center_mem_marginPatch, fun j => by
      rw [center_inner_pole j, abs_zero]
      exact div_pos patchMargin_pos (by norm_num)⟩
  have hc0 : z 0 = 0 := by
    change centerLegs (1 : Fin 15).castSucc 0 = 0
    rw [centerLegs, Fin.snoc_castSucc]
    rfl
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.mp transverseCore_open z hc
  let y := z + (Pi.single 0 (ε / 2) : Shape41)
  refine ⟨y, hsub ?_, ?_⟩
  · rw [Metric.mem_ball, dist_eq_norm, show y - z = Pi.single 0 (ε / 2) by
      dsimp [y]; abel, Pi.norm_single, Real.norm_eq_abs, abs_of_pos (half_pos hε)]
    linarith
  · change 0 < y 0
    rw [show y 0 = z 0 + ε / 2 from by simp [y], hc0, zero_add]
    exact half_pos hε

/-- The signed patch used by the physical chart. -/
def patch : Set Shape41 := PhysicalPolygonMirror.pairedPatch positivePatch

theorem patch_open : IsOpen patch := PhysicalPolygonMirror.pairedPatch_open positivePatch_open

theorem patch_nonempty : patch.Nonempty :=
  positivePatch_nonempty.mono (fun _ hz => Or.inl hz)

private theorem shape_of_positive {z : Shape41} (hz : 0 < z 0) :
    PhysicalPolygonMirror.shape z = normalize z := by
  have hi : PhysicalPolygonMirror.isMirror z = false := by
    simp [PhysicalPolygonMirror.isMirror, hz.ne', not_lt_of_ge hz.le]
  simp [PhysicalPolygonMirror.shape, PhysicalPolygonMirror.unsigned, hi]

private theorem normalize_bounds {z : Shape41} (hz : z ∈ positivePatch) :
    (∑ j, ‖normalize z j‖) = 1 ∧
    (∀ j, patchMargin ≤ ‖normalize z j‖) ∧
    (∀ j : Fin 15, ‖normalize z j.castSucc‖ + patchMargin ≤ ‖normalize z j.succ‖) ∧
    (∀ j, |⟪normalize z j, pole z j⟫_ℝ| ≤ patchMargin / 4) := by
  have hg : PhysicalPolygonGauge.HasMargins patchMargin (normalize z) := hz.1.1
  exact ⟨PhysicalPolygonGauge.normalize_perimeter z, fun j => (hg.1 j).le,
    fun j => by
      have h := hg.2.1 j
      change patchMargin < ‖normalize z j.succ‖ - ‖normalize z j.castSucc‖ at h
      linarith only [h],
    fun j => (hz.1.2 j).le⟩

theorem patch_shape_bounds {z : Shape41} (hz : z ∈ patch) :
    (∑ j, ‖PhysicalPolygonMirror.shape z j‖) = 1 ∧
    (∀ j, patchMargin ≤ ‖PhysicalPolygonMirror.shape z j‖) ∧
    (∀ j : Fin 15, ‖PhysicalPolygonMirror.shape z j.castSucc‖ + patchMargin ≤
      ‖PhysicalPolygonMirror.shape z j.succ‖) ∧
    (∀ j, |⟪PhysicalPolygonMirror.shape z j, pole z j⟫_ℝ| ≤ patchMargin / 4) := by
  rcases hz with hz | hz
  · rw [shape_of_positive (positivePatch_axis_pos hz)]
    exact normalize_bounds hz
  · have hp : -z ∈ positivePatch := hz
    have hm : PhysicalPolygonMirror.mirror (-z) = z := by
      rw [PhysicalPolygonMirror.mirror_eq_neg (positivePatch_axis_pos hp).ne', neg_neg]
    rw [← hm, PhysicalPolygonMirror.shape_mirror, shape_of_positive (positivePatch_axis_pos hp)]
    simp only [Pi.neg_apply, norm_neg, inner_neg_left, abs_neg]
    exact normalize_bounds hp

private theorem inner_eq_dot (v u : Space3) : ⟪v,u⟫_ℝ = v ⬝ᵥ u := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private theorem rotate_inner {g : Mat3} (hg : spinFrame g) (v u : Space3) :
    ⟪rotate g v, rotate g u⟫_ℝ = ⟪v,u⟫_ℝ := by
  simp only [inner_eq_dot, rotate]
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec,
    hg.1, Matrix.one_mulVec]

private theorem rotate_norm {g : Mat3} (hg : spinFrame g) (v : Space3) :
    ‖rotate g v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  simpa only [real_inner_self_eq_norm_sq] using rotate_inner hg v v

/-- Quantitative transversality of the projected body pole with the
actual physical legs, uniformly in the frame, polygon and row. -/
theorem transverse_bound {a : Row} {ρ : ℝ} (hz : a.shape ∈ patch) (hg : spinFrame a.frame)
    (hρ : 0 < ρ) (hc : ‖PhysicalPolygonScale.center a‖ ≤ ρ * patchMargin / 4) (j : Fin 16) :
    let k := legs (PhysicalPolygonMirror.shape a.shape) a ρ j
    let u := rotate a.frame (pole a.shape j)
    (1 / 3 : ℝ) ≤ ‖u - (⟪k,u⟫_ℝ / ‖k‖^2) • k‖ := by
  let w := rotate a.frame (PhysicalPolygonMirror.shape a.shape j)
  let u := rotate a.frame (pole a.shape j)
  let k := legs (PhysicalPolygonMirror.shape a.shape) a ρ j
  let c := PhysicalPolygonScale.center a
  change (1 / 3 : ℝ) ≤ ‖u - (⟪k,u⟫_ℝ / ‖k‖^2) • k‖
  have hk : k = c + ρ • w := rfl
  have hu : ‖u‖ = 1 := (rotate_norm hg _).trans (pole_norm _ _)
  have hw : patchMargin ≤ ‖w‖ :=
    (patch_shape_bounds hz).2.1 j |>.trans_eq (rotate_norm hg _).symm
  have hwu : |⟪w,u⟫_ℝ| ≤ patchMargin / 4 := by
    change |⟪rotate a.frame _, rotate a.frame _⟫_ℝ| ≤ _
    rw [rotate_inner hg]
    exact (patch_shape_bounds hz).2.2.2 j
  have hcu : |⟪c,u⟫_ℝ| ≤ ‖c‖ := by
    simpa only [hu, mul_one] using abs_real_inner_le_norm c u
  have hinner : |⟪k,u⟫_ℝ| ≤ ρ * patchMargin / 2 := by
    rw [hk, inner_add_left, real_inner_smul_left]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_of_pos hρ]
    have h := mul_le_mul_of_nonneg_left hwu hρ.le
    linarith only [h, hcu, hc]
  have hlen : 3 * (ρ * patchMargin) / 4 ≤ ‖k‖ := by
    have h := norm_sub_norm_le (ρ • w) k
    rw [show ρ • w - k = -c by rw [hk]; abel, norm_neg, norm_smul,
      Real.norm_of_nonneg hρ.le] at h
    have hm := mul_le_mul_of_nonneg_left hw hρ.le
    linarith only [h, hm, hc]
  have hk₀ : 0 < ‖k‖ :=
    (by positivity [patchMargin_pos] : 0 < 3 * (ρ * patchMargin) / 4).trans_le hlen
  have hquot : |⟪k,u⟫_ℝ| / ‖k‖ ≤ 2 / 3 := by
    apply (div_le_iff₀ hk₀).2
    linarith only [hinner, hlen]
  have hproj : ‖(⟪k,u⟫_ℝ / ‖k‖^2) • k‖ = |⟪k,u⟫_ℝ| / ‖k‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hk₀ 2)]
    field_simp
  have htri := norm_sub_norm_le u ((⟪k,u⟫_ℝ / ‖k‖^2) • k)
  rw [hu, hproj] at htri
  linarith only [htri, hquot]

/-- The same margin holds at the unique positive energy-matching scale. -/
theorem scale_transverse_bound {a : Row} (hz : a.shape ∈ patch)
    (h : PhysicalPolygonScale.Margins (PhysicalPolygonMirror.shape a.shape) a patchMargin patchMargin)
    (j : Fin 16) :
    let k := legs (PhysicalPolygonMirror.shape a.shape) a
      (PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a) j
    let u := rotate a.frame (pole a.shape j)
    (1 / 3 : ℝ) ≤ ‖u - (⟪k,u⟫_ℝ / ‖k‖^2) • k‖ := by
  have hs : PhysicalPolygonScale.energy a / 2 ≤
      PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a := by
    linarith only [(PhysicalPolygonScale.scale_bounds h).1, h.momentum]
  have hc : ‖PhysicalPolygonScale.center a‖ ≤
      PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a * patchMargin / 4 := by
    have hm := mul_le_mul_of_nonneg_right hs patchMargin_pos.le
    linarith only [h.centerNorm, hm]
  exact transverse_bound hz h.frame ((half_pos h.energyPos).trans_le hs) hc j

theorem transverse {a : Row} (hz : a.shape ∈ patch)
    (h : PhysicalPolygonScale.Margins (PhysicalPolygonMirror.shape a.shape) a patchMargin patchMargin)
    (j : Fin 16) :
    let k := legs (PhysicalPolygonMirror.shape a.shape) a
      (PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a) j
    let u := rotate a.frame (pole a.shape j)
    u - (⟪k,u⟫_ℝ / ‖k‖^2) • k ≠ 0 := by
  have hp := scale_transverse_bound hz h j
  dsimp only at hp ⊢
  intro he
  rw [he, norm_zero] at hp
  norm_num at hp

/-- The same poles give the literal chart transversality condition on
every row in the canonical live windows at sufficiently large dyads. -/
theorem eventually_live_transverse {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ n : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = n →
      ∀ a : Row, a.shape ∈ patch → spinFrame a.frame →
      a.energy ∈ Icc (reserve l.val / 2) (2 * reserve l.val) →
      ‖a.momentum‖ ≤ r l.val.1 ^ (3 / 4 : ℝ) →
      ‖a.scalar‖ ≤ 2 * r l.val.1 ^ (11 / 20 : ℝ) → ∀ j,
      let k := legs (PhysicalPolygonMirror.shape a.shape) a
        (PhysicalPolygonScale.scale (PhysicalPolygonMirror.shape a.shape) a) j
      let u := rotate a.frame (pole a.shape j)
      u - (⟪k,u⟫_ℝ / ‖k‖^2) • k ≠ 0 := by
  filter_upwards [PhysicalPolygonScale.eventually_live_row_bounds (B := B)
    patchMargin patchMargin patchMargin_pos patchMargin_pos] with n hn l hl a hz hg hE hP hξ j
  obtain ⟨hD, hM, hc, hcg, _⟩ := hn l hl a hE hP hξ
  obtain ⟨hN, hL, hG, _⟩ := patch_shape_bounds hz
  exact transverse hz ⟨hg, hN, patchMargin_pos, patchMargin_pos, hL, hG, hD, hM, hc, hcg⟩ j

end QG.Scalar.Microscopic.PhysicalPolygonPoles
