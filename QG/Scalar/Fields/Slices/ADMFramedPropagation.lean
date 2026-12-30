import QG.Scalar.Fields.Slices.ADMFramedEnergy
import QG.Scalar.Fields.Reconstruction.WaveBallSupport

/-! Rough signed support of the exact framed ADM system. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff InnerProductSpace Matrix Topology

namespace QG.Scalar.Fields
open ScalarModel
namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {K : Set Four}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- The directional flux of the total geometric energy is at most the
velocity radius times Euclidean conormal length times the same energy. -/
theorem abs_admWaveSystemFlux_le_speed {h : Mat3} (hh : h.PosDef) {N₀ L : ℝ} (hN : 0 ≤ N₀)
    (hL : 0 < L) (V₀ : Axis → ℝ) {u : ι → ADMFirstOrderState}
    (hSpeed : ∀ v : Space3, (fun j => v j) ∈ admVelocities h N₀ V₀ → ‖v‖ ≤ L)
    (n : Space3) :
    |∑ k, ⟪n, axis k⟫_ℝ * admWaveSystemFlux h N₀ V₀ u k| ≤ L * ‖n‖ * admWaveSystemEnergy h u := by
  let T : Space3 →L[ℝ] Space3 := L⁻¹ • ContinuousLinearMap.id ℝ Space3
  have hT (v : Space3) (hv : (fun j => v j) ∈ admVelocities h N₀ V₀) : ‖T (v-0)‖ ≤ 1 := by
    simp only [T, sub_zero, _root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hL)]
    exact (inv_mul_le_iff₀ hL).mpr (by simpa using hSpeed v hv)
  have hleft (m : Space3) :
      -(∑ k, ⟪m, axis k⟫_ℝ * admWaveSystemFlux h N₀ V₀ u k) ≤
        L * ‖m‖ * admWaveSystemEnergy h u := by
    have hflux := admWaveSystemFlux_ellipsoid hh hN V₀ u T 0 m hT
    simp only [map_zero, inner_zero_right, zero_mul, zero_sub, T, _root_.smul_apply,
      ContinuousLinearMap.id_apply, real_inner_smul_right] at hflux
    have hf : (∑ k, (L⁻¹ * ⟪m, axis k⟫_ℝ) * admWaveSystemFlux h N₀ V₀ u k) =
        L⁻¹ * ∑ k, ⟪m, axis k⟫_ℝ * admWaveSystemFlux h N₀ V₀ u k := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hf, ← mul_neg] at hflux
    simpa only [mul_assoc] using (inv_mul_le_iff₀ hL).mp hflux
  exact abs_le.mpr ⟨neg_le.mp (hleft n), by
    simpa only [norm_neg, inner_neg_left, neg_mul, Finset.sum_neg_distrib, neg_neg] using hleft (-n)⟩

/-- The geometric principal block in symmetric coordinates. -/
def coupledPrincipal (A : ADMCompactExtension G N V K) (k : Axis) (p : Four) :
    Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ :=
  admFrameSystemPrincipal (A.frame p) (A.lapse p) (A.shift p) (fun j => axis k j)


/-- The full lower matrix of the block system with a supplied coupling. -/
def coupledLower (A : ADMCompactExtension G N V K)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4) (p : Four) :
    Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ :=
  Matrix.of fun i j => (if i.1 = j.1 then
    admFrameLower A.metric A.frame A.lapse A.shift p i.2 j.2 else 0) + C i j p

omit [Fintype ι] in
theorem coupledPrincipal_smooth (A : ADMCompactExtension G N V K)
    (k : Axis) (i j : ι × ADMWaveSlot) :
    ContDiff ℝ ∞ (fun q => A.coupledPrincipal k q i j) := by
  by_cases h : i.1 = j.1
  · simp only [coupledPrincipal, admFrameSystemPrincipal, Matrix.of_apply, ite_eq_left h]
    exact contDiffOn_univ.mp (admFramePrincipal_contDiffOn
      (fun a b => (A.frame_smooth a b).contDiffOn) A.lapse_smooth.contDiffOn
      (fun a => (A.shift_smooth a).contDiffOn) (fun l => axis k l) i.2 j.2)
  · simp [coupledPrincipal, admFrameSystemPrincipal, h, contDiff_const]

/-- A smooth compact coupling has a uniform bulk bound on the full
spatial Lebesgue slice, on every time and for every frame entry. -/
theorem coupledBulk_bounded (A : ADMCompactExtension G N V K)
    (C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4)
    (hC : ∀ i j, Continuous (C i j)) (hCK : ∀ i j, HasCompactSupport (C i j)) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ q i j, |framedWaveBulk A.coupledPrincipal (A.coupledLower C) q i j| ≤ M := by
  let flat (i j : ι × ADMWaveSlot) : ℝ :=
    2 * (if i.1 = j.1 then admFlatLower i.2 j.2 else 0)
  let delta (i j : ι × ADMWaveSlot) (q : Four) :=
    framedWaveBulk A.coupledPrincipal (A.coupledLower C) q i j - flat i j
  have hL (i j : ι × ADMWaveSlot) : Continuous (fun q => A.coupledLower C q i j) := by
    unfold coupledLower
    simp only [Matrix.of_apply]
    apply Continuous.add _ (hC i j)
    split
    · simpa only [A.scalarWaveSystem_lower] using (A.scalarWaveSystem_lower_smooth i.2 j.2).continuous
    · exact continuous_const
  have hc (i j : ι × ADMWaveSlot) : Continuous (delta i j) := by
    apply Continuous.sub _ continuous_const
    unfold framedWaveBulk
    exact (continuous_const.mul (hL i j)).add (continuous_finsetSum _ fun k _ =>
      (((A.coupledPrincipal_smooth k i j).fderiv_right (m := ∞) (by simp)).clm_apply
        (contDiff_const (c := unit4 k.succ))).continuous)
  have hd (q : Four) (hq : q ∉ A.region) (k : Axis) (i j : ι × ADMWaveSlot) :
      d4 (fun p => A.coupledPrincipal k p i j) k.succ q = 0 := by
    have hn : (fun p => A.coupledPrincipal k p i j) =ᶠ[𝓝 q]
        fun _ => admFrameSystemPrincipal (ι := ι) 1 1 0 (fun l => axis k l) i j := by
      filter_upwards [A.compact.isClosed.isOpen_compl.mem_nhds hq] with p hp
      obtain ⟨_,hN,hV⟩ := A.outside p hp
      simp [coupledPrincipal, A.frame_outside hp, hN, hV]
    rw [d4, hn.fderiv_eq, (hasFDerivAt_const (x := q) (c :=
      admFrameSystemPrincipal (ι := ι) 1 1 0 (fun l => axis k l) i j)).fderiv]
    rfl
  have hK (i j : ι × ADMWaveSlot) : HasCompactSupport (delta i j) := by
    refine HasCompactSupport.intro (A.compact.union (hCK i j)) ?_
    intro q hq
    simp only [mem_union, not_or] at hq
    simp only [delta, flat, framedWaveBulk, coupledLower, Matrix.of_apply,
      lower_eq_flat_outside A hq.1, image_eq_zero_of_notMem_tsupport hq.2,
      add_zero, hd q hq.1,
      Finset.sum_const_zero, sub_self]
  choose M hM using fun i j => (hc i j).bounded_above_of_compact_support (hK i j)
  let U (i j : ι × ADMWaveSlot) := |flat i j| + max 0 (M i j)
  have hU (i j : ι × ADMWaveSlot) : 0 ≤ U i j :=
    add_nonneg (abs_nonneg _) (le_max_left _ _)
  refine ⟨∑ i, ∑ j, U i j, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hU i j, ?_⟩
  intro q i j
  have h : framedWaveBulk A.coupledPrincipal (A.coupledLower C) q i j = flat i j + delta i j q := by
    unfold delta
    ring
  rw [h]
  calc
    |flat i j + delta i j q| ≤ |flat i j| + |delta i j q| := abs_add_le ..
    _ ≤ U i j := add_le_add_right ((hM i j q).trans (le_max_right _ _)) _
    _ ≤ ∑ i, ∑ j, U i j :=
      (Finset.single_le_sum (fun k _ => hU i k) (Finset.mem_univ j)).trans
        (Finset.single_le_sum (fun l _ => Finset.sum_nonneg fun k _ => hU l k) (Finset.mem_univ i))

/-- Signed rough finite propagation of any smooth solution in the ADM frame.
Only a pointwise entry bound on the bulk coefficients is required. -/
theorem framed_state_zero_outside_ball (A : ADMCompactExtension G N V K)
    (B : Four → Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ)
    {z : Four → (ι × ADMWaveSlot) → ℝ} {lo a b hi L R M : ℝ}
    (forward : Bool) (hla : lo < a) (hbh : b < hi) (hL : 0 < L) (hM : 0 ≤ M)
    (hspeed : ∀ p (v : Space3),
       (fun j => v j) ∈ admVelocities (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p) → ‖v‖ ≤ L)
    (hz : ∀ i, ContDiffOn ℝ 1 (fun q => z q i) (Ioo lo hi ×ˢ univ))
    (h₀ : ∀ x : Space3, R < ‖x‖ → z ((if forward then a else b),x) = 0)
    (hEq : ∀ q : Four, q.1 ∈ Icc a b → R < ‖q.2‖ → ∀ i,
      d4 (fun p => z p i) 0 q +
        (∑ k : Axis, ∑ j, A.coupledPrincipal k q i j * d4 (fun p => z p j) k.succ q) =
        ∑ j, B q i j * z q j)
    (hb : ∀ q : Four, q.1 ∈ Icc a b → ∀ i j, |framedWaveBulk A.coupledPrincipal B q i j| ≤ M)
    {p : Four} (hp : p.1 ∈ Icc a b)
    (hx : R + L * (if forward then p.1 - a else b - p.1) < ‖p.2‖) : z p = 0 := by
  let S : Set Four := Ioo lo hi ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hsub (q : Four) (hq : q.1 ∈ Icc a b) : q ∈ S :=
    ⟨⟨hla.trans_le hq.1, hq.2.trans_lt hbh⟩,mem_univ _⟩
  have hA (k : Axis) (i j : ι × ADMWaveSlot) :
      ContDiff ℝ 1 (fun q => A.coupledPrincipal k q i j) :=
    (A.coupledPrincipal_smooth k i j).of_le (by simp)
  have hE : ContDiffOn ℝ 1 (framedWaveEnergy z) S := ContDiffOn.sum fun i _ => (hz i).pow 2
  have hF (k : Axis) : ContDiffOn ℝ 1 (framedWaveFlux A.coupledPrincipal z k) S :=
    ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      ((hz i).mul (hA k i j).contDiffOn).mul (hz j)
  have hB (q : Four) (hq : q.1 ∈ Icc a b) (hR : R < ‖q.2‖) :
      (if forward then 1 else -1 : ℝ) *
        (d4 (framedWaveEnergy z) 0 q + ∑ k, d4 (framedWaveFlux A.coupledPrincipal z k) k.succ q) ≤
        Fintype.card (ι × ADMWaveSlot) * M * framedWaveEnergy z q := by
    rw [framedWave_balance (fun i => ((hz i).contDiffAt (hS.mem_nhds (hsub q hq))).differentiableAt one_ne_zero)
      (fun k i j => (hA k i j).differentiable one_ne_zero q)
      (fun k => admFrameSystemPrincipal_symm _ _ _ _) (hEq q hq hR)]
    have hf : ∀ i j, |(if forward then 1 else -1 : ℝ) * framedWaveBulk A.coupledPrincipal B q i j| ≤ M := by
      intro i j
      rw [abs_mul]
      cases forward <;> simpa using hb q hq i j
    simp_rw [Finset.mul_sum, ← mul_assoc]
    have hbc (i j : ι × ADMWaveSlot) :
        (if forward then 1 else -1 : ℝ) * framedWaveBulk A.coupledPrincipal B q i j *
          (z q i * z q j) ≤ M / 2 * ((z q i)^2 + (z q j)^2) := by
      calc
        _ ≤ |(if forward then 1 else -1 : ℝ) * framedWaveBulk A.coupledPrincipal B q i j *
          (z q i * z q j)| := le_abs_self _
        _ ≤ M * |z q i * z q j| := by rw [abs_mul]; exact mul_le_mul_of_nonneg_right (hf i j) (abs_nonneg _)
        _ ≤ _ := by
          rw [abs_mul, ← sq_abs (z q i), ← sq_abs (z q j)]
          nlinarith [mul_nonneg hM (sq_nonneg (|z q i| - |z q j|))]
    simp only [mul_assoc]
    refine (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => by simpa only [mul_assoc] using hbc i j).trans_eq ?_
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      Finset.card_univ, ← Finset.mul_sum, framedWaveEnergy]
    ring
  have hFlux (q : Four) (n : Space3) :
      |∑ k, ⟪n, axis k⟫_ℝ * framedWaveFlux A.coupledPrincipal z k q| ≤
        L * ‖n‖ * framedWaveEnergy z q := by
    let h := (A.inverseSpatial q)⁻¹
    let U (i : ι) := admUnframeState (A.frame q) (fun j => z q (i,j))
    have hR : (A.frame q)ᵀ * A.frame q = h⁻¹ := by
      rw [A.frame_transpose_mul]
      exact (Matrix.nonsing_inv_nonsing_inv _
        (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos q).det_pos.ne')).symm
    have hZ (i : ι) (j : ADMWaveSlot) : admFrameState (A.frame q) (U i) j = z q (i,j) :=
      congrFun (admFrameState_unframe (isUnit_iff_ne_zero.mpr (A.frame_det_pos q).ne') _) j
    have hFq (k : Axis) : framedWaveFlux A.coupledPrincipal z k q =
        admWaveSystemFlux h (A.lapse q) (A.shift q) U k := by
      simpa only [framedWaveFlux, coupledPrincipal, hZ] using
        framedWaveFlux_eq_adm hR (A.lapse q) (A.shift q) U q k
    have hEq : framedWaveEnergy z q = admWaveSystemEnergy h U := by
      simpa only [framedWaveEnergy, hZ] using framedWaveEnergy_eq_adm hR U q
    simp only [hFq, hEq]
    exact abs_admWaveSystemFlux_le_speed (A.inverseSpatial_pos q).inv (A.lapse_pos q).le hL
      (A.shift q) (hspeed q) n
  have h := waveEnergy_zero_outside_ball forward hla hbh hL hE hF
    (fun q _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    (fun x hx => by simp [framedWaveEnergy, h₀ x hx]) hB (fun q _ => hFlux q) hp hx
  funext i
  exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (z p j))).mp
    h i (Finset.mem_univ i))

/-- Homogeneous uniqueness on the same closed slab, with zero signed data. -/
theorem framed_state_zero_of_homogeneous (A : ADMCompactExtension G N V K)
    (B : Four → Matrix (ι × ADMWaveSlot) (ι × ADMWaveSlot) ℝ)
    {z : Four → (ι × ADMWaveSlot) → ℝ} {lo a b hi L M : ℝ}
    (forward : Bool) (hla : lo < a) (hbh : b < hi) (hL : 0 < L) (hM : 0 ≤ M)
    (hspeed : ∀ p (v : Space3),
       (fun j => v j) ∈ admVelocities (A.inverseSpatial p)⁻¹ (A.lapse p) (A.shift p) → ‖v‖ ≤ L)
    (hz : ∀ i, ContDiffOn ℝ 1 (fun q => z q i) (Ioo lo hi ×ˢ univ))
    (h₀ : ∀ x : Space3, z ((if forward then a else b),x) = 0)
    (hEq : ∀ q : Four, q.1 ∈ Icc a b → ∀ i,
      d4 (fun p => z p i) 0 q +
        (∑ k : Axis, ∑ j, A.coupledPrincipal k q i j * d4 (fun p => z p j) k.succ q) =
        ∑ j, B q i j * z q j)
    (hb : ∀ q : Four, q.1 ∈ Icc a b → ∀ i j, |framedWaveBulk A.coupledPrincipal B q i j| ≤ M)
    {p : Four} (hp : p.1 ∈ Icc a b) : z p = 0 := by
  refine A.framed_state_zero_outside_ball B (R := -(L * (b-a))-1) forward hla hbh hL hM
    hspeed hz (fun x _ => h₀ x) (fun q hq _ => hEq q hq) hb hp ?_
  have ht : (if forward then p.1-a else b-p.1) ≤ b-a := by
    cases forward
    · exact sub_le_sub_left hp.1 _
    · exact sub_le_sub_right hp.2 _
  linarith only [mul_le_mul_of_nonneg_left ht hL.le, norm_nonneg p.2]

end ADMCompactExtension
end QG.Scalar.Fields
