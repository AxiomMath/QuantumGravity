import QG.Scalar.Fields.Slices.ADMFramedReducedEinsteinSolve
import QG.Scalar.Fields.Slices.ADMFramedPropagation
import QG.Scalar.Fields.Slices.WaitReducedEinsteinGluing

/-! Uniqueness on overlapping the signed compactly carried reduced solves. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Matrix Topology

namespace QG.Scalar.Fields

open ScalarModel
open QG.Scalar.Geometry.ADM (assemble_symm d4_time d4_space)

private theorem overlap_d4_congr {f g : Function4} {p : Four} (h : f =ᶠ[𝓝 p] g) (k : Index) :
    d4 f k p = d4 g k p := by
  unfold d4
  rw [h.fderiv_eq]

private theorem overlap_d4_sub {f g : Function4} {p : Four}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) (k : Index) :
    d4 (fun q => f q - g q) k p = d4 f k p - d4 g k p := by
  change fderiv ℝ (f - g) p (unit4 k) = fderiv ℝ f p (unit4 k) - fderiv ℝ g p (unit4 k)
  rw [fderiv_sub hf hg]
  rfl

namespace ADMCompactExtension

variable {G : Four → Mat3} {N : Function4} {V : Four → Axis → ℝ} {H : Set Four}

private def overlapFrame (A : ADMCompactExtension G N V H) (u : Function4) (q : Four) :
    ADMWaveSlot → ℝ := admFrameState (A.frame q) (admScalarWaveState A.lapse A.shift u q)

private theorem overlapFrame_congr (A : ADMCompactExtension G N V H) {u v : Function4} {p : Four}
    (h : u =ᶠ[𝓝 p] v) : A.overlapFrame u =ᶠ[𝓝 p] A.overlapFrame v := by
  have hd (k : Index) : d4 u k =ᶠ[𝓝 p] d4 v k :=
    h.eventually_nhds.mono fun _ hq => overlap_d4_congr hq k
  filter_upwards [h, eventually_all.mpr hd] with q hq hdq
  simp only [overlapFrame, admScalarWaveState, admUnitNormalD, admNormalD, hq, hdq]

private theorem overlapFrame_zero (A : ADMCompactExtension G N V H) (q : Four) :
    A.overlapFrame 0 q = 0 := by
  funext j
  rcases j with _ | (_ | j) <;>
    simp [overlapFrame, admFrameState, admScalarWaveState, admUnitNormalD, admNormalD, d4,
      mulVec, dotProduct]

private theorem overlapFrame_smooth (A : ADMCompactExtension G N V H) {S : Set Four}
    (hS : IsOpen S) {u : Function4} (hu : ContDiffOn ℝ ∞ u S) (j : ADMWaveSlot) :
    ContDiffOn ℝ ∞ (fun q => A.overlapFrame u q j) S := by
  have hd (k : Index) := contDiffOn_d4_of_isOpen hS hu k
  rcases j with _ | (_ | j)
  · exact hu
  · change ContDiffOn ℝ ∞ (fun q => (d4 u 0 q - ∑ k : Axis, A.shift q k * d4 u k.succ q) / A.lapse q) S
    exact ((hd 0).sub (ContDiffOn.sum fun k _ => (A.shift_smooth k).contDiffOn.mul (hd k.succ))).div
      A.lapse_smooth.contDiffOn (fun q _ => (A.lapse_pos q).ne')
  · change ContDiffOn ℝ ∞ (fun q => ∑ k : Axis, A.frame q j k * d4 u k.succ q) S
    exact ContDiffOn.sum fun k _ => (A.frame_smooth j k).contDiffOn.mul (hd k.succ)

private theorem overlapFrame_equation (A : ADMCompactExtension G N V H) {S : Set Four}
    (hS : IsOpen S) {u : Function4} (hu : ContDiffOn ℝ ∞ u S) {p : Four} (hp : p ∈ S) :
    A.FramedScalarEquation (box A.metric u) (A.overlapFrame u) p := by
  obtain ⟨u', hu', _, _, hloc⟩ := exists_admCompactScalarSource hS isCompact_singleton
    (singleton_subset_iff.mpr hp) hu
  have huNear := hloc p (mem_singleton p)
  have hframeNear := A.overlapFrame_congr huNear
  have hd (k : Index) (j : ADMWaveSlot) : d4 (fun q => A.overlapFrame u' q j) k p =
      d4 (fun q => A.overlapFrame u q j) k p :=
    overlap_d4_congr (hframeNear.fun_comp fun z => z j) k
  have hR : (A.frame p)ᵀ * A.frame p = ((A.inverseSpatial p)⁻¹)⁻¹ := by
    rw [A.frame_transpose_mul]
    exact (Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr (A.inverseSpatial_pos p).det_pos.ne')).symm
  have he := admFramedScalarWave_equation (h := fun q => (A.inverseSpatial q)⁻¹) (R := A.frame)
    (fun q => (A.inverseSpatial_pos q).inv) (fun j => (A.shift_smooth j).of_le (by simp))
    (A.lapse_smooth.of_le (by simp)) A.lapse_pos (hu'.of_le (by simp)) p hR
    (isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne') (fun j k => (A.frame_smooth j k).differentiable (by simp) p)
  change A.FramedScalarEquation (box A.metric u') (A.overlapFrame u') p at he
  have hb := reducedGerm_box (EventuallyEq.refl _ A.metric) huNear
  simpa only [FramedScalarEquation, hd, hframeNear.self_of_nhds, hb] using he

/-- Reconstruct the exact coupled frame system from smooth reduced metric and
scalar components by taking their value, spatial gradient and normal derivative. -/
private theorem framedCoupledEquation_of_reduced (A : ADMCompactExtension G N V H) {S : Set Four}
    (hS : IsOpen S) {u : ReducedEinsteinScalarSlot → Function4}
    (hu : ∀ j, ContDiffOn ℝ ∞ (u j) S) {p : Four} (hp : p ∈ S) {γ : ℝ}
    {φ : Function4} (hφ : ContDiff ℝ ∞ φ) {J : Metric4} {F : Function4}
    (hJs : (J p).IsSymm)
    (he : ReducedEinsteinScalarEquations γ A.metric (reducedSymmetricMetric u) φ (u none) p (J p) (F p)) :
    A.FramedCoupledEquation (fun j q => reducedSymmetricBoxSource (J q) (F q) j)
      (A.reducedEinsteinScalarCoupling γ φ) (fun j => A.overlapFrame (u j)) p := by
  have hg (j k : Index) : ContDiffAt ℝ 2 (fun q => A.metric q j k) p :=
    ((A.metric_smooth j k).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
  have hgs : ∀ᶠ q in 𝓝 p, (A.metric q).IsSymm := Eventually.of_forall fun q =>
    assemble_symm _ _ _ (isHermitian_iff_isSymm.mp (A.inverseSpatial_pos q).inv.1)
  have hv (j : ReducedEinsteinScalarSlot) : ContDiffAt ℝ 2 (u j) p :=
    ((hu j).contDiffAt (hS.mem_nhds hp)).of_le (by simp)
  have hwave := (reducedEinsteinScalar_components_iff (γ := γ) (V := A.shift) (F := F p)
    (A.lapse_pos p).ne' hv hg hgs (isUnit_iff_ne_zero.mpr (A.metric_det_ne p))
    ((hφ.of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt) hJs).mpr ⟨he.metric, he.scalar⟩
  intro j
  have h := A.overlapFrame_equation hS (hu j) hp
  change A.FramedScalarEquation (box A.metric (u j)) (A.overlapFrame (u j)) p at h
  rw [show (fun k => d4 (fun q => A.overlapFrame (u j) q k) 0 p) +
      (∑ l : Axis, admFramePrincipal (A.frame p) (A.lapse p) (A.shift p) (fun i => axis l i) *ᵥ
        (fun k => d4 (fun q => A.overlapFrame (u j) q k) l.succ p)) = _ from h]
  rw [hwave j, add_assoc]
  congr 1
  funext k
  have hcouple := admFrameReducedLower_mulVec γ A.metric φ p
    (isUnit_iff_ne_zero.mpr (A.frame_det_pos p).ne') (A.lapse p) (A.shift p)
    reducedSymmetricMetricReadout reducedScalarReadout reducedEinsteinScalarLabel
    (fun j => admScalarWaveState A.lapse A.shift (u j) p) (j,k)
  change (∑ l, A.reducedEinsteinScalarCoupling γ φ (j,k) l p * A.overlapFrame (u l.1) p l.2) = _ at hcouple
  simp only [Pi.add_apply, hcouple]
  rcases k with _ | (_ | k) <;> simp [admFrameForcing, mul_add]

/-- Subtract two solutions of the same exact framed equation. Equality of the
exterior germs gives the homogeneous equation there as well. -/
theorem framedCoupledEquation_eq_of_common_data (A : ADMCompactExtension G N V H)
    {ι : Type*} [Fintype ι] [DecidableEq ι] {lo a b top L : ℝ}
    (forward : Bool) (hla : lo < a) (hbt : b < top) (hL : 0 < L)
    (hspeed : ∀ q (v : Space3),
      (fun j => v j) ∈ admVelocities (A.inverseSpatial q)⁻¹ (A.lapse q) (A.shift q) → ‖v‖ ≤ L)
    {f : ι → Function4} {C : (ι × ADMWaveSlot) → (ι × ADMWaveSlot) → Function4}
    (hC : ∀ j k, Continuous (C j k)) (hCK : ∀ j k, HasCompactSupport (C j k))
    {z₁ z₂ : ι → Four → ADMWaveSlot → ℝ}
    (h₁ : ∀ j k, ContDiffOn ℝ 1 (fun q => z₁ j q k) (Ioo lo top ×ˢ univ))
    (h₂ : ∀ j k, ContDiffOn ℝ 1 (fun q => z₂ j q k) (Ioo lo top ×ˢ univ))
    (he₁ : ∀ q : Four, q.1 ∈ Icc a b → q ∈ H → A.FramedCoupledEquation f C z₁ q)
    (he₂ : ∀ q : Four, q.1 ∈ Icc a b → q ∈ H → A.FramedCoupledEquation f C z₂ q)
    (hdata : ∀ y : Space3, ∀ j, z₁ j ((if forward then a else b), y) = z₂ j ((if forward then a else b), y))
    (hout : ∀ q : Four, q.1 ∈ Icc a b → q ∉ H → ∀ᶠ r in 𝓝 q, ∀ j, z₁ j r = z₂ j r)
    {p : Four} (hp : p.1 ∈ Icc a b) : (fun j => z₁ j p) = fun j => z₂ j p := by
  let w (q : Four) (j : ι × ADMWaveSlot) := z₁ j.1 q j.2 - z₂ j.1 q j.2
  let B := A.coupledLower C
  obtain ⟨M, hM, hB⟩ := A.coupledBulk_bounded C hC hCK
  have hS : IsOpen (Ioo lo top ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hsub (q : Four) (hq : q.1 ∈ Icc a b) : q ∈ Ioo lo top ×ˢ (univ : Set Space3) :=
    ⟨⟨hla.trans_le hq.1, hq.2.trans_lt hbt⟩, mem_univ _⟩
  have hEq (q : Four) (hq : q.1 ∈ Icc a b) (j : ι × ADMWaveSlot) :
      d4 (fun r => w r j) 0 q +
        (∑ k : Axis, ∑ l, A.coupledPrincipal k q j l * d4 (fun r => w r l) k.succ q) =
      ∑ l, B q j l * w q l := by
    by_cases hH : q ∈ H
    · have hd (k : Index) (l : ι × ADMWaveSlot) : d4 (fun r => w r l) k q =
          d4 (fun r => z₁ l.1 r l.2) k q - d4 (fun r => z₂ l.1 r l.2) k q :=
        overlap_d4_sub (((h₁ l.1 l.2).contDiffAt (hS.mem_nhds (hsub q hq))).differentiableAt one_ne_zero)
          (((h₂ l.1 l.2).contDiffAt (hS.mem_nhds (hsub q hq))).differentiableAt one_ne_zero) k
      have hleft := (he₁ q hq hH).entry j
      have hright := (he₂ q hq hH).entry j
      simp only [hd, w, mul_sub, Finset.sum_sub_distrib, B, coupledLower,
        coupledPrincipal, Matrix.of_apply]
      linear_combination hleft - hright
    · have hw : w =ᶠ[𝓝 q] 0 := (hout q hq hH).mono fun r hr => funext fun l =>
        sub_eq_zero.mpr (congrFun (hr l.1) l.2)
      have hd (k : Index) (l : ι × ADMWaveSlot) : d4 (fun r => w r l) k q = 0 := by
        have hg : (fun r => w r l) =ᶠ[𝓝 q] 0 := hw.fun_comp fun v => v l
        rw [overlap_d4_congr hg k]
        simp [d4]
      simp only [hd, hw.self_of_nhds, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have h := A.framed_state_zero_of_homogeneous B forward hla hbt hL hM hspeed
    (fun j => (h₁ j.1 j.2).sub (h₂ j.1 j.2)) (fun y => funext fun j =>
      sub_eq_zero.mpr (congrFun (hdata y j.1) j.2)) hEq (fun q _ => hB q) hp
  funext j k
  exact sub_eq_zero.mp (congrFun h (j,k))

private theorem overlapFrame_zero_of_collar (A : ADMCompactExtension G N V H)
    {lo a b top : ℝ} (forward : Bool) (hla : lo < a) (hab : a ≤ b) (hbt : b < top)
    {u : Function4} (hu : ContDiffOn ℝ ∞ u (Ioo lo top ×ˢ univ))
    (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ y : Space3, u (t,y) = 0)
    (y : Space3) : A.overlapFrame u ((if forward then a else b),y) = 0 := by
  let t₀ := if forward then a else b
  let T := if forward then Icc lo a else Icc b top
  have ht : t₀ ∈ Ioo lo top := by
    cases forward
    · exact ⟨hla.trans_le hab, hbt⟩
    · exact ⟨hla, hab.trans_lt hbt⟩
  have htT : t₀ ∈ T := by
    cases forward
    · exact left_mem_Icc.mpr hbt.le
    · exact right_mem_Icc.mpr hla.le
  have huniq : UniqueDiffWithinAt ℝ T t₀ := by
    cases forward
    · exact uniqueDiffOn_Icc hbt t₀ htT
    · exact uniqueDiffOn_Icc hla t₀ htT
  have hS : IsOpen (Ioo lo top ×ˢ (univ : Set Space3)) := isOpen_Ioo.prod isOpen_univ
  have hu' : DifferentiableAt ℝ u (t₀,y) :=
    ((hu.contDiffAt (hS.mem_nhds ⟨ht, mem_univ y⟩))).differentiableAt (by simp)
  have htD : d4 u 0 (t₀,y) = 0 := by
    have hd : DifferentiableAt ℝ (fun t => u (t,y)) t₀ :=
      hu'.comp t₀ (differentiableAt_id.prodMk (differentiableAt_const y))
    have hz : HasDerivWithinAt (fun t => u (t,y)) 0 T t₀ :=
      (hasDerivWithinAt_const t₀ T (0 : ℝ)).congr_of_mem (fun t ht => hzero t ht y) htT
    have hD : HasDerivWithinAt (fun t => u (t,y)) (deriv (fun t => u (t,y)) t₀) T t₀ :=
      hd.hasDerivAt.hasDerivWithinAt
    rw [d4_time hu', ← hD.derivWithin huniq, hz.derivWithin huniq]
  have hsD (k : Axis) : d4 u k.succ (t₀,y) = 0 := by
    rw [d4_space hu', show (fun w : Space3 => u (t₀,w)) = 0 from funext (hzero t₀ htT)]
    simp [partialD]
  change A.overlapFrame u (t₀,y) = 0
  funext j
  rcases j with _ | (_ | j) <;>
    simp [overlapFrame, admFrameState, admScalarWaveState, admUnitNormalD, admNormalD,
      hzero t₀ htT y, htD, hsD, mulVec, dotProduct]

/-- Two jointly smooth actual reduced solutions with the same source and
common signed zero collar coincide on the closed comparison slab. One compact
extension suffices when it agrees on their shared carrier and they agree as
germs outside it. -/
theorem wait_reducedEinsteinScalar_eq_of_zeroCollar {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length) {H : Set Four}
    (hHI : H ⊆ interior d i ×ˢ (univ : Set Space3))
    (A : ADMCompactExtension (fun q => (waitSpatialMetric e d i q)⁻¹) (waitLapse e d i)
      (fun q j => waitShift e d i q j) H)
    {lo a b top L : ℝ} (forward : Bool) (hla : lo < a) (hbt : b < top) (hL : 0 < L)
    (hspeed : ∀ q (v : Space3),
      (fun j => v j) ∈ admVelocities (A.inverseSpatial q)⁻¹ (A.lapse q) (A.shift q) → ‖v‖ ≤ L)
    {φ : Function4} (hφ : ContDiff ℝ ∞ φ) (hφK : HasCompactSupport φ)
    (hφnear : ∀ q ∈ H, φ =ᶠ[𝓝 q] Canonical.waitScalar e d i)
    {J : Metric4} {F : Function4} (hJs : ∀ q ∈ H, (J q).IsSymm)
    {m₁ m₂ : Metric4} {ψ₁ ψ₂ : Function4}
    (hm₁ : ∀ j k, ContDiffOn ℝ ∞ (fun q => m₁ q j k) (Ioo lo top ×ˢ univ))
    (hm₂ : ∀ j k, ContDiffOn ℝ ∞ (fun q => m₂ q j k) (Ioo lo top ×ˢ univ))
    (hψ₁ : ContDiffOn ℝ ∞ ψ₁ (Ioo lo top ×ˢ univ))
    (hψ₂ : ContDiffOn ℝ ∞ ψ₂ (Ioo lo top ×ˢ univ))
    (hs₁ : ∀ q ∈ Ioo lo top ×ˢ (univ : Set Space3), (m₁ q).IsSymm)
    (hs₂ : ∀ q ∈ Ioo lo top ×ˢ (univ : Set Space3), (m₂ q).IsSymm)
    (he₁ : ∀ q : Four, q.1 ∈ Icc a b → q ∈ H →
      ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m₁
        (Canonical.waitScalar e d i) ψ₁ q (J q) (F q))
    (he₂ : ∀ q : Four, q.1 ∈ Icc a b → q ∈ H →
      ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m₂
        (Canonical.waitScalar e d i) ψ₂ q (J q) (F q))
    (hzero₁ : ∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ y : Space3,
      (m₁ (t,y), ψ₁ (t,y)) = 0)
    (hzero₂ : ∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ y : Space3,
      (m₂ (t,y), ψ₂ (t,y)) = 0)
    (hout : ∀ q : Four, q.1 ∈ Icc a b → q ∉ H →
      (m₁ =ᶠ[𝓝 q] m₂) ∧ (ψ₁ =ᶠ[𝓝 q] ψ₂))
    {p : Four} (hp : p.1 ∈ Icc a b) : (m₁ p, ψ₁ p) = (m₂ p, ψ₂ p) := by
  let S : Set Four := Ioo lo top ×ˢ univ
  have hS : IsOpen S := isOpen_Ioo.prod isOpen_univ
  have hsub (q : Four) (hq : q.1 ∈ Icc a b) : q ∈ S :=
    ⟨⟨hla.trans_le hq.1, hq.2.trans_lt hbt⟩, mem_univ _⟩
  let read (m : Metric4) (ψ : Function4) : ReducedEinsteinScalarSlot → Function4
    | none => ψ
    | some j => fun q => m q j.1.1 j.1.2
  have hread (m : Metric4) (ψ : Function4) (hs : ∀ q ∈ S, (m q).IsSymm) (q : Four) (hq : q ∈ S) :
      reducedSymmetricMetric (read m ψ) q = m q := by
    ext j k
    change m q (min j k) (max j k) = m q j k
    rcases le_total j k with hjk | hkj
    · rw [min_eq_left hjk, max_eq_right hjk]
    · rw [min_eq_right hkj, max_eq_left hkj, (hs q hq).apply k j]
  have hsolution {m : Metric4} {ψ : Function4}
      (hm : ∀ j k, ContDiffOn ℝ ∞ (fun q => m q j k) S) (hψ : ContDiffOn ℝ ∞ ψ S)
      (hs : ∀ q ∈ S, (m q).IsSymm)
      (he : ∀ q : Four, q.1 ∈ Icc a b → q ∈ H →
        ReducedEinsteinScalarEquations c.gamma (Canonical.waitMetric e d i) m
          (Canonical.waitScalar e d i) ψ q (J q) (F q))
      (hzero : ∀ t ∈ (if forward then Icc lo a else Icc b top), ∀ y : Space3, (m (t,y), ψ (t,y)) = 0) :
      (∀ j, ContDiffOn ℝ ∞ (read m ψ j) S) ∧
      (∀ q : Four, q.1 ∈ Icc a b → q ∈ H → A.FramedCoupledEquation
        (fun j r => reducedSymmetricBoxSource (J r) (F r) j) (A.reducedEinsteinScalarCoupling c.gamma φ)
        (fun j => A.overlapFrame (read m ψ j)) q) ∧
      ∀ y : Space3, ∀ j, A.overlapFrame (read m ψ j) ((if forward then a else b),y) = 0 := by
    have hu (j : ReducedEinsteinScalarSlot) : ContDiffOn ℝ ∞ (read m ψ j) S := by
      cases j with
      | none => exact hψ
      | some j => exact hm j.1.1 j.1.2
    refine ⟨hu, ?_, ?_⟩
    · intro q hq hH
      have ht := hS.mem_nhds (hsub q hq)
      have hgn := wait_admCompactExtension_metric_near e hd hi hHI A hH
      have hφn := hφnear q hH
      have hg₂ (j k : Index) : ContDiffAt ℝ 2 (fun r => A.metric r j k) q :=
        ((A.metric_smooth j k).of_le (by simp : (2 : ℕ∞ω) ≤ ∞)).contDiffAt
      have hm₂ (j k : Index) : ContDiffAt ℝ 2 (fun r => m r j k) q :=
        ((hm j k).contDiffAt ht).of_le (by simp)
      have hdet := isUnit_iff_ne_zero.mpr (A.metric_det_ne q)
      have hφd := hφ.differentiable (by simp) q
      have hψd := (hψ.contDiffAt ht).differentiableAt (by simp)
      have heq : ReducedEinsteinScalarEquations c.gamma A.metric m φ ψ q (J q) (F q) :=
        ⟨fun j k => (reducedMetricResidual_congr_background hgn hφn hg₂ hm₂ hdet hφd hψd j k).trans
            ((he q hq hH).metric j k),
          (reducedScalarResidual_congr_background hgn hφn).trans (he q hq hH).scalar⟩
      have hmn : m =ᶠ[𝓝 q] reducedSymmetricMetric (read m ψ) :=
        (show ∀ᶠ r in 𝓝 q, r ∈ S from ht).mono fun r hr => (hread m ψ hs r hr).symm
      exact A.framedCoupledEquation_of_reduced hS hu (hsub q hq) hφ (hJs q hH)
        (heq.congr_variation hmn (EventuallyEq.refl _ ψ))
    · intro y j
      refine A.overlapFrame_zero_of_collar forward hla (hp.1.trans hp.2) hbt (hu j) ?_ y
      intro t ht y'
      have h := hzero t ht y'
      cases j with
      | none => exact congrArg Prod.snd h
      | some j => exact congrArg (fun s : Tensor × ℝ => s.1 j.1.1 j.1.2) h
  obtain ⟨hu₁, hE₁, hZ₁⟩ := hsolution hm₁ hψ₁ hs₁ he₁ hzero₁
  obtain ⟨hu₂, hE₂, hZ₂⟩ := hsolution hm₂ hψ₂ hs₂ he₂ hzero₂
  have hC := A.reducedLower_smoothCompact c.gamma hφ hφK reducedSymmetricMetricReadout
    reducedScalarReadout reducedEinsteinScalarLabel
  have hExt (q : Four) (hq : q.1 ∈ Icc a b) (hH : q ∉ H) :
      ∀ᶠ r in 𝓝 q, ∀ j, A.overlapFrame (read m₁ ψ₁ j) r = A.overlapFrame (read m₂ ψ₂ j) r := by
    apply eventually_all.mpr
    intro j
    apply A.overlapFrame_congr
    cases j with
    | none => exact (hout q hq hH).2
    | some j => exact (hout q hq hH).1.fun_comp fun T => T j.1.1 j.1.2
  have hEq := A.framedCoupledEquation_eq_of_common_data forward hla hbt hL hspeed
    (fun j k => (hC j k).1.continuous) (fun j k => (hC j k).2)
    (fun j k => (A.overlapFrame_smooth hS (hu₁ j) k).of_le (by simp))
    (fun j k => (A.overlapFrame_smooth hS (hu₂ j) k).of_le (by simp)) hE₁ hE₂
    (fun y j => (hZ₁ y j).trans (hZ₂ y j).symm) hExt hp
  have hvalue (j : ReducedEinsteinScalarSlot) : read m₁ ψ₁ j p = read m₂ ψ₂ j p :=
    congrFun (congrFun hEq j) none
  refine Prod.ext ?_ (hvalue none)
  rw [← hread m₁ ψ₁ hs₁ p (hsub p hp), ← hread m₂ ψ₂ hs₂ p (hsub p hp)]
  exact Matrix.ext fun j k => hvalue (some (symmetricMetricSlot j k))

end ADMCompactExtension

end QG.Scalar.Fields
