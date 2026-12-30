import QG.Scalar.Fields.Slices.ADMWaitModulus
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! Smooth ADM coefficients and causal support on a regular canonical wait. -/

noncomputable section

open Filter Matrix Set
open scoped ContDiff Topology Matrix

namespace QG.Scalar.Fields

open ScalarModel

private theorem det_contDiffOn_entries {n : Type*} [Fintype n] [DecidableEq n]
    {h : Four → Matrix n n ℝ} {S : Set Four} {m : ℕ∞ω}
    (hs : ∀ i j, ContDiffOn ℝ m (fun p => h p i j) S) :
    ContDiffOn ℝ m (fun p => (h p).det) S := by
  simp only [Matrix.det_apply']
  exact ContDiffOn.sum fun σ _ => contDiffOn_const.mul (contDiffOn_prod fun j _ => hs (σ j) j)

theorem inv_contDiffOn_entries {n : Type*} [Fintype n] [DecidableEq n]
    {h : Four → Matrix n n ℝ} {S : Set Four} {m : ℕ∞ω}
    (hs : ∀ i j, ContDiffOn ℝ m (fun p => h p i j) S) (hd : ∀ p ∈ S, (h p).det ≠ 0)
    (i j : n) : ContDiffOn ℝ m (fun p => (h p)⁻¹ i j) S := by
  simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, smul_eq_mul,
    Matrix.adjugate_apply]
  refine ((det_contDiffOn_entries hs).inv hd).mul (det_contDiffOn_entries ?_)
  intro a b
  by_cases ha : a = j
  · subst a
    simpa only [Matrix.updateRow_self] using
      (contDiffOn_const (c := (Pi.single i (1 : ℝ) : n → ℝ) b))
  · simpa only [Matrix.updateRow_ne ha] using hs a b

/-- Smooth ADM data supplied by a regular opening on an open interval containing the wait. -/
structure OpenWaitADM {c : Constants} {x : Realized c} (e : Canonical.Background x)
    (d : History) (i : ℕ) (J : Set ℝ) : Prop where
  openDate : IsOpen J
  interior_subset : interior d i ⊆ J
  spatial_smooth (k l : Axis) :
    ContDiffOn ℝ ∞ (fun p => waitSpatialMetric e d i p k l) (J ×ˢ univ)
  lapse_smooth : ContDiffOn ℝ ∞ (waitLapse e d i) (J ×ˢ univ)
  shift_smooth (k : Axis) : ContDiffOn ℝ ∞ (fun p => waitShift e d i p k) (J ×ˢ univ)
  metric_smooth (a b : Index) :
    ContDiffOn ℝ ∞ (fun p => Canonical.waitMetric e d i p a b) (J ×ˢ univ)
  scalar_smooth : ContDiffOn ℝ ∞ (Canonical.waitScalar e d i) (J ×ˢ univ)

/-- The regular opening reconstructs every actual ADM coefficient on one common open date set. -/
theorem wait_openADM {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length) :
    ∃ J : Set ℝ, OpenWaitADM e d i J := by
  obtain ⟨δ, _, _, _, hI, hreg, _⟩ := e.regularOpening hd hi
  obtain ⟨J, hJ, hJT, hfields⟩ := hreg.smooth
  refine ⟨J, hJ, hI.trans (Ioo_subset_Icc_self.trans hJT), ?_, ?_, ?_, ?_, hfields.scalar⟩
  · intro k l
    simpa only [waitSpatialMetric, spatialMetric, Matrix.of_apply] using
      ((contDiffOn_const.add hfields.conformal).mul contDiffOn_const).add
        (contDiffOn_const.mul (hfields.position (tt k l)))
  · exact contDiffOn_const.add hfields.lapse
  · exact hfields.shift
  · exact hfields.metric c

/-- On a regular wait, the pointwise spatial metric and lapse have the ADM margins. -/
theorem wait_ADM_positive {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ interior d i) :
    (waitSpatialMetric e d i p).PosDef ∧ 0 < waitLapse e d i p ∧
      (Canonical.waitMetric e d i p).det < 0 := by
  obtain ⟨δ, hδ, hsize, _, hI, _, _⟩ := e.regularOpening hd hi
  have hy := (hd ⟨i,hi⟩).1
  have hsol := (e.evolution _ δ hy hsize hδ).1
  obtain ⟨hb, hs, _⟩ := hsol.2 p.1 (Ioo_subset_Icc_self (hI hp))
  obtain ⟨hsp, hN, _, hdet⟩ := (e.constrained _ hb hs).1.margins p.2
  exact ⟨hsp, hN, by simpa only [Pi.zero_apply, add_zero, liftMetric,
    Canonical.waitMetric, Canonical.segment, metricPath] using hdet⟩

/-- The actual reconstructed metric and scalar solve the equations on the open wait. -/
theorem wait_fieldEq_interior {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    {p : Four} (hp : p.1 ∈ interior d i) :
    fieldEq c (Canonical.waitMetric e d i) (Canonical.waitScalar e d i) p = 0 := by
  obtain ⟨δ, hδ, hsize, _, hI, _, _⟩ := e.regularOpening hd hi
  have hy := (hd ⟨i,hi⟩).1
  exact ((e.evolution _ δ hy hsize hδ).2.2 p.1 (abs_le.mpr (Ioo_subset_Icc_self (hI hp)))).2.2.2 p.2

/-- The inverse spatial coefficient is smooth on the actual open wait. -/
theorem wait_inverseSpatial_smooth {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length) (k l : Axis) :
    ContDiffOn ℝ ∞ (fun p => (waitSpatialMetric e d i p)⁻¹ k l) (interior d i ×ˢ univ) := by
  obtain ⟨J, hJ⟩ := wait_openADM e hd hi
  exact inv_contDiffOn_entries
    (fun a b => (hJ.spatial_smooth a b).mono (prod_mono hJ.interior_subset subset_rfl))
    (fun p hp => (wait_ADM_positive e hd hi hp.1).1.det_pos.ne') k l

/-- Both support planes of the actual ADM cone vary smoothly in spacetime for a fixed
nonzero direction. Their speeds are attained by velocities in that cone. -/
theorem wait_directional_support {c : Constants} {x : Realized c} (e : Canonical.Background x)
    {d : History} {i : ℕ} (hd : Canonical.Regular e d) (hi : i < d.length)
    (n : Axis → ℝ) (hn : n ≠ 0) :
    let v : Four → Axis → ℝ := fun p k => waitShift e d i p k
    let s : Function4 := fun p => admDirectionalSpeed (waitSpatialMetric e d i p) (waitLapse e d i p) n
    (∀ upper : Bool, ContDiffOn ℝ ∞ (fun p => -(n ⬝ᵥ v p) + if upper then s p else -s p)
      (interior d i ×ˢ univ)) ∧
    ∀ p : Four, p.1 ∈ interior d i →
      (∀ u ∈ admVelocities (waitSpatialMetric e d i p) (waitLapse e d i p) (v p),
        |n ⬝ᵥ u + n ⬝ᵥ v p| ≤ s p) ∧
      ∃ up ∈ admVelocities (waitSpatialMetric e d i p) (waitLapse e d i p) (v p),
      ∃ lo ∈ admVelocities (waitSpatialMetric e d i p) (waitLapse e d i p) (v p),
        n ⬝ᵥ up = -(n ⬝ᵥ v p) + s p ∧ n ⬝ᵥ lo = -(n ⬝ᵥ v p) - s p := by
  intro v s
  obtain ⟨J, hJ⟩ := wait_openADM e hd hi
  have hsub : interior d i ×ˢ (univ : Set Space3) ⊆ J ×ˢ univ :=
    prod_mono hJ.interior_subset subset_rfl
  have hdot : ContDiffOn ℝ ∞ (fun p => n ⬝ᵥ v p) (interior d i ×ˢ univ) := by
    exact ContDiffOn.sum fun a _ => contDiffOn_const.mul ((hJ.shift_smooth a).mono hsub)
  have hform : ContDiffOn ℝ ∞
      (fun p => admSpatialPair (waitSpatialMetric e d i p)⁻¹ n n) (interior d i ×ˢ univ) := by
    unfold admSpatialPair dotProduct mulVec
    exact ContDiffOn.sum fun a _ => (contDiffOn_const (c := n a)).mul
      (ContDiffOn.sum fun b _ => (wait_inverseSpatial_smooth e hd hi a b).mul
        (contDiffOn_const (c := n b)))
  have hpos (p : Four) (hp : p ∈ interior d i ×ˢ univ) :
      0 < admSpatialPair (waitSpatialMetric e d i p)⁻¹ n n := by
    simpa only [admSpatialPair, star_trivial] using
      (wait_ADM_positive e hd hi hp.1).1.inv.dotProduct_mulVec_pos hn
  have hs : ContDiffOn ℝ ∞ s (interior d i ×ˢ univ) :=
    (hJ.lapse_smooth.mono hsub).mul (hform.sqrt (fun p hp => (hpos p hp).ne'))
  refine ⟨?_, fun p hp => ?_⟩
  · intro upper
    cases upper
    · exact hdot.neg.add hs.neg
    · exact hdot.neg.add hs
  · have hp' := wait_ADM_positive e hd hi hp
    exact ⟨fun _ hu => adm_velocity_support hp'.1 hp'.2.1.le n hu,
      adm_velocity_support_attained hp'.1 n⟩

/-- A globally smooth time parameter staying inside the open strip and equal to the
original time near every point of the closed strip. -/
theorem exists_smooth_strip_parameter {lo a b hi : ℝ}
    (hla : lo < a) (hab : a ≤ b) (hbh : b < hi) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ t, θ t ∈ Ioo lo hi) ∧
      ∀ t ∈ Icc a b, θ =ᶠ[𝓝 t] id := by
  let m := (a+b)/2
  let r := (b-a)/2
  let ε := min (a-lo) (hi-b) / 4
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hε : 0 < ε := by
    exact div_pos (lt_min (sub_pos.mpr hla) (sub_pos.mpr hbh)) (by norm_num)
  let β : ContDiffBump m := ⟨r + ε, r + 2*ε, by linarith, by linarith⟩
  let θ (t : ℝ) := m + β t * (t-m)
  refine ⟨θ, contDiff_const.add (β.contDiff.mul (contDiff_id.sub contDiff_const)), ?_, ?_⟩
  · intro t
    have hεl : ε ≤ (a-lo)/4 := div_le_div_of_nonneg_right (min_le_left _ _) (by norm_num)
    have hεr : ε ≤ (hi-b)/4 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
    have hmlo : lo < m - (r + 2*ε) := by dsimp [m, r]; linarith
    have hmhi : m + (r + 2*ε) < hi := by dsimp [m, r]; linarith
    have hdist : |θ t - m| ≤ r + 2*ε := by
      dsimp only [θ]
      rw [add_sub_cancel_left, abs_mul, abs_of_nonneg β.nonneg]
      by_cases h : dist t m < r + 2*ε
      · rw [Real.dist_eq] at h
        calc
          β t * |t-m| ≤ 1 * |t-m| := mul_le_mul_of_nonneg_right β.le_one (abs_nonneg _)
          _ ≤ r + 2*ε := by linarith
      · rw [β.zero_of_le_dist (le_of_not_gt h), zero_mul]
        positivity
    exact ⟨by linarith [(abs_le.mp hdist).1], by linarith [(abs_le.mp hdist).2]⟩
  · intro t ht
    have ht' : t ∈ Metric.ball m (r+ε) := by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      dsimp [m, r]
      constructor <;> linarith [ht.1, ht.2]
    filter_upwards [Metric.isOpen_ball.mem_nhds ht'] with u hu
    change m + β u * (u-m) = u
    rw [β.one_of_mem_closedBall (Metric.ball_subset_closedBall hu)]
    ring

private theorem contDiff_admSpatialPair {h : Four → Mat3} {u v : Four → Axis → ℝ}
    (hh : ∀ a b, ContDiff ℝ 1 (fun p => (h p)⁻¹ a b))
    (hu : ∀ a, ContDiff ℝ 1 (fun p => u p a)) (hv : ∀ b, ContDiff ℝ 1 (fun p => v p b)) :
    ContDiff ℝ 1 (fun p => admSpatialPair (h p)⁻¹ (u p) (v p)) := by
  unfold admSpatialPair dotProduct mulVec
  exact ContDiff.sum fun a _ => (hu a).mul (ContDiff.sum fun b _ => (hh a b).mul (hv b))

private theorem contDiff_admEnergyPair {h : Four → Mat3} {U Z : Four → ADMFirstOrderState}
    (hh : ∀ a b, ContDiff ℝ 1 (fun p => (h p)⁻¹ a b))
    (hU : ContDiff ℝ 1 U) (hZ : ContDiff ℝ 1 Z) :
    ContDiff ℝ 1 (fun p => admWaveEnergyPair (h p) (U p) (Z p)) := by
  unfold admWaveEnergyPair
  exact ((hU.fst.mul hZ.fst).add (contDiff_admSpatialPair hh
    (fun a => (contDiff_apply ℝ ℝ a).comp hU.snd.fst)
    (fun a => (contDiff_apply ℝ ℝ a).comp hZ.snd.fst))).add (hU.snd.snd.mul hZ.snd.snd)

private theorem contDiff_admSymbol {h : Four → Mat3} {N : Function4}
    {V : Four → Axis → ℝ} {U : Four → ADMFirstOrderState}
    (hh : ∀ a b, ContDiff ℝ 1 (fun p => (h p)⁻¹ a b))
    (hN : ContDiff ℝ 1 N) (hV : ∀ a, ContDiff ℝ 1 (fun p => V p a))
    (hU : ContDiff ℝ 1 U) (n : Axis → ℝ) :
    ContDiff ℝ 1 (fun p => admWaveSymbol (h p) (N p) (V p) n (U p)) := by
  have hshift : ContDiff ℝ 1 (fun p => -(n ⬝ᵥ V p)) :=
    (ContDiff.sum fun a _ => (contDiff_const (c := n a)).mul (hV a)).neg
  have hspatial := contDiff_admSpatialPair hh (u := fun _ => n) (v := fun p => (U p).2.1)
    (fun _ => contDiff_const) (fun a => (contDiff_apply ℝ ℝ a).comp hU.snd.fst)
  have hgrad : ContDiff ℝ 1 (fun p => (-(n ⬝ᵥ V p)) • (U p).2.1 - (N p * (U p).1) • n) :=
    (hshift.smul hU.snd.fst).sub ((hN.mul hU.fst).smul contDiff_const)
  exact ((hshift.mul hU.fst).sub (hN.mul hspatial)).prodMk (hgrad.prodMk (hshift.mul hU.snd.snd))

/-- Apply the exact causal support estimate to the physical coefficients of a regular wait.
Only smoothness on the open wait is required of the wave state. -/
theorem wait_system_support_of_coupling {c : Constants} {x : Realized c}
    (e : Canonical.Background x) {d : History} {i : ℕ}
    (hd : Canonical.Regular e d) (hi : i < d.length)
    {ι : Type*} [Fintype ι] {U : Four → ι → ADMFirstOrderState} {K : Set Four}
    {a b L B : ℝ} (retarded : Bool) (hK : IsClosed K) (hJ : Icc a b ⊆ interior d i)
    (hgeom : NearFlatADMStrip (Canonical.waitMetric e d i) (waitSpatialMetric e d i)
      (waitLapse e d i) (waitShift e d i) (Icc a b) L)
    (hU : ContDiffOn ℝ 1 U (interior d i ×ˢ univ))
    (hzero : ∀ z, U ((if retarded then a else b),z) = 0)
    {p : Four} (hp : p.1 ∈ Icc a b) (hpU : U p ≠ 0) (Q : Four → ι → ι → ℝ) :
    let E : Function4 := fun p => admWaveSystemEnergy (waitSpatialMetric e d i p) (U p)
    let F : Axis → Function4 := fun k p => admWaveSystemFlux (waitSpatialMetric e d i p)
      (waitLapse e d i p) (fun l => waitShift e d i p l) (U p) k
    let T := if retarded then Ico a b else Ioc a b
    (∀ t ∈ T, ∀ z, (t,z) ∉ K →
      d4 E 0 (t,z) + ∑ k, partialD (fun w => F k (t,w)) k z = ∑ i, ∑ j, Q (t,z) i j) →
    (∀ t ∈ T, ∀ z, (t,z) ∉ K → ∀ i' j',
      |Q (t,z) i' j'| ≤ B / 2 *
        (admWaveEnergyPair (waitSpatialMetric e d i (t,z)) (U (t,z) i') (U (t,z) i') +
          admWaveEnergyPair (waitSpatialMetric e d i (t,z)) (U (t,z) j') (U (t,z) j'))) →
    ∃ q ∈ K, if retarded then Reaches (Canonical.waitMetric e d i) (interior d i) q p
      else Reaches (Canonical.waitMetric e d i) (interior d i) p q := by
  intro E F T hbalance hbound
  let h := waitSpatialMetric e d i
  let N := waitLapse e d i
  let V := waitShift e d i
  have hab := hp.1.trans hp.2
  have hla : min 0 (waitTime d i) < a := (hJ ⟨le_rfl,hab⟩).1
  have hbh : b < max 0 (waitTime d i) := (hJ ⟨hab,le_rfl⟩).2
  obtain ⟨θ, hθ, hθrange, hθid⟩ := exists_smooth_strip_parameter hla hab hbh
  let R (q : Four) : Four := (θ q.1,q.2)
  have hR : ContDiff ℝ 1 R :=
    ((hθ.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).comp contDiff_fst).prodMk contDiff_snd
  have hRrange : MapsTo R univ (interior d i ×ˢ univ) := fun q _ => ⟨hθrange q.1, mem_univ _⟩
  have hReq {q : Four} (hq : q.1 ∈ Icc a b) : R =ᶠ[𝓝 q] id := by
    have he := (hθid q.1 hq).comp_tendsto (continuous_fst.continuousAt (x := q))
    exact he.mono fun z hz => Prod.ext hz rfl
  have hRid {q : Four} (hq : q.1 ∈ Icc a b) : R q = q := (hReq hq).self_of_nhds
  have ha' : a ∈ Icc a b := ⟨le_rfl,hab⟩
  have hb' : b ∈ Icc a b := ⟨hab,le_rfl⟩
  have hT {t : ℝ} (ht : t ∈ T) : t ∈ Icc a b := by
    cases retarded
    · exact Ioc_subset_Icc_self ht
    · exact Ico_subset_Icc_self ht
  have hsGeom : NearFlatADMStrip (Canonical.waitMetric e d i) (h ∘ R)
      (N ∘ R) (V ∘ R) (Icc a b) L := by
    refine ⟨hgeom.modulus_nonneg, ?_, ?_, ?_, ?_, ?_, hgeom.modulus⟩
    · intro q hq
      simpa only [Function.comp_apply, hRid hq] using hgeom.metric q hq
    · intro q hq
      simpa only [Function.comp_apply, hRid hq] using hgeom.positive q hq
    · intro q hq
      simpa only [Function.comp_apply, hRid hq] using hgeom.lapse q hq
    · intro q hq
      simpa only [Function.comp_apply, hRid hq] using hgeom.shift q hq
    · intro q hq w
      simpa only [Function.comp_apply, hRid hq] using hgeom.spatial q hq w
  obtain ⟨J', hJ'⟩ := wait_openADM e hd hi
  have hRrange' : MapsTo R univ (J' ×ˢ univ) := fun q hq =>
    ⟨hJ'.interior_subset (hRrange hq).1, mem_univ _⟩
  have hUc : ContDiff ℝ 1 (U ∘ R) :=
    contDiffOn_univ.mp (hU.comp hR.contDiffOn hRrange)
  have hUc' (j : ι) : ContDiff ℝ 1 (fun q => U (R q) j) :=
    (contDiff_apply ℝ ADMFirstOrderState j).comp hUc
  have hNc : ContDiff ℝ 1 (N ∘ R) :=
    contDiffOn_univ.mp ((hJ'.lapse_smooth.of_le (by simp)).comp hR.contDiffOn hRrange')
  have hVc (j : Axis) : ContDiff ℝ 1 (fun q => V (R q) j) :=
    contDiffOn_univ.mp (((hJ'.shift_smooth j).of_le (by simp)).comp hR.contDiffOn hRrange')
  have hIc (j k : Axis) : ContDiff ℝ 1 (fun q => (h (R q))⁻¹ j k) :=
    contDiffOn_univ.mp (((wait_inverseSpatial_smooth e hd hi j k).of_le (by simp)).comp
      hR.contDiffOn hRrange)
  have hEc : ContDiff ℝ 1 (E ∘ R) :=
    ContDiff.sum fun j _ => contDiff_admEnergyPair hIc (hUc' j) (hUc' j)
  have hFc (k : Axis) : ContDiff ℝ 1 (F k ∘ R) :=
    ContDiff.sum fun j _ => contDiff_admEnergyPair hIc (hUc' j)
      (contDiff_admSymbol hIc hNc hVc (hUc' j) (fun l => axis k l))
  have hzero' (z : Space3) : (U ∘ R) ((if retarded then a else b),z) = 0 := by
    have hz : (if retarded then a else b) ∈ Icc a b := by
      cases retarded <;> assumption
    rw [Function.comp_apply, hRid (q := ((if retarded then a else b),z)) hz]
    exact hzero z
  have hpU' : (U ∘ R) p ≠ 0 := by simpa only [Function.comp_apply, hRid hp] using hpU
  refine nearFlatADM_system_support_of_coupling (B := B) retarded hK hJ hsGeom hUc.continuous
    hzero' hp hpU' Q hEc hFc ?_ ?_
  · intro t ht z hz
    have ht' := hT ht
    change d4 (E ∘ R) 0 (t,z) + ∑ k, partialD (fun w => F k (R (t,w))) k z = _
    have hE : d4 (E ∘ R) 0 (t,z) = d4 E 0 (t,z) := by
      exact congrArg (fun L : Four →L[ℝ] ℝ => L (unit4 0))
        (((hReq (q := (t,z)) ht').fun_comp E).fderiv_eq (𝕜 := ℝ))
    have hF (k : Axis) : (fun w : Space3 => F k (R (t,w))) = fun w => F k (t,w) :=
      funext fun w => congrArg (F k) (hRid (q := (t,w)) ht')
    simp only [hE, hF]
    exact hbalance t ht z hz
  · intro t ht z hz j k
    simpa only [Function.comp_apply, hRid (q := (t,z)) (hT ht)] using hbound t ht z hz j k

end QG.Scalar.Fields
