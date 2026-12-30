import QG.Scalar.Geometry.MassVariation.MassRayFreeRates
import QG.Scalar.Geometry.MassVariation.MassRayJointEnvelope
import QG.Scalar.Geometry.MassVariation.MassRayScale

/-! Assemble continuous parameter jets and their common L² spatial envelope. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry QG.Geometry.Hamiltonian

private structure RateJetsOn (I : Set ℝ) (F : ℝ → Space3 → ℝ) : Prop where
  smooth (x : Space3) : ContDiffOn ℝ 2 (F · x) I
  measurable (t : ℝ) (ht : t ∈ I) (k : ℕ) (hk : k ≤ 2) :
    AEStronglyMeasurable (fun x => iteratedDeriv k (F · x) t) volume
  envelope : ∃ G : Space3 → ℝ, MemLp G 2 volume ∧
    ∀ᵐ x ∂volume, 0 ≤ G x ∧ ∀ t ∈ I, ∀ k ≤ 2, ‖iteratedDeriv k (F · x) t‖ ≤ G x

private theorem RateJetsOn.congr {I : Set ℝ} (hI : IsOpen I) {F H : ℝ → Space3 → ℝ}
    (hF : RateJetsOn I F) (he : ∀ t ∈ I, ∀ x, H t x = F t x) : RateJetsOn I H := by
  have hd (t : ℝ) (ht : t ∈ I) (k : ℕ) (x : Space3) :
      iteratedDeriv k (H · x) t = iteratedDeriv k (F · x) t := by
    have ha : (H · x) =ᶠ[𝓝 t] (F · x) := mem_of_superset (hI.mem_nhds ht) fun s hs => he s hs x
    exact ha.iteratedDeriv_eq k
  refine ⟨fun x => (hF.smooth x).congr (fun t ht => he t ht x), ?_, ?_⟩
  · intro t ht k hk
    simp_rw [hd t ht k]
    exact hF.measurable t ht k hk
  · obtain ⟨G, hG, hb⟩ := hF.envelope
    exact ⟨G, hG, hb.mono fun x hx => ⟨hx.1, fun t ht k hk => (hd t ht k x).symm ▸ hx.2 t ht k hk⟩⟩

private theorem RateJetsOn.const_mul {I : Set ℝ} {F : ℝ → Space3 → ℝ}
    (hF : RateJetsOn I F) (c : ℝ) : RateJetsOn I (fun t x => c * F t x) := by
  refine ⟨fun x => contDiffOn_const.mul (hF.smooth x), ?_, ?_⟩
  · intro t ht k hk
    simpa only [iteratedDeriv_const_mul_field] using (hF.measurable t ht k hk).const_mul c
  · obtain ⟨G, hG, hb⟩ := hF.envelope
    refine ⟨fun x => ‖c‖ * G x, hG.const_mul _, hb.mono fun x hx =>
      ⟨mul_nonneg (norm_nonneg _) hx.1, ?_⟩⟩
    intro t ht k hk
    rw [iteratedDeriv_const_mul_field, norm_mul]
    exact mul_le_mul_of_nonneg_left (hx.2 t ht k hk) (norm_nonneg _)

private theorem RateJetsOn.sum {α : Type*} {s : Finset α} {I : Set ℝ} (hI : IsOpen I)
    {F : α → ℝ → Space3 → ℝ} (hF : ∀ a ∈ s, RateJetsOn I (F a)) :
    RateJetsOn I (fun t x => ∑ a ∈ s, F a t x) := by
  classical
  have hd (t : ℝ) (ht : t ∈ I) (k : ℕ) (hk : k ≤ 2) (x : Space3) :
      iteratedDeriv k (fun u => ∑ a ∈ s, F a u x) t = ∑ a ∈ s, iteratedDeriv k (F a · x) t :=
    iteratedDeriv_fun_sum fun a ha =>
      (((hF a ha).smooth x).contDiffAt (hI.mem_nhds ht)).of_le (by exact_mod_cast hk)
  refine ⟨fun x => ContDiffOn.sum fun a ha => (hF a ha).smooth x, ?_, ?_⟩
  · intro t ht k hk
    simp_rw [hd t ht k hk]
    convert Finset.aestronglyMeasurable_sum s (fun a ha => (hF a ha).measurable t ht k hk) using 1
    funext x
    rw [Finset.sum_apply]
  · have he (a : s) := (hF a a.2).envelope
    choose G hG hb using he
    refine ⟨fun x => ∑ a : s, G a x, ?_, ?_⟩
    · simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun a _ => hG a)
    · filter_upwards [ae_all_iff.mpr hb] with x hx
      refine ⟨Finset.sum_nonneg fun a _ => (hx a).1, fun t ht k hk => ?_⟩
      rw [hd t ht k hk]
      apply (norm_sum_le _ _).trans
      rw [← Finset.sum_attach s (fun a => ‖iteratedDeriv k (F a · x) t‖)]
      exact Finset.sum_le_sum fun a _ => (hx a).2 t ht k hk

private theorem RateJetsOn.add {I : Set ℝ} (hI : IsOpen I) {F H : ℝ → Space3 → ℝ}
    (hF : RateJetsOn I F) (hH : RateJetsOn I H) : RateJetsOn I (fun t x => F t x + H t x) := by
  let U : Fin 2 → ℝ → Space3 → ℝ := ![F,H]
  have hU (a : Fin 2) (_ : a ∈ Finset.univ) : RateJetsOn I (U a) := by
    fin_cases a
    · exact hF
    · exact hH
  simpa only [U, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using RateJetsOn.sum hI hU

private theorem iteratedDeriv_affine (A B t : ℝ) (k : ℕ) :
    iteratedDeriv k (fun s => A + s*B) t = if k = 0 then A + t*B else if k = 1 then B else 0 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [iteratedDeriv_const_add (by omega) A, iteratedDeriv_mul_const_field]
    simp [iteratedDeriv_fun_id]

private theorem RateJetsOn.affine {A B : Space3 → ℝ} {r : ℝ}
    (hA : MemLp A 2 volume) (hB : MemLp B 2 volume) (hr : 0 < r) :
    RateJetsOn (Metric.ball 0 r) (fun t x => A x + t * B x) := by
  have hG : MemLp (fun x => ‖A x‖ + (1+r)*‖B x‖) 2 volume :=
    hA.norm.add (hB.norm.const_mul _)
  refine ⟨fun x => (contDiff_const.add (contDiff_id.mul contDiff_const)).contDiffOn, ?_,
    ⟨_, hG, .of_forall fun x => ⟨by positivity, ?_⟩⟩⟩
  · intro t _ k _
    simp_rw [iteratedDeriv_affine]
    by_cases h₀ : k = 0
    · simp only [h₀, ite_true]
      change AEStronglyMeasurable (A + fun x => t * B x) (volume : Measure Space3)
      exact hA.aestronglyMeasurable.add (hB.aestronglyMeasurable.const_mul t)
    by_cases h₁ : k = 1
    · simpa only [h₁, Nat.one_ne_zero, ite_false, ite_true] using hB.aestronglyMeasurable
    · simpa only [h₀, h₁, ite_false] using (aestronglyMeasurable_const (b := (0 : ℝ)))
  · intro t ht k _
    rw [iteratedDeriv_affine]
    have ht' : ‖t‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, Real.dist_eq, Real.norm_eq_abs] using ht)
    split_ifs
    · refine (norm_add_le _ _).trans ?_
      rw [norm_mul]
      gcongr
      linarith
    · calc
        ‖B x‖ ≤ (1+r)*‖B x‖ := by nlinarith [mul_nonneg hr.le (norm_nonneg (B x))]
        _ ≤ ‖A x‖ + (1+r)*‖B x‖ := le_add_of_nonneg_left (norm_nonneg _)
    · rw [norm_zero]
      positivity

private theorem auxiliaryGradient_rateJets {y : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    {v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hn : xNorm 6 v ≤ 1)
    {I : Set ℝ} (hI : IsOpen I) {r : ℝ} (hr : 0 < r) (hsub : Icc (-r) r ⊆ I)
    (hnear : ∀ t ∈ Icc (-r) r, xNorm 6 (y + t • v - y) < d)
    (q : Fin 8) (i : Axis)
    (hjoint : ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (y + p.1 • v)) (coordinateSlot q) p.2)
      (I ×ˢ (univ : Set Space3))) :
    RateJetsOn (Metric.ball 0 r)
      (fun t x => partialD (auxiliarySlot (solve (y + t • v)) (coordinateSlot q)) i x) := by
  let F : ℝ × Space3 → ℝ := fun p => auxiliarySlot (solve (y + p.1 • v)) (coordinateSlot q) p.2
  let S (t : ℝ) (x : Space3) := partialD (fun z => F (t,z)) i x
  have hcc (t : ℝ) (ht : t ∈ Metric.ball 0 r) : t ∈ Icc (-r) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have hs (x : Space3) : ContDiffOn ℝ 2 (S · x) (Metric.ball 0 r) := by
    have hg := contDiffOn_partialD_of_joint hI (n := 2) (hjoint.of_le (by norm_num)) i
    exact hg.comp (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun t ht => ⟨hsub (hcc t ht), mem_univ x⟩)
  refine ⟨hs, ?_, ?_⟩
  · intro t ht k hk
    have h₁ : 1 + k ≤ 4 := by omega
    have hj : ContDiffOn ℝ ((1+k : ℕ) : WithTop ℕ∞) F (I ×ˢ (univ : Set Space3)) :=
      hjoint.of_le (by exact_mod_cast h₁)
    have hc := contDiffOn_iterated_timeDeriv_of_joint hI (n := 1) (k := k) hj
    have hp := continuousOn_partialD_of_joint_contDiff hI (by exact_mod_cast hc) i
    have he (x : Space3) : iteratedDeriv k (S · x) t =
        partialD (fun z => iteratedDeriv k (fun u => F (u,z)) t) i x :=
      iteratedDeriv_partialD_of_joint hI k hj (hsub (hcc t ht)) x i
    change AEStronglyMeasurable (fun x => iteratedDeriv k (S · x) t) (volume : Measure Space3)
    simp_rw [he]
    have hl := hp.comp (continuous_const.prodMk continuous_id).continuousOn
      (s := (univ : Set Space3)) (fun x _ => ⟨hsub (hcc t ht), mem_univ x⟩)
    exact (continuousOn_univ.mp hl).aestronglyMeasurable
  · have h0 : (0 : ℝ) ∈ Icc (-r) r := ⟨by linarith, hr.le⟩
    have hG (k : Fin 3) := onBranch_gradient_jet_envelope_of_joint_contDiff h hy hv hn hI
      h0 hsub hnear k.val q i (hjoint.of_le (by exact_mod_cast (show 2+k.val ≤ 4 by omega)))
    choose G hmem hbound using hG
    refine ⟨fun x => ∑ k : Fin 3, ‖G k x‖, ?_, ?_⟩
    · simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun k _ => (hmem k).norm)
    · filter_upwards [ae_all_iff.mpr hbound] with x hx
      refine ⟨Finset.sum_nonneg fun _ _ => norm_nonneg _, fun t ht k hk => ?_⟩
      let j : Fin 3 := ⟨k, by omega⟩
      exact ((hx j t (hcc t ht)).trans (le_abs_self _)).trans
        (Finset.single_le_sum (fun k _ => norm_nonneg (G k x)) (Finset.mem_univ j))

/-- At a selected wide stationary chart, the canonical rates have one
spatial L² envelope through order two on a signed parameter interval. -/
theorem onBranch_massRayRate_jets {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hd : 0 < d) (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    (hn : xNorm 6 (toEnergy units v) ≤ 1) {ρ : ℝ} (hρ : 0 < ρ)
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y v p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3))) :
    let r := min (d/2) (ρ/2)
    (∀ t ∈ Metric.ball 0 r, SmoothEnergy (packet y v t) ∧
      Energy.Stationary units (packet y v t) 0 (solve (packet y v t))) ∧
    (∀ i x, ContDiffOn ℝ 2 (massRayRate y solve v i · x) (Metric.ball 0 r)) ∧
    (∀ t ∈ Metric.ball 0 r, ∀ i k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (massRayRate y solve v i · x) t) volume) ∧
    ∃ G : Space3 → ℝ, MemLp G 2 volume ∧
      ∀ᵐ x ∂volume, 0 ≤ G x ∧ ∀ t ∈ Metric.ball 0 r, ∀ i k, k ≤ 2 →
        ‖iteratedDeriv k (massRayRate y solve v i · x) t‖ ≤ G x := by
  intro r
  let U := Metric.ball (0 : ℝ) r
  have hU : IsOpen U := Metric.isOpen_ball
  have hr : 0 < r := lt_min (half_pos hd) (half_pos hρ)
  have hcc (t : ℝ) (ht : t ∈ U) : t ∈ Icc (-r) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at ht
    exact ⟨ht.1.le, ht.2.le⟩
  have habs (t : ℝ) (ht : t ∈ Icc (-r) r) : |t| ≤ r := abs_le.mpr ht
  have hsub : Icc (-r) r ⊆ Metric.ball (0 : ℝ) ρ := by
    intro t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero]
    exact (habs t ht).trans_lt ((min_le_right _ _).trans_lt (half_lt_self hρ))
  have hnear (t : ℝ) (ht : t ∈ Icc (-r) r) : xNorm 6 (packet y v t - y) < d := by
    rw [packet, add_comm y, add_sub_cancel_right, xNorm_smul t (hv 6)]
    calc
      |t| * xNorm 6 (toEnergy units v) ≤ |t| := by simpa only [mul_one] using mul_le_mul_of_nonneg_left hn (abs_nonneg t)
      _ ≤ r := habs t ht
      _ < d := (min_le_left _ _).trans_lt (half_lt_self hd)
  have hstat (t : ℝ) (ht : t ∈ U) : SmoothEnergy (packet y v t) ∧
      Energy.Stationary units (packet y v t) 0 (solve (packet y v t)) := by
    have hs : SmoothEnergy (packet y v t) := fun n => x_add (hy n) (x_smul t (hv n))
    exact ⟨hs, (h.2 _ hs (hnear t (hcc t ht))).1⟩
  let D (q : AuxiliarySlot) (k : Axis) (t : ℝ) (x : Space3) :=
    partialD (auxiliarySlot (solve (packet y v t)) q) k x
  have hg (q : AuxiliarySlot) (k : Axis) : RateJetsOn U (D q k) := by
    obtain ⟨i, rfl⟩ := coordinateSlot_surjective q
    exact auxiliaryGradient_rateJets h hy hv hn Metric.isOpen_ball hr hsub hnear i k (hjoint _)
  have hf (i : RateIndex) : RateJetsOn U
      (fun t x => freeMassRate y i x + t * freeMassRate (toEnergy units v) i x) :=
    RateJetsOn.affine (freeMassRate_memLp hy i) (freeMassRate_memLp hv i) hr
  have ha (i : RateIndex) : RateJetsOn U (fun t x => (densityRatesDirection (solve (packet y v t)) x).entry i) := by
    rcases i with ⟨k,i,j⟩ | ⟨i,j⟩ | ⟨⟩ | i | i | ⟨i,j⟩
    · simpa only [D, densityRatesDirection, DensityRates.entry, auxiliarySlot, mul_comm] using
        (hg (false, none) k).const_mul (kr i j)
    · have hs : RateJetsOn U (fun t x => ∑ k : Axis, D (false, some k) k t x) :=
        RateJetsOn.sum hU (fun k _ => hg (false, some k) k)
      have hadd := ((hg (false, some j) i).add hU (hg (false, some i) j)).add hU
        (hs.const_mul (-(2/3 * kr i j)))
      simpa only [D, densityRatesDirection, DensityRates.entry, Matrix.of_apply, longitudinal, divergence,
        auxiliarySlot, sub_eq_add_neg, neg_mul] using hadd
    · exact RateJetsOn.affine (A := 0) (B := 0) MemLp.zero MemLp.zero hr |>.congr hU
        (by intro t _ x; simp [densityRatesDirection, DensityRates.entry])
    · exact RateJetsOn.affine (A := 0) (B := 0) MemLp.zero MemLp.zero hr |>.congr hU
        (by intro t _ x; simp [densityRatesDirection, DensityRates.entry])
    · exact hg (true, none) i
    · exact hg (true, some j) i
  have hrate (i : RateIndex) : RateJetsOn U (massRayRate y solve v i) :=
    ((hf i).add hU (ha i)).congr hU fun t ht x => massRayRate_eq_free_add hy hv t (hstat t ht).2 i x
  refine ⟨hstat, fun i => (hrate i).smooth, fun t ht i => (hrate i).measurable t ht, ?_⟩
  choose G hG hb using fun i => (hrate i).envelope
  refine ⟨fun x => ∑ i, G i x, ?_, ?_⟩
  · simpa only [Finset.sum_apply] using memLp_finsetSum Finset.univ (fun i _ => hG i)
  · filter_upwards [ae_all_iff.mpr hb] with x hx
    exact ⟨Finset.sum_nonneg (fun i _ => (hx i).1), fun t ht i k hk =>
      ((hx i).2 t ht k hk).trans (Finset.single_le_sum (fun j _ => (hx j).1) (Finset.mem_univ i))⟩

/-- A joint auxiliary chart and the bounded coefficient jets give the
integrable mass envelope on the actual physical packet ray. -/
theorem onBranch_dominatedMassRay_of_joint {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hd : 0 < d) (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y (normalizedCovariance v) p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)))
    (hcoeff : ∀ i j x, ContDiffOn ℝ 2 (massRayCoefficient y solve (normalizedCovariance v) i j · x)
      (Metric.ball 0 ρ))
    (hmcoeff : ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ i j k, k ≤ 2 →
      AEStronglyMeasurable
        (fun x => iteratedDeriv k (massRayCoefficient y solve (normalizedCovariance v) i j · x) t) volume)
    (hbcoeff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ i j k, k ≤ 2 →
      ‖iteratedDeriv k (massRayCoefficient y solve (normalizedCovariance v) i j · x) t‖ ≤ L) :
    DominatedMassRay (massRayDensity y solve v) := by
  let r := min (d/2) (ρ/2)
  have hr : 0 < r := lt_min (half_pos hd) (half_pos hρ)
  have hsub : Metric.ball (0 : ℝ) r ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hρ.le))
  obtain ⟨hs, hc, hm, G, hG, hb⟩ := onBranch_massRayRate_jets h hd hy
    (normalizedCovariance_smooth hv) (normalizedCovariance_xNorm hv) hρ hjoint
  apply dominatedMassRay_of_normalized
  exact dominatedMassRay_of_canonical_rates hr hL hG hs (fun i j x => (hcoeff i j x).mono hsub) hc
    (fun t ht => hmcoeff t (hsub ht)) hm (hbcoeff.mono fun x hx t ht => hx t (hsub ht)) hb

/-- The remaining analytic inputs on the normalized signed covariance ray. -/
def WideMassRayBounds (y : Amp) (solve : Amp → Aux) (v : Amp) : Prop :=
  let u := normalizedCovariance v
  ∃ ρ > (0 : ℝ), ∃ L ≥ (0 : ℝ),
    (∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y u p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3))) ∧
    (∀ i j x, ContDiffOn ℝ 2 (massRayCoefficient y solve u i j · x) (Metric.ball 0 ρ)) ∧
    (∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ i j k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (massRayCoefficient y solve u i j · x) t) volume) ∧
    ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ i j k, k ≤ 2 →
      ‖iteratedDeriv k (massRayCoefficient y solve u i j · x) t‖ ≤ L

theorem WideMassRayBounds.dominated {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (hwide : WideMassRayBounds y solve v)
    (h : Canonical.BH.onBranch y a 6 d B solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) :
    DominatedMassRay (massRayDensity y solve v) := by
  obtain ⟨ρ, hρ, L, hL, hjoint, hcoeff, hm, hb⟩ := hwide
  exact onBranch_dominatedMassRay_of_joint h hd hy hv hρ hL hjoint hcoeff hm hb

/-- On any compact entrance set, each direction in each supplied finite
covariance decomposition has the integrated-action Hessian of the same
selected continuation solve, with a common chart radius and jet bound. -/
theorem continuation_finite_covariance_hessians
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {p : Composite.Prior} (D : ∀ a n, Difference p n (A.tangent a p.date))
    (hwide : ∀ a ∈ K, ∀ n, ∀ i : Fin (D a n).size,
      WideMassRayBounds (A.y a) (A.solve a) ((D a n).dir i)) :
    ∃ d > (0 : ℝ), ∃ B : ℕ → ℝ, ∀ a ∈ K,
      Canonical.BH.onBranch (A.y a) (A.a a) 6 d B (A.solve a) ∧
      ∀ n, ∀ i : Fin (D a n).size,
        let v := (D a n).dir i
        let F := fun t => Energy.action units (packet (A.y a) v t) 0
          (A.solve a (packet (A.y a) v t))
        ContDiffAt ℝ 2 F 0 ∧
        iteratedDeriv 2 F 0 = ∫ x, deriv (deriv (massRayDensity (A.y a) (A.solve a) v · x)) 0 := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨B, hB⟩, _⟩ := A.moves K hK
  refine ⟨d, hd, B, fun a ha => ⟨hB a (hKI ha), fun n i => ?_⟩⟩
  have hs := hB a (hKI ha)
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hv := ((D a n).regular i).2
  exact onBranch_massRay hs hd hy hv ((hwide a ha n i).dominated hs hd hy hv)


end QG.Scalar.Geometry.Dirichlet
