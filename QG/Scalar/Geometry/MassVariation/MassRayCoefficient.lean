import QG.Scalar.Geometry.MassVariation.MassRayRateJets
import QG.Scalar.Geometry.MassVariation.MassRayValueRange
import QG.Scalar.Geometry.MassVariation.MassRayCoefficientBounds

/-! Coefficient regularity and spatial measurability on the actual ray. -/

noncomputable section
open MeasureTheory Set
namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.BH.Calibration QG.Geometry QG.Geometry.Hamiltonian
set_option maxHeartbeats 1200000

private theorem densityRatesSmoothAt_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : DensityRates) (p : E) {n : WithTop ℕ∞} :
    DensityRatesSmoothAt (fun _ : E => D) n p :=
  ⟨fun _ _ _ => contDiffAt_const, fun _ _ => contDiffAt_const, contDiffAt_const,
    fun _ => contDiffAt_const, fun _ => contDiffAt_const, fun _ _ => contDiffAt_const⟩

/-- The actual coefficient is jointly smooth through order two on an open
parameter interval of stationary packets if the auxiliary values are
jointly smooth there. The free field in the metric is affine in the ray. -/
theorem massRayCoefficient_contDiffOn_of_joint {y v : Amp} {solve : Amp → Aux} {I : Set ℝ}
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) (hI : IsOpen I)
    (hstat : ∀ t ∈ I, Energy.Stationary units (packet y v t) 0 (solve (packet y v t)))
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 2
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y v p.1)) q p.2)
      (I ×ˢ (univ : Set Space3))) (i j : RateIndex) :
    ContDiffOn ℝ 2 (fun p : ℝ × Space3 => massRayCoefficient y solve v i j p.1 p.2)
      (I ×ˢ (univ : Set Space3)) := by
  let H (p : ℝ × Space3) := baseDensityValues units (packet y v p.1) (solve (packet y v p.1)) p.2
  have hU : IsOpen (I ×ˢ (univ : Set Space3)) := hI.prod isOpen_univ
  intro p hp
  have hslot (q : AuxiliarySlot) := (hjoint q).contDiffAt (hU.mem_nhds hp)
  have hpos (k : Component) : ContDiffAt ℝ 2
      (fun a : ℝ × Space3 => position (packet y v a.1) k a.2) p := by
    have he (a : ℝ × Space3) : position (packet y v a.1) k a.2 =
        position y k a.2 + a.1 * position (toEnergy units v) k a.2 := by
      have ha := (massRay_freeField_affine (hy 2) (hv 2) a.1).1 k
      simpa only [packet, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun ha a.2
    simp_rw [he]
    exact (((Energy.position_smooth hy k).comp contDiff_snd).add
      (contDiff_fst.mul ((Energy.position_smooth hv k).comp contDiff_snd))).contDiffAt
  have hH : DensityValuesSmoothAt H 2 p := by
    constructor
    · intro k l
      change ContDiffAt ℝ 2 (fun a : ℝ × Space3 =>
        (1 + auxiliarySlot (solve (packet y v a.1)) (false, none) a.2) * kr k l +
          units.kappa * position (packet y v a.1) (tt k l) a.2) p
      exact ((contDiffAt_const.add (hslot (false, none))).mul contDiffAt_const).add
        (contDiffAt_const.mul (hpos (tt k l)))
    · exact hslot (true, none)
    · intro k
      exact hslot (true, some k)
  have hdet : 0 < (H p).metric.det := ((hstat p.1 hp.1).margins p.2).1.det_pos
  have hf := (densityRatePair_smooth units hH (densityRatesSmoothAt_const (rateBasis i) p)
    (densityRatesSmoothAt_const (rateBasis j) p) hdet)
  change ContDiffWithinAt ℝ 2 (fun z : ℝ × Space3 => densityRatePair units
    (H z) (rateBasis i) (rateBasis j)) (I ×ˢ (univ : Set Space3)) p
  exact hf.contDiffWithinAt

/-- Joint coefficient regularity supplies pointwise time (C²) and
Lebesgue measurability of all coefficient time jets through order two. -/
theorem massRayCoefficient_timeJets_of_joint {y v : Amp} {solve : Amp → Aux} {I : Set ℝ}
    (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v)) (hI : IsOpen I)
    (hstat : ∀ t ∈ I, Energy.Stationary units (packet y v t) 0 (solve (packet y v t)))
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 2
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y v p.1)) q p.2)
      (I ×ˢ (univ : Set Space3))) :
    (∀ i j x, ContDiffOn ℝ 2 (massRayCoefficient y solve v i j · x) I) ∧
    ∀ t ∈ I, ∀ i j k, k ≤ 2 →
      AEStronglyMeasurable (fun x => iteratedDeriv k (massRayCoefficient y solve v i j · x) t) volume := by
  have h (i j : RateIndex) := massRayCoefficient_contDiffOn_of_joint hy hv hI hstat hjoint i j
  constructor
  · intro i j x
    let E (t : ℝ) : ℝ × Space3 := (t,x)
    have hE : ContDiff ℝ 2 E := contDiff_id.prodMk contDiff_const
    have hmaps : MapsTo E I (I ×ˢ (univ : Set Space3)) := fun t ht => ⟨ht, mem_univ x⟩
    have hc := (h i j).comp hE.contDiffOn hmaps
    simpa only [Function.comp_def, E] using hc
  · intro t ht i j k hk
    let F (p : ℝ × Space3) := massRayCoefficient y solve v i j p.1 p.2
    have hle : ((0 + k : ℕ) : WithTop ℕ∞) ≤ 2 := by
      rw [Nat.zero_add]
      exact_mod_cast hk
    have hF : ContDiffOn ℝ ((0 + k : ℕ) : WithTop ℕ∞) F (I ×ˢ (univ : Set Space3)) :=
      (h i j).of_le hle
    have hd := contDiffOn_iterated_timeDeriv_of_joint hI (n := 0) (k := k) hF
    let E (x : Space3) : ℝ × Space3 := (t,x)
    have hE : Continuous E := continuous_const.prodMk continuous_id
    have hmaps : MapsTo E univ (I ×ˢ (univ : Set Space3)) := fun x _ => ⟨ht, mem_univ x⟩
    have hc := (continuousOn_univ.mp (hd.continuousOn.comp hE.continuousOn hmaps)).aestronglyMeasurable
      (μ := (volume : Measure Space3))
    simpa only [Function.comp_def, F, E] using hc

/-- Joint auxiliary regularity and a uniform bound on the coefficient
time jets give the mass envelope on the same selected stationary ray.
Coefficient smoothness and measurability follow internally. -/
theorem onBranch_dominatedMassRay_of_joint_bounded {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hd : 0 < d) (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    {ρ L : ℝ} (hρ : 0 < ρ) (hL : 0 ≤ L)
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y (normalizedCovariance v) p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)))
    (hbcoeff : ∀ᵐ x ∂volume, ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ i j k, k ≤ 2 →
      ‖iteratedDeriv k (massRayCoefficient y solve (normalizedCovariance v) i j · x) t‖ ≤ L) :
    DominatedMassRay (massRayDensity y solve v) := by
  let r := min (d / 2) (ρ / 2)
  let I := Metric.ball (0 : ℝ) r
  have hr : 0 < r := lt_min (half_pos hd) (half_pos hρ)
  have hsub : I ⊆ Metric.ball 0 ρ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (half_le_self hρ.le))
  have hvs := normalizedCovariance_smooth hv
  obtain ⟨hs, hc, hm, G, hG, hb⟩ :=
    onBranch_massRayRate_jets h hd hy hvs (normalizedCovariance_xNorm hv) hρ hjoint
  have hj (q : AuxiliarySlot) := ((hjoint q).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)).mono
    (Set.prod_mono hsub (fun _ hx => hx))
  obtain ⟨hcoeff, hmcoeff⟩ := massRayCoefficient_timeJets_of_joint hy hvs Metric.isOpen_ball
    (fun t ht => (hs t ht).2) hj
  apply dominatedMassRay_of_normalized
  exact dominatedMassRay_of_canonical_rates hr hL hG hs hcoeff hc hmcoeff hm
    (hbcoeff.mono fun x hx t ht => hx t (hsub ht)) hb

/-- For the actual normalized covariance ray, the coefficient inputs
reduce to a bounded value range and determinant floor at the centre,
with uniformly bounded first and second time jets of the values. -/
theorem onBranch_dominatedMassRay_of_valueJets {y v : Amp} {a : Aux} {d : ℝ} {B : ℕ → ℝ}
    {solve : Amp → Aux} (h : Canonical.BH.onBranch y a 6 d B solve)
    (hd : 0 < d) (hy : SmoothEnergy y) (hv : SmoothEnergy (toEnergy units v))
    {ρ R m D : ℝ} (hρ : 0 < ρ) (hm : 0 < m) (hD : 0 ≤ D)
    (hjoint : ∀ q : AuxiliarySlot, ContDiffOn ℝ 4
      (fun p : ℝ × Space3 => auxiliarySlot (solve (packet y (normalizedCovariance v) p.1)) q p.2)
      (Metric.ball 0 ρ ×ˢ (univ : Set Space3)))
    (hvalues : let H (t : ℝ) (x : Space3) :=
      let p := packet y (normalizedCovariance v) t
      (baseDensityValues units p (solve p) x).coords
      (∀ x, ‖H 0 x‖ ≤ R ∧ m ≤ (DensityValues.ofCoords (H 0 x)).metric.det) ∧
      ∀ t ∈ Metric.ball (0 : ℝ) ρ, ∀ x, ContDiffAt ℝ 2 (H · x) t ∧
        ‖deriv (H · x) t‖ ≤ D ∧ ‖deriv (deriv (H · x)) t‖ ≤ D) :
    DominatedMassRay (massRayDensity y solve v) := by
  let H (t : ℝ) (x : Space3) := (baseDensityValues units
    (packet y (normalizedCovariance v) t) (solve (packet y (normalizedCovariance v) t)) x).coords
  have hstat (t : ℝ) (ht : t ∈ Metric.ball 0 ρ) (x : Space3) :
      ContDiffAt ℝ 2 (H · x) t ∧ ‖deriv (H · x) t‖ ≤ D ∧
        ‖deriv (deriv (H · x)) t‖ ≤ D := hvalues.2 t ht x
  obtain ⟨r, hr, K, hK, hdK, hKr⟩ := massRay_compact_value_range_of_deriv H hρ hm hD
    (fun x => (hvalues.1 x).1) (fun x => (hvalues.1 x).2)
    (fun t ht x => (hstat t ht x).1.differentiableAt (by norm_num))
    (fun t ht x => (hstat t ht x).2.1)
  let p := min r ρ
  have hp : 0 < p := lt_min hr hρ
  have hp₁ : Metric.ball (0 : ℝ) p ⊆ Metric.ball 0 r := Metric.ball_subset_ball (min_le_left _ _)
  have hp₂ : Metric.ball (0 : ℝ) p ⊆ Metric.ball 0 ρ := Metric.ball_subset_ball (min_le_right _ _)
  have hjet : ∀ t ∈ Metric.ball (0 : ℝ) p, ∀ x,
      ContDiffAt ℝ 2 (H · x) t ∧ H t x ∈ K ∧ ‖deriv (H · x) t‖ ≤ D ∧
        ‖deriv (deriv (H · x)) t‖ ≤ D := by
    intro t ht x
    obtain ⟨hs, h₁, h₂⟩ := hstat t (hp₂ ht) x
    exact ⟨hs, hKr t (hp₁ ht) x, h₁, h₂⟩
  obtain ⟨L, hL, hb⟩ := massRayCoefficient_bound_of_valueJets hK
    (fun z hz => (half_pos hm).trans_le (hdK z hz)) hD hjet
  exact onBranch_dominatedMassRay_of_joint_bounded h hd hy hv hp hL
    (fun q => (hjoint q).mono (Set.prod_mono hp₂ (fun _ hx => hx)))
    (.of_forall fun x t ht => hb t ht x)


end QG.Scalar.Geometry.Dirichlet
