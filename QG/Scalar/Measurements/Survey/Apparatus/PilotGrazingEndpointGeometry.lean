import QG.Scalar.Measurements.Survey.Apparatus.PilotBondiChart
import QG.Scalar.Measurements.Survey.Apparatus.PilotCompactTTLabel
import Mathlib.Topology.MetricSpace.Thickening

/-! Fixed endpoint footprints close to the actual upper Bondi face. -/

noncomputable section
open Filter Metric Set
open scoped Topology

namespace QG.Scalar.Laboratory.NativePilotAdmission
open ScalarModel Canonical

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {b : ℝ} {z : Label} {G : Canonical.Null.Diamond e b z}

/-- The spatial velocity of a grazing ray is bounded by the normal light
speed plus the magnitude of the radial shift. This pays the motion during
the powered time window without changing the endpoint footprint. -/
theorem pilotGrazing_position_lipschitz (J : PilotGrazingChart G)
    {τ V₀ : ℝ} {y p : ℝ → Space3} (hτ : τ ≤ J.T)
    (hRay : ScalarModel.Stations.ray G.g 0 τ y p)
    (hAnn : ∀ t ∈ Icc 0 τ, ‖y t‖ ∈ Ioo J.lo J.hi)
    (hShift : ∀ t ∈ Icc 0 τ, |J.V t ‖y t‖| ≤ V₀)
    {d t : ℝ} (hd : d ∈ Icc 0 τ) (ht : t ∈ Icc 0 τ) :
    dist (y t) (y d) ≤ (J.M + V₀) * |t - d| := by
  let v (s : ℝ) := (J.v s ‖y s‖ / ‖p s‖) • p s - J.V s ‖y s‖ • grazingUnitRadius (y s)
  have hSub : Icc (0 : ℝ) τ ⊆ Icc 0 J.T := Icc_subset_Icc_right hτ
  have hY (s : ℝ) (hs : s ∈ Icc 0 τ) : y s ≠ 0 :=
    norm_pos_iff.mp (J.radius_pos.trans (hAnn s hs).1)
  have hDy (s : ℝ) (hs : s ∈ Icc 0 τ) : HasDerivAt y (v s) s := by
    obtain ⟨hD,hD'⟩ := J.radial_smooth s (hSub hs) ‖y s‖ (hAnn s hs)
    exact (pilotGrazing_ray_equations hRay (fun a ha => J.radial_symbol a (hSub ha))
      hs (hY s hs) (hAnn s hs) hD hD').1
  have hBound (s : ℝ) (hs : s ∈ Icc 0 τ) : ‖v s‖ ≤ J.M + V₀ := by
    have hp := norm_pos_iff.mpr (hRay s hs).1
    unfold v
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_pos hp, div_mul_cancel₀ _ hp.ne', grazingUnitRadius_norm (hY s hs), mul_one]
    exact add_le_add (J.speed s (hSub hs) _ (hAnn s hs)) (hShift s hs)
  have hOrdered (a s : ℝ) (ha : a ∈ Icc 0 τ) (hs : s ∈ Icc 0 τ) (has : a ≤ s) :
      ‖y s - y a‖ ≤ (J.M + V₀) * (s-a) := by
    have hInterval : Icc a s ⊆ Icc 0 τ := Icc_subset_Icc ha.1 hs.2
    exact norm_image_sub_le_of_norm_deriv_le_segment'
      (fun j hj => (hDy j (hInterval hj)).hasDerivWithinAt)
      (fun j hj => hBound j (hInterval (Ico_subset_Icc_self hj))) s ⟨has,le_rfl⟩
  rcases le_total d t with h | h
  · rw [dist_eq_norm, abs_of_nonneg (sub_nonneg.mpr h)]
    exact hOrdered d t hd ht h
  · rw [dist_comm, dist_eq_norm, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
    exact hOrdered t d ht hd h

/-- The Gram correction preserves the common scaled support envelope.
Its radial bound is measured about the original endpoint at the switch date. -/
theorem pilotGrazing_scaledSupport_dist_le {S : Set Space3} {R ℓ : ℝ} {q v : Space3}
    (hR : ∀ y ∈ S, ‖y‖ ≤ R) (hq : q ∈ grazingDilatedSupport S v ℓ) :
    dist q v ≤ |ℓ| * R := by
  obtain ⟨y,hy,rfl⟩ := hq
  rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_left (hR y hy) (abs_nonneg _)

/-- The stationary reciprocal support stays close to the moving ray
throughout the powered dates. The two costs are the physical support
radius and the radial ADM speed times the powered time radius. -/
theorem pilotGrazing_fixedSupport_close (J : PilotGrazingChart G)
    {τ V₀ : ℝ} {y p : ℝ → Space3} (hτ : τ ≤ J.T)
    (hRay : ScalarModel.Stations.ray G.g 0 τ y p)
    (hAnn : ∀ t ∈ Icc 0 τ, ‖y t‖ ∈ Ioo J.lo J.hi)
    (hShift : ∀ t ∈ Icc 0 τ, |J.V t ‖y t‖| ≤ V₀)
    {d σ ℓ R η : ℝ} {dates : Set ℝ} {S : Set Space3} (hd : d ∈ Icc 0 τ)
    (hSpeed : 0 ≤ J.M + V₀) (hDates : dates ⊆ Icc 0 τ)
    (hTime : ∀ t ∈ dates, |t - d| ≤ σ) (hR : ∀ q ∈ S, ‖q‖ ≤ R)
    (hBudget : |ℓ| * R + (J.M + V₀) * σ ≤ η) :
    ∀ t ∈ dates, ∀ q ∈ grazingDilatedSupport S (y d) ℓ, dist q (y t) ≤ η := by
  intro t ht q hq
  have hMove := pilotGrazing_position_lipschitz J hτ hRay hAnn hShift hd (hDates ht)
  rw [dist_comm] at hMove
  exact (dist_triangle q (y d) (y t)).trans
    ((add_le_add (pilotGrazing_scaledSupport_dist_le hR hq)
      (hMove.trans (mul_le_mul_of_nonneg_left (hTime t ht) hSpeed))).trans hBudget)

private theorem grazing_direction_dist_le {y q : Space3} (hy : y ≠ 0) (hq : q ≠ 0) :
    dist (StationPlacement.direction q) (StationPlacement.direction y) ≤ 2 * dist q y / ‖y‖ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have hq' : ‖q‖ ≠ 0 := norm_ne_zero_iff.mpr hq
  have hEq : StationPlacement.direction q - StationPlacement.direction y =
      ‖y‖⁻¹ • (q-y) + ((‖y‖-‖q‖) / ‖y‖) • grazingUnitRadius q := by
    change ‖q‖⁻¹ • q - ‖y‖⁻¹ • y = _
    rw [grazingUnitRadius, smul_sub, smul_smul, sub_add_eq_add_sub, ← add_smul]
    have h : ‖y‖⁻¹ + ((‖y‖-‖q‖) / ‖y‖) * ‖q‖⁻¹ = ‖q‖⁻¹ := by
      field_simp
      ring
    rw [h]
  rw [dist_eq_norm, hEq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn), abs_div, abs_of_pos hn, grazingUnitRadius_norm hq, mul_one]
  have hGap : |‖y‖-‖q‖| ≤ dist q y := by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact dist_norm_norm_le _ _
  rw [← dist_eq_norm, inv_mul_eq_div]
  calc
    dist q y / ‖y‖ + |‖y‖-‖q‖| / ‖y‖ ≤ dist q y / ‖y‖ + dist q y / ‖y‖ :=
      add_le_add (le_refl _) (div_le_div_of_nonneg_right hGap hn.le)
    _ = 2 * dist q y / ‖y‖ := by ring

private theorem grazing_bondi_distance {A : PilotRadialADM G} (F : PilotBondiFace A)
    {t : ℝ} (ht : t ∈ Ico 0 F.time) {q : Space3} (hq : q ≠ 0) :
    dist (t,q) (ScalarModel.Null.radialMap G.q (0,F.parameter t) (StationPlacement.direction q)) =
      |F.radius t - ‖q‖| := by
  have ht' : t ∈ Ioo (-F.time) F.time :=
    ⟨(neg_lt_zero.mpr F.time_pos).trans_le ht.1,ht.2⟩
  have hq' : ‖q‖ • StationPlacement.direction q = q := by
    rw [StationPlacement.direction, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hq), one_smul]
  rw [ScalarModel.Null.radialMap, F.graph t ht', Prod.dist_eq]
  calc
    _ = ‖q - F.radius t • StationPlacement.direction q‖ := by
      change max (dist t t) (dist q (F.radius t • StationPlacement.direction q)) = _
      rw [dist_self, max_eq_right dist_nonneg, dist_eq_norm]
    _ = ‖(‖q‖ - F.radius t) • StationPlacement.direction q‖ := by rw [sub_smul,hq']
    _ = _ := by rw [norm_smul, Real.norm_eq_abs,
                    show ‖StationPlacement.direction q‖ = 1 from grazingUnitRadius_norm hq,
                    mul_one, abs_sub_comm]

/-- A fixed compact bank has an explicit radial gap throughout both the
powered time and the predicted-to-actual face comparison. Domain membership
is the remaining causal input. Compactness yields the two open ball clearances
in the original placement predicate from that input and the angular margin. -/
theorem pilotGrazingEndpoint_fits {A : PilotRadialADM G} (F : PilotBondiFace A)
    (O : ScalarModel.Null.Disk) {dates : Set ℝ} {Y : Set Space3} (hdc : IsCompact dates)
    (hYc : IsCompact Y) (hDates : dates ⊆ (Ico 0 F.time) ∩ G.slab)
    (hInside : dates ×ˢ Y ⊆ G.domain) {R : ℝ → ℝ} {y : ℝ → Space3}
    {depth lo width : ℝ} {N : ℕ} (hN : 0 < N) (hDepth : 0 < depth)
    (hlo : depth / (8*N) < lo) (hAngular : 2 * (depth / (8*N)) / lo < O.radius / 2)
    (hWidth : 3 * depth / N ≤ width)
    (hRay : ∀ t ∈ dates, lo ≤ ‖y t‖ ∧ depth / (2*N) ≤ R t - ‖y t‖ ∧
      R t - ‖y t‖ ≤ 2 * depth / N ∧
      ball (StationPlacement.direction (y t)) (O.radius / 2) ⊆ O.region)
    (hFace : ∀ t ∈ dates, |F.radius t - R t| ≤ depth / (8*N))
    (hSupport : ∀ t ∈ dates, ∀ q ∈ Y, dist q (y t) ≤ depth / (8*N)) :
    (∀ t ∈ dates, ∀ q ∈ Y, depth / (4*N) ≤ F.radius t - ‖q‖ ∧
      F.radius t - ‖q‖ ≤ 3 * depth / N) ∧
    StationPlacement.fits G G.domain (Ioc 0 G.rim) O width dates (fun _ => Y) := by
  have hn : (0 : ℝ) < N := by exact_mod_cast hN
  let η := depth / (8 * (N : ℝ))
  have hη : 0 < η := by dsimp only [η]; positivity
  have hl : 0 < lo := hη.trans hlo
  have hPoint (t : ℝ) (ht : t ∈ dates) (q : Space3) (hq : q ∈ Y) :
      q ≠ 0 ∧ StationPlacement.direction q ∈ O.region ∧
        depth / (4*N) ≤ F.radius t - ‖q‖ ∧ F.radius t - ‖q‖ ≤ 3 * depth / N := by
    obtain ⟨hy,hGap,hGap',hDisk⟩ := hRay t ht
    have hn' := (dist_norm_norm_le q (y t)).trans (hSupport t ht q hq)
    rw [Real.dist_eq, abs_le] at hn'
    have hqPos : 0 < ‖q‖ := by dsimp [η] at hη hlo; linarith [hn'.1]
    have hy' := norm_pos_iff.mp (hl.trans_le hy)
    have hq' := norm_pos_iff.mp hqPos
    have hr := grazing_direction_dist_le hy' hq'
    have hDist := hr.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hSupport t ht q hq) (by norm_num)) (norm_nonneg _))
    have hm := hDist.trans (div_le_div_of_nonneg_left (by positivity : 0 ≤ 2 * η) hl hy)
    have hClose := hFace t ht
    rw [abs_le] at hClose
    have hL : depth / (4 * (N : ℝ)) = 2 * η := by dsimp only [η]; field_simp; ring
    have hM : depth / (2 * (N : ℝ)) = 4 * η := by dsimp only [η]; field_simp; ring
    have hU : 3 * depth / (N : ℝ) - 2 * depth / (N : ℝ) = 8 * η := by
      dsimp only [η]; field_simp; ring
    refine ⟨hq',hDisk (mem_ball.mpr (hm.trans_lt hAngular)),?_⟩
    constructor
    · rw [hL]
      rw [hM] at hGap
      change -η ≤ ‖q‖ - ‖y t‖ ∧ ‖q‖ - ‖y t‖ ≤ η at hn'
      change -η ≤ F.radius t - R t ∧ F.radius t - R t ≤ η at hClose
      linarith only [hGap,hn'.2,hClose.1]
    · change -η ≤ ‖q‖ - ‖y t‖ ∧ ‖q‖ - ‖y t‖ ≤ η at hn'
      change -η ≤ F.radius t - R t ∧ F.radius t - R t ≤ η at hClose
      linarith only [hGap',hn'.1,hClose.2,hU,hη]
  refine ⟨fun t ht q hq => (hPoint t ht q hq).2.2,?_⟩
  by_cases hEmpty : dates = ∅
  · exact ⟨1, zero_lt_one, by simp [hEmpty]⟩
  obtain ⟨t₀,ht₀⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
  have hDomain : IsOpen G.domain := by rw [G.diamond]; exact isOpen_interior
  obtain ⟨ε,hε,hCollar⟩ := (hdc.prod hYc).exists_thickening_subset_open hDomain hInside
  have hAng : IsCompact (StationPlacement.direction '' Y) :=
    hYc.image_of_continuousOn ((continuous_norm.continuousOn.inv₀
      (fun q hq => norm_ne_zero_iff.mpr (hPoint t₀ ht₀ q hq).1)).smul continuous_id.continuousOn)
  have hAngMem : StationPlacement.direction '' Y ⊆ O.region := by
    rintro _ ⟨q,hq,rfl⟩
    exact (hPoint t₀ ht₀ q hq).2.1
  obtain ⟨ε',hε',hAngularCollar⟩ := hAng.exists_thickening_subset_open isOpen_ball hAngMem
  refine ⟨min ε ε',lt_min hε hε',fun t ht => ⟨(hDates ht).2,?_⟩⟩
  intro q hq
  obtain ⟨hq',_,hGap,hGap'⟩ := hPoint t ht q hq
  refine ⟨(ball_subset_ball (min_le_left _ _)).trans
      ((ball_subset_thickening (show (t,q) ∈ dates ×ˢ Y from ⟨ht,hq⟩) ε).trans hCollar),
    hq', (ball_subset_ball (min_le_right _ _)).trans
      ((ball_subset_thickening (mem_image_of_mem _ hq) ε').trans hAngularCollar),
    F.parameter t,F.original_face t (hDates ht).1,?_⟩
  change dist (t,q) (ScalarModel.Null.radialMap G.q (0,F.parameter t) (StationPlacement.direction q)) ≤ width
  rw [grazing_bondi_distance F (hDates ht).1 hq', abs_of_nonneg (le_trans (by positivity) hGap)]
  exact hGap'.trans hWidth

end QG.Scalar.Laboratory.NativePilotAdmission
