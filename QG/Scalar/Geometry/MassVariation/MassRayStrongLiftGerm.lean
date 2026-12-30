import QG.Scalar.Geometry.MassVariation.MassRayActualValueCoordinates
import QG.Scalar.Geometry.Dirichlet.TranslationLaw

/-! Joint ray regularity from the analytic translated stationary graph
and its transfer along the selected solve's germ. -/

noncomputable section
open Filter Set Metric
open scoped Topology ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.ScalarModel.BH QG.Geometry QG.Canonical
open QG.Canonical.BH.Calibration QG.Canonical.BH.RegularFlow

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000

theorem joint_auxiliary_ray_of_translated_graph {y v : Amp}
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (n : ℕ)
    {I : Set ℝ} {w : Phase → Auxiliary 2} {f : ℝ → Aux}
    (han : ∀ t ∈ I, ∀ x : Space3,
      ContDiffAt ℝ n w (coordinates 2 (DS.translate (-x) (y + t • v))))
    (he : ∀ t ∈ I, ∀ x : Space3, w (coordinates 2 (DS.translate (-x) (y + t • v))) =
      auxShift x (w (coordinates 2 (y + t • v))))
    (hrealize : ∀ t ∈ I, f t = realizeAux (w (coordinates 2 (y + t • v))))
    (q : AuxiliarySlot) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (f p.1) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  let F (p : ℝ × Space3) := coordinates 2 (DS.translate (-p.2) (y + p.1 • v))
  have hF : ContDiff ℝ n F := by
    have heq (p : ℝ × Space3) :
        F p = coordinates 2 (DS.translate (-p.2) y) +
          p.1 • coordinates 2 (DS.translate (-p.2) v) := by
      have ha : DS.translate (-p.2) (y + p.1 • v) =
          DS.translate (-p.2) y + p.1 • DS.translate (-p.2) v := by
        funext k
        simp only [DS.translate, Pi.add_apply, Pi.smul_apply, smul_add]
        rw [smul_comm]
      change coordinates 2 (DS.translate (-p.2) (y + p.1 • v)) = _
      rw [ha, coordinates_add (X_translate (hy 2) _) (x_smul _ (X_translate (hv 2) _)),
        coordinates_smul _ (X_translate (hv 2) _)]
    rw [funext heq]
    exact ((contDiff_coordinates_translate_neg hy 2 n).comp contDiff_snd).add
      (contDiff_fst.smul ((contDiff_coordinates_translate_neg hv 2 n).comp contDiff_snd))
  let D : Auxiliary 2 →L[ℝ] ℝ := scalarValue 0 ∘L slot q
  have hgraph : ContDiffOn ℝ n (D ∘ w ∘ F) (I ×ˢ (univ : Set Space3)) := by
    intro p hp
    exact (D.contDiff.contDiffAt.comp p ((han p.1 hp.1 p.2).comp p hF.contDiffAt)).contDiffWithinAt
  apply hgraph.congr
  intro p hp
  symm
  have hD (a : Auxiliary 2) : D a = auxiliarySlot (realizeAux a) q 0 :=
    (congrFun (auxiliarySlot_realizeAux a q) 0).symm
  change D (w (coordinates 2 (DS.translate (-p.2) (y + p.1 • v)))) = _
  rw [hD, he p.1 hp.1 p.2, auxiliarySlot_realizeAux_shift, zero_add, hrealize p.1 hp.1]

/-- The strong stationary solution has joint space and parameter regularity
on every affine energy ray inside its stationary ball. -/
theorem StationaryEnergy.auxiliary_ray_contDiffOn {c : Constants} (B : StationaryEnergy c)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (n : ℕ)
    {I : Set ℝ} (hball : ∀ t ∈ I, inBall B.radius (y + t • v)) (q : AuxiliarySlot) :
    ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (B.lift (y + p.1 • v)) q p.2)
      (I ×ˢ (univ : Set Space3)) := by
  apply joint_auxiliary_ray_of_translated_graph hy hv n (w := B.w) _ _ (fun _ _ => rfl) q
  · intro t ht x
    apply (B.graph_analytic _ ?_).contDiffAt
    rw [mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm (X_translate (hball t ht).1 (-x))).trans_lt
      (by simpa only [xNorm_translate] using (hball t ht).2)
  · intro t ht x
    exact B.graph_translate (hball t ht) x

/-- Germ equality of the physical auxiliary functions transfers joint
regularity on a smaller signed ball. -/
theorem joint_auxiliary_ray_of_germ {f g : ℝ → Aux} (n : ℕ)
    (he : f =ᶠ[𝓝 0] g)
    (hg : ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
      ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (g p.1) q p.2)
        (Metric.ball 0 ρ ×ˢ (univ : Set Space3))) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
      ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (f p.1) q p.2)
        (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨ρ, hρ, hg⟩ := hg
  obtain ⟨δ, hδ, hEq⟩ := Metric.eventually_nhds_iff.mp he
  refine ⟨min ρ δ, lt_min hρ hδ, fun q => ?_⟩
  apply ((hg q).mono (prod_mono (Metric.ball_subset_ball (min_le_left ρ δ)) (fun _ hx => hx))).congr
  intro p hp
  rw [hEq (Metric.ball_subset_ball (min_le_right ρ δ) hp.1)]

private theorem eventually_affine_small {y v : Amp} {r : ℝ}
    (hy : inBall r y) (hv : SmoothEnergy v) :
    ∀ᶠ t : ℝ in 𝓝 0, inBall r (y + t • v) := by
  have hc : ContinuousAt (fun t : ℝ => |t| * xNorm 2 v) 0 :=
    (continuous_abs.mul continuous_const).continuousAt
  have hs : |(0 : ℝ)| * xNorm 2 v < r - xNorm 2 y := by simpa using sub_pos.mpr hy.2
  filter_upwards [hc.eventually (gt_mem_nhds hs)] with t ht
  have ht' : |t| * xNorm 2 v < r - xNorm 2 y := ht
  refine ⟨x_add hy.1 (x_smul t (hv 2)), (xNorm_add_le hy.1 (x_smul t (hv 2))).trans_lt ?_⟩
  rw [xNorm_smul t (hv 2)]
  linarith only [ht']

/-- The actual affine ray inherits joint regularity wherever it has the
same germ as the strong stationary lift inside the order-two ball. -/
theorem StationaryEnergy.auxiliary_ray_contDiffOn_of_germ (B : StationaryEnergy units)
    {y v : Amp} (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hb : inBall B.radius y)
    {f : ℝ → Aux} (he : f =ᶠ[𝓝 0] fun t => B.lift (y + t • v)) (n : ℕ) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot,
      ContDiffOn ℝ n (fun p : ℝ × Space3 => auxiliarySlot (f p.1) q p.2)
        (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_affine_small hb hv)
  exact joint_auxiliary_ray_of_germ n he ⟨ρ, hρ, fun q =>
    B.auxiliary_ray_contDiffOn hy hv n hball q⟩

/-- On the actual overlap, the strong Einstein lift and the selected
stationary solve have the same physical germ by small-class uniqueness.
The order-six branch already supplies all the required finite norms. -/
theorem StationaryEnergy.selected_affine_ray_eq_of_smallAux_norm (B : StationaryEnergy units)
    {y v : Amp} {a : Aux} {d : ℝ} {C : ℕ → ℝ} {solve : Amp → Aux}
    (hbranch : Canonical.BH.onBranch y a 6 d C solve) (hd : 0 < d)
    (hy : SmoothEnergy y) (hv : SmoothEnergy v) (hb : inBall B.radius y)
    (hsmall : ∀ᶠ t : ℝ in 𝓝 0,
      SmallBranch.auxNorm (solve (y + t • v)) < B.stationaryBranch.auxRadius) :
    (fun t : ℝ => solve (y + t • v)) =ᶠ[𝓝 0] fun t => B.lift (y + t • v) := by
  have hc : ContinuousAt (fun t : ℝ => |t| * xNorm 6 v) 0 :=
    (continuous_abs.mul continuous_const).continuousAt
  have hzero : |(0 : ℝ)| * xNorm 6 v < d := by simpa using hd
  filter_upwards [eventually_affine_small hb hv, hc.eventually (gt_mem_nhds hzero), hsmall]
    with t ht ht' hs
  have hnear : xNorm 6 (y + t • v - y) < d := by
    rw [add_comm y, add_sub_cancel_right, xNorm_smul t (hv 6)]
    exact ht'
  have hu : SmoothEnergy (y + t • v) := fun m => x_add (hy m) (x_smul t (hv m))
  exact B.stationaryBranch.unique _ ht hu _ (hbranch.2 _ hu hnear).1
    ⟨onBranch_memLp_derivative hbranch hu hnear, hs⟩

/-- Pointwise solutions on the order-six chart lie in the small class if
the zeroth jet bound is below the auxiliary radius after summing the
order-one through order-three gradient coordinates. -/
theorem onBranch_auxNorm_le_zeroth_bound {y u : Amp} {a : Aux} {d : ℝ} {C : ℕ → ℝ}
    {solve : Amp → Aux} (hbranch : Canonical.BH.onBranch y a 6 d C solve)
    (hu : SmoothEnergy u) (hnear : xNorm 6 (u - y) < d) :
    SmallBranch.auxNorm (solve u) ≤ (Fintype.card SmallBranch.AuxCoordinate : ℝ) * C 0 := by
  classical
  have hnorm := ((hbranch.2 u hu hnear).2.2 (0 : Amp) x_zero (by simp) 0).2
  have hjet : jetAux (fun h : ℝ => solve (u + h • (0 : Amp))) 0 = solve u := by
    simp only [jetAux, iteratedDeriv_zero, smul_zero, add_zero]
  rw [hjet] at hnorm
  unfold SmallBranch.auxNorm
  calc
    _ ≤ ∑ _ : SmallBranch.AuxCoordinate, C 0 := by
      apply Finset.sum_le_sum
      intro q _
      have hmem := onBranch_memLp_derivative hbranch hu hnear q
      have hb := (derivative_eLpNorm_le_constraintsNorm (solve u) q).trans hnorm
      have hC : 0 ≤ C 0 := ((hbranch.2 u hu hnear).2.2 (0 : Amp) x_zero (by simp) 0).1
      simpa only [SmallBranch.auxCoordinates, dite_eq_left hmem, MeasureTheory.Lp.norm_toLp,
        ENNReal.toReal_ofReal hC] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
    _ = _ := by simp

/-- At an entrance where the selected continuation branch stays in the
strong stationary class, the normalized actual covariance ray has joint
regularity in every finite order. -/
theorem continuation_joint_auxiliary_ray_on_strong_overlap (B : StationaryEnergy units)
    {P : ScalarModel.BH.Shape} {δ J : ℝ} {g : ScalarModel.BH.Geometry P δ}
    (A : Canonical.BH.Continuation g J) {K : Set ℝ} (hK : IsCompact K)
    {a : ℝ} (ha : a ∈ K) {v : Amp} (hv : SmoothEnergy (toEnergy units v))
    (hb : inBall B.radius (A.y a))
    (hsmall : ∀ᶠ t : ℝ in 𝓝 0,
      SmallBranch.auxNorm (A.solve a (packet (A.y a) (normalizedCovariance v) t)) <
        B.stationaryBranch.auxRadius) (n : ℕ) :
    ∃ ρ > (0 : ℝ), ∀ q : AuxiliarySlot, ContDiffOn ℝ n (fun p : ℝ × Space3 =>
      auxiliarySlot (A.solve a (packet (A.y a) (normalizedCovariance v) p.1)) q p.2)
        (Metric.ball 0 ρ ×ˢ (univ : Set Space3)) := by
  obtain ⟨I, _, _, hKI, _, _, _, d, hd, _, _, _, ⟨C, hC⟩, _⟩ := A.moves K hK
  have hy : SmoothEnergy (A.y a) := (A.lift a).2.1
  have hw := normalizedCovariance_smooth hv
  exact B.auxiliary_ray_contDiffOn_of_germ hy hw hb
    (B.selected_affine_ray_eq_of_smallAux_norm (hC a (hKI ha)) hd hy hw hb hsmall) n


end QG.Scalar.Geometry.Dirichlet
