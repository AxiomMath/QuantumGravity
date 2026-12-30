import QG.Scalar.Geometry.Dirichlet.DirichletSolve
import QG.Scalar.Geometry.Dirichlet.FieldFinite
import QG.Scalar.Geometry.Dirichlet.FieldMargins
import QG.Scalar.Geometry.Dirichlet.WeakCritical
import QG.Scalar.Geometry.Dirichlet.WeakDerivatives

/-! The analytic zero graph gives the canonical zero-source stationary class. -/

noncomputable section
open Filter
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Canonical.SmallBranch

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- A zero of the represented functional remains a zero under simultaneous
translation of the phase data and completed auxiliary fields. -/
theorem represented_zero_translate {c : Constants}
    {F : Phase × Auxiliary 2 → Auxiliary 2 →L[ℝ] ℝ} {ε : ℝ}
    (hr : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → ∀ b : TestAux,
      F (coordinates 2 y, p) (includeAux 2 b) =
        weakVariation c y (realizeAux p) (testAux (ellipticAux b)))
    {y : Amp} {p : Auxiliary 2} (hy : SmoothEnergy y) (hp : xNorm 2 y + ‖p‖ < ε)
    (hz : F (coordinates 2 y, p) = 0) (x : Space3) :
    F (coordinates 2 (DS.translate (-x) y), auxShift x p) = 0 := by
  have htest (b : TestAux) : weakVariation c y (realizeAux p) (testAux b) = 0 := by
    obtain ⟨a, rfl⟩ := ellipticAux_surjective b
    rw [← hr y p hy hp a, hz, _root_.zero_apply]
  have hsmall : xNorm 2 (DS.translate (-x) y) + ‖auxShift x p‖ < ε := by
    rwa [xNorm_translate, (auxShift x).norm_map]
  let G := F (coordinates 2 (DS.translate (-x) y), auxShift x p)
  apply ContinuousLinearMap.ext
  intro a
  have he : (fun b => G b) = (fun _ : Auxiliary 2 => 0) := by
    apply (dense_aux 2).equalizer G.continuous continuous_const
    funext b
    change F (coordinates 2 (DS.translate (-x) y), auxShift x p) (includeAux 2 b) = 0
    rw [hr _ _ (smoothEnergy_translate hy (-x)) hsmall b, realizeAux_shift]
    have h := weakVariation_shift c y (realizeAux p)
      (testAux (shiftTestAux (-x) (ellipticAux b))) x
    rw [← testAux_shiftTestAux, shiftTestAux_cancel_neg] at h
    exact h.trans (htest _)
  exact congrFun he a

/-- The analytic strong equation gives a smooth physical stationary lift
and uniqueness in one fixed ball of canonical auxiliary derivatives. -/
theorem stationaryClass_of_represented (c : Constants)
    (F : Phase × Auxiliary 2 → Auxiliary 2 →L[ℝ] ℝ)
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : ∀ x : Phase, ∀ a b : TestAux,
      fderiv ℝ F 0 (x, includeAux 2 a) (includeAux 2 b) =
        ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
          (differentiate (List.ofFn i.2) b))
    (hr : ∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → ∀ b : TestAux,
      F (coordinates 2 y, p) (includeAux 2 b) =
        weakVariation c y (realizeAux p) (testAux (ellipticAux b))) :
    ∃ w : Phase → Auxiliary 2, w 0 = 0 ∧ HasFDerivAt w (0 : Phase →L[ℝ] Auxiliary 2) 0 ∧
      ∃ r > (0 : ℝ), AnalyticOnNhd ℝ w (Metric.ball 0 r) ∧
        Nonempty (StationaryClass c r (fun y => realizeAux (w (coordinates 2 y)))) ∧
        (∀ y, inBall r y → SmoothEnergy y → Energy.Stationary c y 0 (realizeAux (w (coordinates 2 y)))) ∧
        ∃ K > (0 : ℝ), ∀ z ∈ Metric.ball (0 : Phase) r, ‖w z‖ ≤ K * ‖z‖ ^ 2 := by
  obtain ⟨w, hw, hdw, a, ha₀, d, hd₀, K, hK, hgraph⟩ := solve_near_vacuum c F ha hz hd
  obtain ⟨ε, hε, hrep⟩ := hr
  obtain ⟨m, hm, hmargins⟩ := realizeAux_stationary_margins c
  obtain ⟨g, hg, hregular⟩ := realizeAux_regularPoint c
  obtain ⟨f, hf, hfinite⟩ := realizeAux_finite c
  obtain ⟨C, hC, hrecover⟩ := exists_auxiliary_of_stationary
  let δ := min d (min ε (min m (min g f)))
  have hδ : 0 < δ := lt_min hd₀ (lt_min hε (lt_min hm (lt_min hg hf)))
  have hδd : δ ≤ d := min_le_left _ _
  have hδε : δ ≤ ε := (min_le_right _ _).trans (min_le_left _ _)
  have hδm : δ ≤ m := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδg : δ ≤ g := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_left _ _)))
  have hδf : δ ≤ f := (min_le_right _ _).trans ((min_le_right _ _).trans
    ((min_le_right _ _).trans (min_le_right _ _)))
  let R := (δ / 2) / C
  have hR : 0 < R := div_pos (half_pos hδ) hC
  let N := (Fintype.card AuxCoordinate : ℝ) + 1
  have hN : 0 < N := by dsimp [N]; positivity
  have hcard : (Fintype.card AuxCoordinate : ℝ) ≤ N := by dsimp [N]; linarith
  have hnear : ∀ᶠ z in 𝓝 (0 : Phase), ‖w z‖ < min (δ / 2) (R / N) :=
    hdw.continuousAt.norm.tendsto.eventually_lt_const
      (by simpa only [hw, norm_zero] using lt_min (half_pos hδ) (div_pos hR hN))
  obtain ⟨b, hb, hlocal⟩ := Metric.eventually_nhds_iff.mp hnear
  let r := min a (min b (δ / 2))
  have hpositive : 0 < r := lt_min ha₀ (lt_min hb (half_pos hδ))
  have hra : r ≤ a := min_le_left _ _
  have hrb : r ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have hrδ : r ≤ δ / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have hNorm (y : Amp) (hy : inBall r y) : ‖coordinates 2 y‖ < r :=
    (coordinates_norm_le_xNorm hy.1).trans_lt hy.2
  have hlocal' (y : Amp) (hy : inBall r y) : ‖w (coordinates 2 y)‖ < min (δ / 2) (R / N) :=
    hlocal (by rw [dist_zero_right]; exact (hNorm y hy).trans_le hrb)
  have hpair (y : Amp) (hy : inBall r y) : xNorm 2 y + ‖w (coordinates 2 y)‖ < δ :=
    (add_lt_add (hy.2.trans_le hrδ) ((lt_min_iff.mp (hlocal' y hy)).1)).trans_eq (add_halves δ)
  have hroot (y : Amp) (hy : inBall r y) : F (coordinates 2 y, w (coordinates 2 y)) = 0 := by
    obtain ⟨_, hd', _, he⟩ := hgraph _ ((hNorm y hy).trans_le hra)
    exact (he _ hd').2 rfl
  have hsmooth (y : Amp) (hy : inBall r y) (hyS : SmoothEnergy y) :
      ∀ u ∈ auxFields (realizeAux (w (coordinates 2 y))), ∀ n : ℕ, ContDiff ℝ n u := by
    have hyx (x : Space3) : inBall r (DS.translate (-x) y) :=
      ⟨X_translate hy.1 (-x), by simpa only [xNorm_translate] using hy.2⟩
    refine auxFields_contDiff_of_analytic_orbit hyS w
      (fun x => (hgraph _ ((hNorm _ (hyx x)).trans_le hra)).1) (fun x => ?_)
    have hzero := represented_zero_translate hrep hyS ((hpair y hy).trans_le hδε) (hroot y hy) x
    have hdx : ‖auxShift x (w (coordinates 2 y))‖ < d := by
      rw [(auxShift x).norm_map]
      exact (hgraph _ ((hNorm y hy).trans_le hra)).2.1
    exact (((hgraph _ ((hNorm _ (hyx x)).trans_le hra)).2.2.2 _ hdx).1 hzero).symm
  have hstationary (y : Amp) (hy : inBall r y) (hyS : SmoothEnergy y) :
      Energy.Stationary c y 0 (realizeAux (w (coordinates 2 y))) := by
    let p := w (coordinates 2 y)
    have hh := hpair y hy
    have hS := hsmooth y hy hyS
    have hreg := hregular y p hyS (hh.trans_le hδg) hS
    have hfin := hfinite y p hyS (hh.trans_le hδf)
    refine ⟨realizeAux_stationary_regular hS, realizeAux_stationary_dirichlet p,
      hmargins y p hyS (hh.trans_le hδm), hfin, ?_, ?_⟩
    · exact (stationaryCritical_iff_zero c y _ _ (hrep y p hyS (hh.trans_le hδε))
        hreg hyS hS hfin).1 (hroot y hy)
    · exact fun _ _ hv hv' => zeroSource_planes_of_regular hreg hyS hS hfin hv hv'
  have hclass : StationaryClass c r (fun y => realizeAux (w (coordinates 2 y))) := by
    refine ⟨R, hR, ?_, ?_, ?_⟩
    · intro y hy hyS
      apply smallAux_realizeAux (hsmooth y hy hyS)
      exact (mul_le_mul_of_nonneg_right hcard (norm_nonneg _)).trans_lt
        (by rw [mul_comm]; exact (lt_div_iff₀ hN).mp (lt_min_iff.mp (hlocal' y hy)).2)
    · intro y hy hyS u hu hus
      obtain ⟨p, rfl, _, hp⟩ := hrecover hu hus
      have hpδ : ‖p‖ < δ / 2 := hp.trans_lt (by
        have h := (lt_div_iff₀ hC).mp hus.2
        rwa [mul_comm] at h)
      have hsum : xNorm 2 y + ‖p‖ < δ :=
        (add_lt_add (hy.2.trans_le hrδ) hpδ).trans_eq (add_halves δ)
      have hpzero := (stationaryCritical_iff_zero c y _ _ (hrep y p hyS (hsum.trans_le hδε))
        (Energy.regularPoint_of_stationary hu hyS) hyS (fun u hu' => (hu.regular u hu').1)
        hu.defined).2 hu.critical
      have hpD : ‖p‖ < d := hpδ.trans_le ((half_le_self hδ.le).trans hδd)
      exact congrArg realizeAux (((hgraph _ ((hNorm y hy).trans_le hra)).2.2.2 _ hpD).1 hpzero)
    · refine ⟨strongCoordinates ∘ w, ?_, ?_⟩
      · rintro _ ⟨y, ⟨hy, _⟩, rfl⟩
        exact (strongCoordinates.continuous.continuousAt.comp
          ((hgraph _ ((hNorm y hy).trans_le hra)).1.continuousAt)).continuousWithinAt
      · intro y hy hyS
        exact (auxCoordinates_realizeAux (hsmooth y hy hyS)).symm
  refine ⟨w, hw, hdw, r, hpositive, ?_, ⟨hclass⟩, hstationary, K, hK, ?_⟩
  · intro z hz'
    exact (hgraph z ((by simpa only [Metric.mem_ball, dist_zero_right] using hz' : ‖z‖ < r).trans_le hra)).1
  · intro z hz'
    exact (hgraph z ((by simpa only [Metric.mem_ball, dist_zero_right] using hz' : ‖z‖ < r).trans_le hra)).2.2.1

end QG.Scalar.Geometry.Dirichlet
