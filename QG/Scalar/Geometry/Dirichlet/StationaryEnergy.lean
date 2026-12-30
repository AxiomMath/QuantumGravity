import QG.Scalar.Geometry.Dirichlet.StationaryGraph
import QG.Scalar.Geometry.Dirichlet.StrongAction
import QG.Scalar.Geometry.Dirichlet.BranchInverse
import QG.Scalar.Geometry.Dirichlet.Agreement

/-! The stationary lift and the reduced canonical energy on one strong ball. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical QG.Canonical.BH.RegularFlow QG.Canonical.SmallBranch

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

/-- The strong stationary energy and the full action from which it is reduced.
The doubled radius for the full action leaves room for auxiliary variations
at every smooth point of the stationary graph. -/
structure StationaryEnergy (c : Constants) where
  radius : ℝ
  positive : 0 < radius
  bound : ℝ
  bound_ge_one : 1 ≤ bound
  w : Phase → Auxiliary 2
  A : FieldInput → ℝ
  e : Phase → ℝ
  graph_analytic : AnalyticOnNhd ℝ w (Metric.ball 0 radius)
  graph_zero : w 0 = 0
  graph_flat : HasFDerivAt w (0 : Phase →L[ℝ] Auxiliary 2) 0
  graph_quadratic : ∃ K > (0 : ℝ), ∀ z ∈ Metric.ball (0 : Phase) radius, ‖w z‖ ≤ K * ‖z‖ ^ 2
  graph_in_action : ∀ y, inBall radius y → xNorm 2 y + ‖w (coordinates 2 y)‖ < 2 * radius
  action_analytic : AnalyticOnNhd ℝ A (Metric.ball 0 (2 * radius))
  action_zero : A 0 = 0
  action_recovery : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < 2 * radius →
    (∀ f ∈ auxFields (realizeAux p), ∀ n : ℕ, ContDiff ℝ n f) →
    A (coordinates 2 y, p) = Energy.action c y 0 (realizeAux p)
  action_integral : ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < 2 * radius →
    A (coordinates 2 y, p) = ∫ x, densityRatePair c (baseDensityValues c y (realizeAux p) x)
      (baseDensityRates c y (realizeAux p) x) (baseDensityRates c y (realizeAux p) x)
  energy_analytic : AnalyticOnNhd ℝ e (Metric.ball 0 radius)
  energy_zero : e 0 = 0
  energy_reduced : ∀ z, e z = A (z, w z)
  stationaryBranch : StationaryClass c radius (fun y => realizeAux (w (coordinates 2 y)))
  constrained : ∀ y, inBall radius y → SmoothEnergy y →
    Energy.Stationary c y 0 (realizeAux (w (coordinates 2 y))) ∧
      InverseBound (Energy.action c y 0) (realizeAux (w (coordinates 2 y))) bound ∧
      e (coordinates 2 y) = Energy.action c y 0 (realizeAux (w (coordinates 2 y))) ∧
      (y =ᵐ[volume] 0 → realizeAux (w (coordinates 2 y)) = 0)
  liftDescends : RegularSlices.Descends radius (fun y => realizeAux (w (coordinates 2 y)))
  agrees : ∀ z, smallData (einsteinChart c).radius z → inBall radius (energyData c z) →
    e (coordinates 2 (energyData c z)) = (einsteinChart c).energy z

namespace StationaryEnergy

/-- The auxiliary fields on physical amplitudes. -/
def lift {c : Constants} (B : StationaryEnergy c) (y : Amp) : Aux :=
  realizeAux (B.w (coordinates 2 y))

/-- The reduced energy on physical amplitudes. -/
def E {c : Constants} (B : StationaryEnergy c) (y : Amp) : ℝ :=
  B.e (coordinates 2 y)

end StationaryEnergy

theorem inverseBound_mono {G : Aux → ℝ} {a : Aux} {C D : ℝ}
    (h : InverseBound G a C) (hCD : C ≤ D) : InverseBound G a D := by
  refine ⟨h.1.trans_le hCD, fun v hv => ?_⟩
  obtain ⟨hupper, w, hw, hunit, hlower⟩ := h.2 v hv
  refine ⟨fun u hu => (hupper u hu).trans ?_, w, hw, hunit, hlower.trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCD (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)
  · exact mul_le_mul_of_nonneg_right hCD (abs_nonneg _)

/-- The represented stationary residual and the analytic rate coefficients
supply the branch and energy fields of the canonical evolution. -/
theorem stationaryEnergy_of_represented (c : Constants)
    (F : Phase × Auxiliary 2 → Auxiliary 2 →L[ℝ] ℝ)
    (ha : AnalyticAt ℝ F 0) (hz : F 0 = 0)
    (hd : ∀ x : Phase, ∀ a b : TestAux,
      fderiv ℝ F 0 (x, includeAux 2 a) (includeAux 2 b) =
        ∑ i : Orders 2, hilbertForm c (differentiate (List.ofFn i.2) a)
          (differentiate (List.ofFn i.2) b))
    (hr : ∃ ε > 0, ∀ y p, SmoothEnergy y → xNorm 2 y + ‖p‖ < ε → ∀ b : TestAux,
      F (coordinates 2 y, p) (includeAux 2 b) =
        weakVariation c y (realizeAux p) (testAux (ellipticAux b)))
    (hc : ∀ i j, Coefficient (fun (z : FieldInput) x => rateEntry c (fieldValues c z x) i j)) :
    Nonempty (StationaryEnergy c) := by
  obtain ⟨w, hw, hdw, R, hR, hwa, ⟨B⟩, hstat, K, hK, hquad⟩ :=
    stationaryClass_of_represented c F ha hz hd hr
  obtain ⟨d, hd', hdR, C, _, hinv⟩ := stationaryClass_inverseBound B hR hstat
  obtain ⟨A, hA, hA₀, s, hs, hAction, hIntegral⟩ := strongAction_of_coefficients c hc
  obtain ⟨a, ha', hAlocal⟩ := Metric.eventually_nhds_iff.mp hA.eventually_analyticAt
  let r := min d (min (a / 2) (min (s / 2) (1 / K)))
  have hpos : 0 < r := lt_min hd' (lt_min (half_pos ha') (lt_min (half_pos hs) (one_div_pos.mpr hK)))
  have hrd : r ≤ d := min_le_left _ _
  have hrR : r ≤ R := hrd.trans hdR
  have hra : r ≤ a / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hrs : r ≤ s / 2 := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hrK : r ≤ 1 / K := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have htwoa : 2 * r ≤ a := by linarith only [hra]
  have htwos : 2 * r ≤ s := by linarith only [hrs]
  have hr2 : r ≤ 2 * r := by linarith only [hpos]
  have hcoord (y : Amp) (hy : inBall r y) : coordinates 2 y ∈ Metric.ball (0 : Phase) r := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (coordinates_norm_le_xNorm hy.1).trans_lt hy.2
  have hwa' := hwa.mono (Metric.ball_subset_ball hrR)
  have hwQ (z : Phase) (hz' : z ∈ Metric.ball (0 : Phase) r) : ‖w z‖ ≤ K * ‖z‖ ^ 2 :=
    hquad z (Metric.ball_subset_ball hrR hz')
  have hwnorm (z : Phase) (hz' : z ∈ Metric.ball (0 : Phase) r) : ‖w z‖ ≤ ‖z‖ := by
    have hzr : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz'
    have hKz : K * ‖z‖ ≤ 1 := by
      rw [mul_comm]
      exact (le_div_iff₀ hK).mp (hzr.le.trans hrK)
    calc
      ‖w z‖ ≤ K * ‖z‖ ^ 2 := hwQ z hz'
      _ = (K * ‖z‖) * ‖z‖ := by ring
      _ ≤ ‖z‖ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hKz (norm_nonneg z)
  have hgraph (y : Amp) (hy : inBall r y) : xNorm 2 y + ‖w (coordinates 2 y)‖ < 2 * r := by
    have hp := (hwnorm _ (hcoord y hy)).trans_lt ((coordinates_norm_le_xNorm hy.1).trans_lt hy.2)
    exact (add_lt_add hy.2 hp).trans_eq (two_mul r).symm
  have hAa : AnalyticOnNhd ℝ A (Metric.ball 0 (2 * r)) :=
    fun _ hz' => hAlocal ((Metric.mem_ball.mp hz').trans_le htwoa)
  let e := fun z : Phase => A (z, w z)
  have hea : AnalyticOnNhd ℝ e (Metric.ball 0 r) := by
    intro z hz'
    have hzr : ‖z‖ < r := by simpa only [Metric.mem_ball, dist_zero_right] using hz'
    have hp : (z, w z) ∈ Metric.ball (0 : FieldInput) (2 * r) := by
      rw [Metric.mem_ball, dist_zero_right, Prod.norm_def]
      exact (max_lt_iff.mpr ⟨hzr, (hwnorm z hz').trans_lt hzr⟩).trans_le hr2
    exact (hAa _ hp).comp (f := fun x : Phase => (x, w x)) (analyticAt_id.prod (hwa' z hz'))
  let lift := fun y : Amp => realizeAux (w (coordinates 2 y))
  let E := fun y : Amp => e (coordinates 2 y)
  let B' : StationaryClass c r lift := restrictClass B hrR
  have hstat' (y : Amp) (hy : inBall r y) (hyS : SmoothEnergy y) : Energy.Stationary c y 0 (lift y) :=
    hstat y ⟨hy.1, hy.2.trans_le hrR⟩ hyS
  have hE (y : Amp) (hy : inBall r y) (hyS : SmoothEnergy y) : E y = Energy.action c y 0 (lift y) :=
    hAction y _ hyS ((hgraph y hy).trans_le htwos) (fun f hf => ((hstat' y hy hyS).regular f hf).1)
  -- The agreement proof uses the energy field of the analytic extension.
  have hExt : AnalyticExtension r E id := by
    refine ⟨⟨e, ?_, fun _ _ => rfl⟩, ⟨id, analyticOn_id, fun _ hy => ⟨hy.1, rfl⟩⟩⟩
    rintro _ ⟨y, hy, rfl⟩
    exact (hea _ (hcoord y hy)).analyticWithinAt
  refine ⟨{
    radius := r
    positive := hpos
    bound := max 1 C
    bound_ge_one := le_max_left _ _
    w := w
    A := A
    e := e
    graph_analytic := hwa'
    graph_zero := hw
    graph_flat := hdw
    graph_quadratic := ⟨K, hK, hwQ⟩
    graph_in_action := hgraph
    action_analytic := hAa
    action_zero := hA₀
    action_recovery := fun y p hy hsmall => hAction y p hy (hsmall.trans_le htwos)
    action_integral := fun y p hy hsmall => hIntegral y p hy (hsmall.trans_le htwos)
    energy_analytic := hea
    energy_zero := by
      change A (0, w 0) = 0
      rw [hw]
      exact hA₀
    energy_reduced := fun _ => rfl
    stationaryBranch := B'
    constrained := fun y hy hyS =>
      ⟨hstat' y hy hyS, inverseBound_mono (hinv y ⟨hy.1, hy.2.trans_le hrd⟩ hyS) (le_max_right _ _),
        hE y hy hyS, fun h => stationaryClass_zero B' hy h hyS⟩
    liftDescends := stationaryClass_descends B' hstat'
    agrees := strongAgreement hExt B' hE }⟩


end QG.Scalar.Geometry.Dirichlet
