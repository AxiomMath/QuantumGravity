import QG.Scalar.Geometry.Dirichlet.ActionSlope
import QG.Scalar.Geometry.Dirichlet.ReducedSlope
import QG.Scalar.Geometry.Dirichlet.EinsteinStationary
import QG.Scalar.Geometry.Dirichlet.HessianVariation

/-! The static part of the canonical evolution. One choice of the stationary
branch fixes the energy, gradient and lift. All estimates use one radius
and one constant, and persist on smaller balls. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Geometry
open ScalarModel QG.Geometry Canonical Canonical.BH.RegularFlow Dirichlet

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000

variable {c : Constants} {B : StationaryEnergy c}

/-- The physical Riesz representative is the derivative of the reduced
energy at every X₂ input, including nonsmooth data. -/
theorem phaseGradient_exists (B : StationaryEnergy c) : Nonempty (PhaseGradient B) := by
  obtain ⟨a, L, ha, hL, he, hd⟩ := actionSlope B
  obtain ⟨r, hr, hrB, hs⟩ := reducedSlope B a L ha hL he hd
  let J : Phase → FieldInput := fun z => (z, B.w z)
  have hj : AnalyticAt ℝ J 0 :=
    analyticAt_id.prod (B.graph_analytic _ (Metric.mem_ball_self B.positive))
  have h0 : J 0 = 0 := Prod.ext rfl B.graph_zero
  have h := hL.comp_of_eq hj h0
  obtain ⟨s, hpos, hnear⟩ := Metric.eventually_nhds_iff.mp h.eventually_analyticAt
  exact ⟨{
    radius := min r s
    positive := lt_min hr hpos
    subset := (min_le_left _ _).trans hrB
    load := L ∘ J
    analytic := fun _ hz => hnear ((Metric.mem_ball.mp hz).trans_le (min_le_right _ _))
    represents := fun y hy => hs y ⟨hy.1, hy.2.trans_le (min_le_left _ _)⟩ }⟩

/-- The common radius, estimates and witnesses for the time-independent
fields of `Canonical.Evolution` on the Einstein chart. -/
structure StrongBranch (c : Constants) where
  base : StationaryEnergy c
  gradient : PhaseGradient base
  radius : ℝ
  bound : ℝ
  positive : 0 < radius
  bound_ge_one : 1 ≤ bound
  subset : radius ≤ gradient.radius
  stationaryBranch : SmallBranch.StationaryClass c radius base.lift
  strongAnalytic : SmallBranch.AnalyticExtension radius base.E gradient.grad
  analytic : ∀ y, inBall radius y → X 2 (gradient.grad y) ∧
    |base.E y| + xNorm 2 (gradient.grad y) ≤ bound * xNorm 2 y ∧
    ∀ n (v : Fin n → Amp), (∀ i, X 2 (v i)) →
      AnalyticAt ℝ (fun a : Fin n → ℝ => base.E (y + ∑ i, a i • v i)) 0
  slope : ∀ y, inBall radius y → ∀ w, X 2 w →
    HasDerivAt (fun s : ℝ => base.E (y + s • w)) (2 * (pairAmp (gradient.grad y) w).re) 0 ∧
    ∃ v, L2Limit (𝓝[≠] (0 : ℝ)) (fun h => h⁻¹ • (gradient.grad (y + h • w) - gradient.grad y)) v ∧
      normAmp (v - w) ≤ bound * xNorm 2 y * normAmp w
  agrees : ∀ z, smallData (einsteinChart c).radius z → inBall radius (energyData c z) →
    base.E (energyData c z) = (einsteinChart c).energy z
  constrained : ∀ y, inBall radius y → SmoothEnergy y →
    Energy.Stationary c y 0 (base.lift y) ∧ InverseBound (Energy.action c y 0) (base.lift y) bound ∧
    base.E y = Energy.action c y 0 (base.lift y) ∧ (y =ᵐ[volume] 0 → base.lift y = 0)
  liftDescends : RegularSlices.Descends radius base.lift
  small : bound * radius ≤ 1 / 2

theorem gradient_estimates (G : PhaseGradient B) :
    ∃ r K : ℝ, 0 < r ∧ r ≤ G.radius ∧ B.bound ≤ K ∧ K * r ≤ 1 / 2 ∧
      (∀ y, inBall r y → |B.E y| + xNorm 2 (G.grad y) ≤ K * xNorm 2 y) ∧
      ∀ y, inBall r y → ∀ v, X 2 v →
        normAmp (G.linearization y v - v) ≤ K * xNorm 2 y * normAmp v := by
  have hb : inBall G.radius 0 := ⟨x_zero _, by simpa only [xNorm_zero] using G.positive⟩
  obtain ⟨he, hg⟩ := strongVacuum (c := c) (E := B.E) (grad := G.grad)
    G.positive (G.grad_X 0)
    (fun z hz hy => B.agrees z hz ⟨hy.1, hy.2.trans_le G.subset⟩)
    (fun z => G.slope hb (CarrierLabels.smoothLabels c z 2))
  obtain ⟨a, ha, haG, C, _, hC⟩ := strongAnalyticBounds G.strongAnalytic G.positive he hg
  obtain ⟨b, hb, _, D, _, hD⟩ := G.weak_bound
  let K := max B.bound (max C D)
  have hBK : B.bound ≤ K := le_max_left _ _
  have hCK : C ≤ K := le_max_of_le_right (le_max_left _ _)
  have hDK : D ≤ K := le_max_of_le_right (le_max_right _ _)
  have hK := zero_lt_one.trans_le (B.bound_ge_one.trans hBK)
  let r := min (min a b) ((1 / 2) / K)
  have hra : r ≤ a := (min_le_left _ _).trans (min_le_left _ _)
  have hrb : r ≤ b := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨r, K, lt_min (lt_min ha hb) (div_pos (by norm_num) hK), hra.trans haG, hBK, ?_, ?_, ?_⟩
  · rw [mul_comm]
    exact (le_div_iff₀ hK).mp (min_le_right _ _)
  · intro y hy
    exact (hC y ⟨hy.1, hy.2.trans_le hra⟩).2.1.trans
      (mul_le_mul_of_nonneg_right hCK (xNorm_nonneg _ _))
  · intro y hy v hv
    exact (hD y ⟨hy.1, hy.2.trans_le hrb⟩ v hv).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hDK (xNorm_nonneg _ _))
        (Real.sqrt_nonneg _))

/-- Assemble the canonical estimates from the chosen analytic gradient.
An extra positive cap permits further restrictions for evolution. -/
def strongBranchOf (G : PhaseGradient B) {cap : ℝ} (hcap : 0 < cap) : StrongBranch c := by
  classical
  let r := (gradient_estimates G).choose
  let K := (gradient_estimates G).choose_spec.choose
  have spec : 0 < r ∧ r ≤ G.radius ∧ B.bound ≤ K ∧ K * r ≤ 1 / 2 ∧
      (∀ y, inBall r y → |B.E y| + xNorm 2 (G.grad y) ≤ K * xNorm 2 y) ∧
      ∀ y, inBall r y → ∀ v, X 2 v → normAmp (G.linearization y v - v) ≤ K * xNorm 2 y * normAmp v :=
    (gradient_estimates G).choose_spec.choose_spec
  obtain ⟨hr, hrG, hBK, hs, he, hd⟩ := spec
  have hr' : min r cap ≤ r := min_le_left _ _
  have hG := hr'.trans hrG
  have hB := hG.trans G.subset
  have sub {y} (hy : inBall (min r cap) y) : inBall G.radius y := ⟨hy.1, hy.2.trans_le hG⟩
  have subB {y} (hy : inBall (min r cap) y) : inBall B.radius y := ⟨hy.1, hy.2.trans_le hB⟩
  have ext : SmallBranch.AnalyticExtension (min r cap) B.E G.grad := by
    obtain ⟨⟨F, hF, fe⟩, ⟨P, hP, pe⟩⟩ := G.strongAnalytic
    have hi : coordinates 2 '' {y | inBall (min r cap) y} ⊆ coordinates 2 '' {y | inBall G.radius y} :=
      Set.image_mono (fun _ hy => sub hy)
    exact ⟨⟨F, hF.mono hi, fun y hy => fe y (sub hy)⟩,
      ⟨P, hP.mono hi, fun y hy => pe y (sub hy)⟩⟩
  exact {
    base := B
    gradient := G
    radius := min r cap
    bound := K
    positive := lt_min hr hcap
    bound_ge_one := B.bound_ge_one.trans hBK
    subset := hG
    stationaryBranch := restrictClass B.stationaryBranch hB
    strongAnalytic := ext
    analytic := fun y hy => ⟨G.grad_X y, he y ⟨hy.1, hy.2.trans_le hr'⟩, energy_analytic_plane ext hy⟩
    slope := fun y hy v hv => ⟨G.slope (sub hy) hv, G.linearization y v,
      G.linearization_limit (sub hy) hv, hd y ⟨hy.1, hy.2.trans_le hr'⟩ v hv⟩
    agrees := fun z hz hy => B.agrees z hz (subB hy)
    constrained := fun y hy hyS =>
      let H := B.constrained y (subB hy) hyS
      ⟨H.1, inverseBound_mono H.2.1 hBK, H.2.2⟩
    liftDescends := fun y z hy hz => B.liftDescends y z (subB hy) (subB hz)
    small := (mul_le_mul_of_nonneg_left hr' (zero_le_one.trans (B.bound_ge_one.trans hBK))).trans hs }

/-- Choose the actual strong branch on the Einstein chart. -/
def solveStrong (c : Constants) : StrongBranch c :=
  let G := Classical.choice (phaseGradient_exists (einsteinStationary c))
  strongBranchOf G G.positive

end QG.Scalar.Geometry
