import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingGermODE
import QG.Scalar.Geometry.Spacetime.ADMScalarCurrent

/-! Local uniqueness of the Killing field from its equatorial vanishing germ. -/

noncomputable section

open Filter Metric Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.ADM (d4_space)
open QG.Scalar.Geometry.Gauge (unit_expansion)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedKillingLower seedKillingLower_read seedKillingLower_smooth
  seedKillingConnectionAction seedKilling_connection_smooth seedKilling_lower_equation
  from QG.Scalar.Measurements.NullFaces.Flux.SeedKillingJet
open private seedKillingFirstJet seedKilling_vertical_zero
  from QG.Scalar.Measurements.NullFaces.Flux.SeedKillingGermODE

set_option autoImplicit false
set_option maxHeartbeats 1700000

private theorem seedKilling_connection_local_bound {g : Metric4} {p : Four}
    (hΓ : ∀ a i j, ContDiffAt ℝ 1 (fun q => connection g q a i j) p) :
    ∃ B ≥ (1 : ℝ), ∀ᶠ q in 𝓝 p, ∀ a i j, |connection g q a i j| ≤ B ∧
      ∀ k, |d4 (fun r => connection g r a i j) k q| ≤ B := by
  let R := Index × Index × Index × Index
  let f (m : R) (q : Four) :=
    |connection g q m.1 m.2.1 m.2.2.1| +
      |d4 (fun r => connection g r m.1 m.2.1 m.2.2.1) m.2.2.2 q|
  let B := max 1 (∑ m : R, (f m p+1))
  have hCont (m : R) : ContinuousAt (f m) p := by
    have h := hΓ m.1 m.2.1 m.2.2.1
    exact h.continuousAt.abs.add ((h.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const).abs
  have hB (m : R) : f m p < B := by
    have hle : f m p+1 ≤ ∑ n : R, (f n p+1) :=
      Finset.single_le_sum (f := fun n : R => f n p+1)
        (fun n _ => by dsimp [f]; positivity) (Finset.mem_univ m)
    have hlt : f m p < f m p+1 := by linarith
    exact hlt.trans_le (hle.trans (le_max_right _ _))
  refine ⟨B,le_max_left _ _,?_⟩
  filter_upwards [eventually_all.mpr fun m => (hCont m).eventually_lt_const (hB m)] with q hq a i j
  exact ⟨(le_add_of_nonneg_right (abs_nonneg _)).trans (hq (a,i,j,0)).le,
    fun k => (le_add_of_nonneg_left (abs_nonneg _)).trans (hq (a,i,j,k)).le⟩

private theorem seedKilling_at4_zero : at4 (0 : Four) = 0 := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem seedKilling_equator_jet_zero {g : Metric4} {X : Four → Four} {z : Space3}
    (hX : ∀ᶠ r in 𝓝 z, X (0,r) = 0)
    (hY : ∀ i, ContDiffAt ℝ 2 (seedKillingLower g X i) (0,z))
    (hEq : ∀ i j, d4 (seedKillingLower g X i) j (0,z) + d4 (seedKillingLower g X j) i (0,z) =
      2 * seedKillingConnectionAction g (seedKillingLower g X) i j (0,z)) :
    seedKillingFirstJet (seedKillingLower g X) (0,z) = 0 := by
  let Y := seedKillingLower g X
  have hZero (i : Index) : (fun r => Y i (0,r)) =ᶠ[𝓝 z] 0 := by
    filter_upwards [hX] with r hr
    simp only [Y, seedKillingLower, hr, seedKilling_at4_zero, Matrix.mulVec_zero, Pi.zero_apply]
  have hY0 (i : Index) : Y i (0,z) = 0 := (hZero i).self_of_nhds
  have hSpace (i : Index) (a : Axis) : d4 (Y i) a.succ (0,z) = 0 := by
    rw [d4_space ((hY i).differentiableAt (by norm_num)) a, partialD]
    rw [(hZero i).fderiv_eq]
    change fderiv ℝ (fun _ : Space3 => (0:ℝ)) z (axis a) = 0
    simp
  have hConn (i j : Index) : seedKillingConnectionAction g Y i j (0,z) = 0 := by
    simp [seedKillingConnectionAction, hY0]
  have hTime (i : Index) : d4 (Y i) 0 (0,z) = 0 := by
    have he := hEq i 0
    change d4 (Y i) 0 (0,z) + d4 (Y 0) i (0,z) = _ at he
    rw [hConn, mul_zero] at he
    cases i using Fin.cases with
    | zero => linarith
    | succ a => rw [hSpace 0 a, add_zero] at he; exact he
  refine Prod.ext (funext hY0) (funext fun i => funext fun j => ?_)
  cases j using Fin.cases with
  | zero => exact hTime i
  | succ a => exact hSpace i a

/-- A smooth Killing field for a symmetric metric with negative determinant vanishes
near an equatorial point where it vanishes on a spatial neighborhood. -/
theorem station_killing_germ {U : Set Four} (hU : IsOpen U) {g : Metric4} {X : Four → Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) U)
    (hs : ∀ p ∈ U, (g p).IsSymm) (hd : ∀ p ∈ U, (g p).det < 0)
    (hx : ContDiffOn ℝ ∞ X U) (hl : ∀ p ∈ U, lie g X p = 0)
    {y : Space3} (hy : (0,y) ∈ U) (he : ∀ᶠ z in 𝓝 y, X (0,z) = 0) :
    X =ᶠ[𝓝 (0,y)] 0 := by
  let Y := seedKillingLower g X
  have hDet (p : Four) (hp : p ∈ U) : (g p).det ≠ 0 := (hd p hp).ne
  have hG (p : Four) (hp : p ∈ U) (i j : Index) : ContDiffAt ℝ 2 (fun q => g q i j) p :=
    ((hg i j).contDiffAt (hU.mem_nhds hp)).of_le (by simp)
  have hY (p : Four) (hp : p ∈ U) (i : Index) : ContDiffAt ℝ 2 (Y i) p :=
    seedKillingLower_smooth (hG p hp) ((hx.contDiffAt (hU.mem_nhds hp)).of_le (by simp)) i
  have hΓ (p : Four) (hp : p ∈ U) (a i j : Index) :
      ContDiffAt ℝ 1 (fun q => connection g q a i j) p :=
    seedKilling_connection_smooth (hG p hp) (hDet p hp) a i j
  have hEq (p : Four) (hp : p ∈ U) (i j : Index) :
      d4 (Y i) j p + d4 (Y j) i p = 2 * seedKillingConnectionAction g Y i j p :=
    seedKilling_lower_equation hU hg hs hDet hx hl hp i j
  obtain ⟨B,hB,hJet⟩ := seedKilling_connection_local_bound (hΓ (0,y) hy)
  have hNear : ∀ᶠ p in 𝓝 ((0,y) : Four), p ∈ U := hU.mem_nhds hy
  obtain ⟨ε,hε,hBall⟩ := Metric.mem_nhds_iff.mp (hNear.and hJet)
  obtain ⟨ρ,hρ,hZ⟩ := Metric.mem_nhds_iff.mp he
  let R := min ε ρ
  have hR : 0 < R := lt_min hε hρ
  have hRect : ∀ᶠ p in 𝓝 ((0,y) : Four), p ∈ ball (0:ℝ) R ×ˢ ball y R :=
    prod_mem_nhds (ball_mem_nhds _ hR) (ball_mem_nhds _ hR)
  filter_upwards [hRect] with p hp
  have hpZ : p.2 ∈ ball y ρ := ball_subset_ball (min_le_right _ _) hp.2
  have hpZ' : ∀ᶠ w in 𝓝 p.2, X (0,w) = 0 :=
    (show ∀ᶠ w in 𝓝 p.2, w ∈ ball y ρ from isOpen_ball.mem_nhds hpZ).mono fun _ hw => hZ hw
  have hPath (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : (s*p.1,p.2) ∈ ball ((0,y) : Four) ε := by
    rw [mem_ball,Prod.dist_eq,max_lt_iff]
    refine ⟨?_,(ball_subset_ball (min_le_left _ _) hp.2 : p.2 ∈ ball y ε)⟩
    have ht : |p.1| < R := by simpa only [mem_ball,dist_zero_right,Real.norm_eq_abs] using hp.1
    rw [dist_zero_right, Real.norm_eq_abs, abs_mul, abs_of_nonneg hs'.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs'.2).trans_lt (ht.trans_le (min_le_left _ _))
  have hPathU (s : ℝ) (hs' : s ∈ Icc (0:ℝ) 1) : (s*p.1,p.2) ∈ U := (hBall (hPath s hs')).1
  have hpU₀ : (0,p.2) ∈ U := by simpa only [zero_mul] using hPathU 0 ⟨le_rfl,zero_le_one⟩
  have hInitial : seedKillingFirstJet Y (0,p.2) = 0 :=
    seedKilling_equator_jet_zero hpZ' (hY _ hpU₀) (hEq _ hpU₀)
  have hZero := seedKilling_vertical_zero (t := p.1) (g := g) (Y := Y) hB
    (fun s hs' => hΓ _ (hPathU s hs')) (fun s hs' => hY _ (hPathU s hs'))
    (fun s hs' i j =>
      (show ∀ᶠ q in 𝓝 ((s*p.1,p.2) : Four), q ∈ U from hU.mem_nhds (hPathU s hs')).mono
        fun q hq => hEq q hq i j)
    (fun s hs' => (hBall (hPath s hs')).2) hInitial
  have hpU : p ∈ U := by simpa only [one_mul, Prod.mk.eta] using hPathU 1 ⟨zero_le_one,le_rfl⟩
  have hLow : (fun i => Y i p) = 0 := funext (by simpa only [Prod.mk.eta, Pi.zero_apply] using hZero)
  have hRead := seedKillingLower_read (g := g) (X := X) (hDet p hpU)
  change (g p)⁻¹.mulVec (fun i => Y i p) = at4 (X p) at hRead
  rw [hLow,Matrix.mulVec_zero] at hRead
  change X p = 0
  rw [← unit_expansion (X p), ← hRead]
  simp

end QG.Scalar.Measurements.Stations
