import QG.Scalar.Measurements.NullFaces.Flux.SeedKillingJetFlat
import QG.Scalar.Geometry.Spacetime.FrameCurvature

/-! The first-order system for the lowered Killing field and its Cartesian first jet. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null
open QG.Scalar.Geometry.ADM (contDiffAt_metric_iff connection_smooth_at d4_smooth_at)
open QG.Scalar.Geometry.Gauge (gamma_apply d4_sum d4_mul)
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Measurements.Stations

open private seedKilling_component_smooth seedKilling_second_symm seedKilling_d4_germ
  from QG.Scalar.Measurements.NullFaces.Flux.SeedKillingJetFlat

set_option autoImplicit false
set_option maxHeartbeats 1300000

private def seedKillingLower (g : Metric4) (X : Four → Four) (i : Index) (p : Four) : ℝ :=
  (g p).mulVec (at4 (X p)) i

private theorem seedKillingLower_read {g : Metric4} {X : Four → Four} {p : Four}
    (hd : (g p).det ≠ 0) :
    (g p)⁻¹.mulVec (fun i => seedKillingLower g X i p) = at4 (X p) := by
  change (g p)⁻¹.mulVec ((g p).mulVec (at4 (X p))) = _
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd),
    Matrix.one_mulVec]

private theorem seedKillingLower_smooth {g : Metric4} {X : Four → Four} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p) (hx : ContDiffAt ℝ 2 X p)
    (i : Index) : ContDiffAt ℝ 2 (seedKillingLower g X i) p := by
  change ContDiffAt ℝ 2 (fun q => ∑ a, g q i a * at4 (X q) a) p
  exact ContDiffAt.sum fun a _ => (hg i a).mul (seedKilling_component_smooth hx a)

private def seedKillingConnectionAction (g : Metric4) (Y : Index → Function4)
    (i j : Index) (p : Four) : ℝ :=
  ∑ a, connection g p a i j * Y a p

private theorem seedKilling_connection_smooth {g : Metric4} {p : Four}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun q => g q i j) p)
    (hd : (g p).det ≠ 0) (a i j : Index) :
    ContDiffAt ℝ 1 (fun q => connection g q a i j) p := by
  have h := contDiffAt_metric_iff.mp (connection_smooth_at
    (contDiffAt_metric_iff.mpr hg) (isUnit_iff_ne_zero.mpr hd) i) a j
  simpa only [gamma_apply] using h

private theorem seedKilling_lower_equation {U : Set Four} (hU : IsOpen U)
    {g : Metric4} {X : Four → Four}
    (hg : ∀ i j, ContDiffOn ℝ ∞ (fun p => g p i j) U)
    (hs : ∀ p ∈ U, (g p).IsSymm) (hd : ∀ p ∈ U, (g p).det ≠ 0)
    (hx : ContDiffOn ℝ ∞ X U) (hl : ∀ p ∈ U, lie g X p = 0)
    {p : Four} (hp : p ∈ U) (i j : Index) :
    let Y := seedKillingLower g X
    d4 (Y i) j p + d4 (Y j) i p = 2 * seedKillingConnectionAction g Y i j p := by
  intro Y
  let V (a : Index) (q : Four) := at4 (X q) a
  let B (a : Index) := d4 (fun q => g q i a) j p + d4 (fun q => g q j a) i p -
    d4 (fun q => g q i j) a p
  have hG (i j : Index) := ((hg i j).contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)
  have hV (a : Index) :=
    (seedKilling_component_smooth (hx.contDiffAt (hU.mem_nhds hp)) a).differentiableAt (by simp)
  have hDY (b k : Index) :
      d4 (Y b) k p = ∑ a, (d4 (fun q => g q b a) k p * V a p +
        g p b a * d4 (V a) k p) := by
    change d4 (fun q => ∑ a, g q b a * V a q) k p = _
    rw [d4_sum Finset.univ (f := fun a q => g q b a * V a q) (fun a _ => (hG b a).mul (hV a))]
    exact Finset.sum_congr rfl fun a _ => d4_mul (hG b a) (hV a) k
  have hLie := congrArg (fun M : Tensor => M i j) (hl p hp)
  have hSym (a : Index) : g p a j = g p j a := (hs p hp).apply j a
  simp only [lie, Matrix.of_apply, Matrix.zero_apply, hSym] at hLie
  have hLinear : d4 (Y i) j p + d4 (Y j) i p = ∑ a, B a * V a p := by
    rw [hDY i j, hDY j i, ← add_zero (∑ a, B a * V a p), ← hLie, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by dsimp only [B, V]; ring
  have hRead (a : Index) : V a p = ∑ l, (g p)⁻¹ a l * Y l p :=
    (congrFun (seedKillingLower_read (g := g) (X := X) (hd p hp)) a).symm
  have hInvSym (a b : Index) : (g p)⁻¹ a b = (g p)⁻¹ b a := (hs p hp).inv.apply b a
  rw [hLinear]
  calc
    (∑ a, B a * V a p) =
        ∑ a, ∑ l, B a * ((g p)⁻¹ a l * Y l p) := by simp only [hRead, Finset.mul_sum]
    _ = ∑ l, (∑ a, (g p)⁻¹ l a * B a) * Y l p := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro l _
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => by rw [hInvSym a l]; ring
    _ = _ := by
      unfold seedKillingConnectionAction
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      have hB (a : Index) :
          B a = d4 (fun q => g q a j) i p + d4 (fun q => g q a i) j p -
            d4 (fun q => g q i j) a p := by
        have hNear : ∀ᶠ q in 𝓝 p, q ∈ U := hU.mem_nhds hp
        have hD (m k : Index) : d4 (fun q => g q m a) k p = d4 (fun q => g q a m) k p :=
          seedKilling_d4_germ (hNear.mono fun q hq => (hs q hq).apply a m) k
        dsimp only [B]
        rw [hD i j, hD j i, add_comm]
      simp only [connection, hB]
      ring

private theorem seedKilling_connectionAction_smooth {g : Metric4} {Y : Index → Function4}
    {p : Four} (hΓ : ∀ a i j, ContDiffAt ℝ 1 (fun q => connection g q a i j) p)
    (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p) (i j : Index) :
    ContDiffAt ℝ 1 (seedKillingConnectionAction g Y i j) p :=
  ContDiffAt.sum fun a _ => (hΓ a i j).mul ((hY a).of_le (by norm_num))

private theorem seedKilling_connectionAction_d4 {g : Metric4} {Y : Index → Function4}
    {p : Four} (hΓ : ∀ a i j, ContDiffAt ℝ 1 (fun q => connection g q a i j) p)
    (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p) (i j k : Index) :
    d4 (seedKillingConnectionAction g Y i j) k p =
      ∑ a, (d4 (fun q => connection g q a i j) k p * Y a p +
        connection g p a i j * d4 (Y a) k p) := by
  have hD (a : Index) := (hY a).differentiableAt (by norm_num)
  unfold seedKillingConnectionAction
  rw [d4_sum Finset.univ (f := fun a q => connection g q a i j * Y a q)
    (fun a _ => (hΓ a i j).differentiableAt_one.mul (hD a))]
  exact Finset.sum_congr rfl fun a _ => d4_mul (hΓ a i j).differentiableAt_one (hD a) k

private theorem seedKilling_lower_second {g : Metric4} {Y : Index → Function4}
    {p : Four} (hΓ : ∀ a i j, ContDiffAt ℝ 1 (fun q => connection g q a i j) p)
    (hY : ∀ i, ContDiffAt ℝ 2 (Y i) p)
    (hEq : ∀ i j, ∀ᶠ q in 𝓝 p,
      d4 (Y i) j q + d4 (Y j) i q = 2 * seedKillingConnectionAction g Y i j q)
    (i j k : Index) :
    d4 (d4 (Y i) j) k p = d4 (seedKillingConnectionAction g Y i j) k p +
      d4 (seedKillingConnectionAction g Y i k) j p -
      d4 (seedKillingConnectionAction g Y j k) i p := by
  have h := seedKilling_second_symm hY hEq i j k
  have hD (a b l : Index) :
      d4 (fun q => 2 * seedKillingConnectionAction g Y a b q) l p =
        2 * d4 (seedKillingConnectionAction g Y a b) l p := by
    rw [d4_mul (differentiableAt_const (2:ℝ))
      (seedKilling_connectionAction_smooth hΓ hY a b).differentiableAt_one]
    simp [d4]
  rw [hD,hD,hD] at h
  linarith

end QG.Scalar.Measurements.Stations
