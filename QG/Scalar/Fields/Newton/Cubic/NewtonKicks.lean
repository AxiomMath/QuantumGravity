import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningFamily
import QG.Scalar.Fields.Newton.Cubic.NewtonOpeningRays
import QG.Scalar.Fields.Newton.Cubic.NewtonPlacement
import QG.Scalar.Fields.Newton.Cubic.NewtonRmsPair

/-! From the positive-load generator before placement to the uniform
Newton opening and the moving exponential core. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral

variable {c : Constants} {x : Realized c}

/-- The vacuum part of the first line of `sp:II:pre-expansion`. The scalar is allowed its
actual finite-scale value. The applied remainder only needs to be sublinear, uniformly on
each compact positive part. -/
def NewtonPositiveOpening (F : Factors x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) : Prop :=
  ∀ (z a : Label) (K : Set ℝ), IsCompact K →
    (∀ u ∈ K, smallData x.Q.cutoff.chart.radius (z + u • a) ∧
      xNorm 6 (energyData c (z + u • a)) < e.small) →
    ∀ b > (0 : ℝ), (∀ u ∈ K, x.Q.cutoff.chart.energy (z + u • a) ∈ Icc b (e.bound * e.small)) →
    ∀ η > (0 : ℝ), ∀ᶠ L : ℝ in atTop, ∀ u ∈ K,
      let v := z + u • a
      let P := newtonUnplaced F A S B L v
      ∃ (d : ℝ) (r : x.H.E), |d - x.Q.cutoff.chart.energy v| ≤ η ∧
        Graph x.D.energy.operator (P S.vac) (P r + (L*d) • P S.vac) ∧ ‖r‖ ≤ L * η

private theorem newton_second_graph {H : Hilbert} {D : Spectrum H}
    (hD : D.nonnegative) {u : H.E} {K : ℝ} (hu : D.graphBound 2 u K) :
    ∃ g k, Graph D.operator u g ∧ Graph D.operator g k ∧
      ‖g‖ ≤ 2 * K ∧ ‖k‖ ≤ 4 * K := by
  obtain ⟨y, hy, hyN⟩ := hu
  obtain ⟨a, ha, haN⟩ := powerMono hD (by norm_num : (1 : ℝ) ≤ 2) hy
  have ha' : Graph (D.power 1) a y := (powerProduct hD ha 1 y).mpr (by norm_num; exact hy)
  have hg := (powerOne D u (a-u)).mp (by rwa [sub_add_cancel])
  have hk := (powerOne D a (y-a)).mp (by rwa [sub_add_cancel])
  have huN := powerExpansive hD zero_le_one ha
  have h₁ : ‖a-u‖ ≤ 2 * K := (norm_sub_le a u).trans (by linarith)
  exact ⟨a-u, y-a-(a-u), hg, graphSub hk hg, h₁,
    (norm_sub_le _ _).trans (by linarith [norm_sub_le y a])⟩

set_option maxHeartbeats 600000 in
private theorem newton_opening_of_unplaced_bound {H : Hilbert} {D : Spectrum H}
    (hD : D.nonnegative) (P : Unitary H H) {u v r : H.E} {L ε E M d : ℝ}
    (hv : ‖v‖ = 1) (hL : 1 ≤ L) (hLarge : 8 + 4*M < L*ε) (hE : |E| ≤ M)
    (hu : D.graphBound 2 u (L^3)) (hErr : ‖u - P v‖ ≤ (L^5)⁻¹)
    (hd : |d - E| ≤ ε/8)
    (hr : Graph D.operator (P v) (P r + (L*d) • P v)) (hrN : ‖r‖ ≤ L * (ε/8)) :
    rms D u (L*E) (L*ε) := by
  have hM := (abs_nonneg E).trans hE
  have hL₀ := zero_lt_one.trans_le hL
  obtain ⟨g,k,hg,hk,hgN,hkN⟩ := newton_second_graph hD hu
  have hLE : |L*E| ≤ L*M := by
    rw [abs_mul, abs_of_pos hL₀]
    exact mul_le_mul_of_nonneg_left hE hL₀.le
  apply newton_rms_of_pairing hg hk hr (by linarith)
  · have hDiff : ‖P r + (L*d) • P v - (L*E) • P v‖ ≤ L*ε/4 := by
      rw [add_sub_assoc, ← sub_smul, ← mul_sub]
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, P.norm_map, P.norm_map, hv, mul_one, Real.norm_eq_abs, abs_mul,
        abs_of_pos hL₀]
      linarith only [hrN, mul_le_mul_of_nonneg_left hd hL₀.le]
    have hCost : |L*E| * ‖u - P v‖ ≤ M := calc
      _ ≤ (L*M) * (L^5)⁻¹ :=
        mul_le_mul hLE hErr (norm_nonneg _) (mul_nonneg hL₀.le hM)
      _ ≤ (L^5*M) * (L^5)⁻¹ := by gcongr; exact le_self_pow₀ hL (by decide)
      _ = M := by field_simp
    linarith only [hDiff, hCost, hLarge]
  · have hTotal : ‖k‖ + |L*E| * ‖g‖ ≤ (4+2*M)*L^5 := calc
      _ ≤ 4*L^3 + L*M*(2*L^3) :=
        add_le_add hkN (mul_le_mul hLE hgN (norm_nonneg _) (mul_nonneg hL₀.le hM))
      _ = 4*L^3 + 2*M*L^4 := by ring
      _ ≤ 4*L^5 + 2*M*L^5 := by gcongr <;> norm_num
      _ = _ := by ring
    calc
      _ ≤ (4+2*M)*L^5 * (L^5)⁻¹ :=
        mul_le_mul hTotal hErr (norm_nonneg _) (by positivity)
      _ = 4+2*M := by field_simp
      _ ≤ (L*ε)^2/2 := by nlinarith only [hLarge, hM, sq_nonneg (L*ε-1)]

/-- One radius, fixed before the error and the real scale, serves all
signed strengths on the affine segment. The fifth inverse power of the
one-end error is enough for the actual second graph. -/
theorem newton_kicks_of_unplaced {F : Factors x} (hF : Assigned x F)
    (ho : QG.Scalar.Integration.RegisteredCutOrders x) (w : Field x) (e : Canonical.Background x)
    (A : Shear c) (S : Sectors x.H) (B : WhiteBasis) (hx : x.θ.boundary = A.boundary S B)
    {J : ℝ} (hp : Canonical.BH.protectedCentres w e J) (hl : NewtonLowSquare F S J)
    (hEntry : NewtonPositiveOpening F e A S B) :
    ∀ z, smallData x.Q.cutoff.chart.radius z → xNorm 6 (energyData c z) < e.small →
      ∀ a : Label, ∃ d > (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ L : ℝ in atTop,
        ∀ u ∈ Icc (-d) d, let v := z + u • a
        rms x.D.energy (launch w v L) (L * x.Q.cutoff.chart.energy v) (L * ε) := by
  apply newton_kicks_of_positive_segments hF ho w e A S B hx
  intro z a K hK hChart b hb hE ε hε
  let D := (fun u : ℝ => z + u • a) '' K
  have hD : IsCompact D := hK.image (continuous_const.add (continuous_id.smul continuous_const))
  have hGood : Canonical.GoodFamily e ((fun v : Label => [(v, (0 : ℝ))]) '' D) := by
    rw [show D = _ from rfl, Set.image_image]
    exact newton_opening_strict_family e z a K hK fun u hu => (hChart u hu).2
  let M := e.bound * e.small
  filter_upwards [newton_unplaced_launch hF w e A S B hx hp hl D hD hGood 5,
    newtonOpening_compact_powerGraph hF ho w A S B hx D hD 2 1 one_pos,
    hEntry z a K hK hChart b hb hE (ε/8) (by positivity),
    eventually_ge_atTop (1 : ℝ), eventually_gt_atTop ((8 + 4*M)/ε)]
    with L hErr hPow hPre hL hLarge u hu
  have hv : z + u • a ∈ D := mem_image_of_mem _ hu
  have hPrice := hPow _ hv
  norm_num [show (2 : ℝ) + 1 = 3 by norm_num, Real.rpow_ofNat] at hPrice
  obtain ⟨d,r,hd,hr,hrN⟩ := hPre u hu
  have hM : |x.Q.cutoff.chart.energy (z + u • a)| ≤ M := by
    rw [abs_of_pos (hb.trans_le (hE u hu).1)]
    exact (hE u hu).2
  exact newton_opening_of_unplaced_bound (sharpReturn_trueEnergy_nonnegative x)
    (newtonUnplaced F A S B L (z + u • a)) S.vac_norm hL ((div_lt_iff₀ hε).mp hLarge)
    hM hPrice (hErr _ hv) hd hr hrN

end QG.Scalar.Fields
