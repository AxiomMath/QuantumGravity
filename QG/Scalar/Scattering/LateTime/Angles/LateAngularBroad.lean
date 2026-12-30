import QG.Scalar.Scattering.LateTime.Angles.LateAngularFactorPrice
import QG.Scalar.Scattering.LateTime.Angles.LateAngularGeometry
import QG.Scalar.Scattering.LateTime.Angles.LateAngularPull
import QG.Scalar.Scattering.LateTime.Angles.LateCutWeight
import QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

/-! Fixed-total incoming secants of the canonical broad pair blocks. -/

noncomputable section

open Filter Set
open scoped Topology Classical

namespace QG.Scalar.Scattering
open ScalarModel Canonical.ActiveBands

open private abs_pairCos_le_one from QG.Scalar.Scattering.PhaseSpace.PairMeasurable
open private shell_leg_norm_le_total from QG.Scalar.Scattering.Collision.Occupation.MarkedPointwise
open private lateCut_angular_norm from QG.Scalar.Scattering.LateTime.Angles.LateCutWeight
open private lateMany_mul_inv_pow from QG.Scalar.Scattering.LateTime.Waves.LateManyLinear

private def lateAngularBroadRatio (p q : Shell 2) (i j : Spins 2) : ℝ :=
  (1-pairCos p q i j)/2

private def lateAngularBroadAdjust (A : CollisionData) (ξ : ℝ) (i j : Spins 2) : ℝ :=
  if mixedPair i ∧ mixedPair j then A.adjust ξ else 0

private theorem lateAngularBroad_ratio_mem (p q : Shell 2) (i j : Spins 2) :
    lateAngularBroadRatio p q i j ∈ Icc (0:ℝ) 1 := by
  have hb := abs_le.mp (abs_pairCos_le_one p q i j)
  constructor <;> dsimp only [lateAngularBroadRatio] <;> linarith only [hb.1, hb.2]

private theorem lateAngularBroad_formula (A : CollisionData) (c : Constants) (p q : Shell 2)
    (i j : Spins 2)
    (hξ : c.G * invariantMass (total p)^2 / c.hbar ≤ A.edge/2) :
    let ξ := c.G * invariantMass (total p)^2 / c.hbar
    let F := lateAngularFactors A ξ (lateAngularBroadRatio p q i j)
      (lateAngularBroadAdjust A ξ i j)
    pairKernel A c true p q i j =
      if allScalar i ∧ allScalar j then (F.1 : ℂ) else treeEntry c p q i j / 2 * (F.2 : ℂ) := by
  intro ξ F
  let r := lateAngularBroadRatio p q i j
  let d := r*(1-r)
  let w := ξ * Real.sqrt (1-d)
  have hr := lateAngularBroad_ratio_mem p q i j
  have hd : 0 ≤ d := mul_nonneg hr.1 (sub_nonneg.mpr hr.2)
  have hξ₀ : 0 ≤ ξ := div_nonneg (mul_nonneg c.gravity.le (sq_nonneg _)) c.quantum.le
  have hw : w ≤ A.edge/2 := (mul_le_of_le_one_right hξ₀
    (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith only [hd]⟩)).trans hξ
  have hstep : 2*(w/A.edge) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ A.small.2.1, one_mul]
    linarith only [hw]
  have hζ : A.zeta (w/A.edge) = 1 := by
    rw [CollisionData.zeta, A.step.2.1 _ hstep, sub_zero]
  have hedge : w ≤ A.edge := hw.trans (by linarith only [A.small.2.1])
  dsimp only [w, ξ, d, r, lateAngularBroadRatio] at hζ hedge
  have hcos : 1-2*((1-pairCos p q i j)/2) = pairCos p q i j := by ring
  by_cases hi : allScalar i ∧ allScalar j <;> by_cases hm : mixedPair i ∧ mixedPair j <;>
    simp [pairKernel, F, ξ, lateAngularFactors, lateAngularBroadAdjust, lateAngularBroadRatio,
      hζ, hedge, hcos, hi, hm]

/-- Pull back a real neighbourhood estimate along a map defined on a conserving fibre. -/
private theorem lateAngularBroad_pull_eventually {p q : Shell 2} {f : Shell 2 → ℝ}
    {C : ℝ} (hC : 0 < C) {s : ℝ → Prop} (hs : ∀ᶠ x in 𝓝 (f p), s x)
    (hf : ∀ v, total v = total q → |f p - f v| ≤ C*‖p-v‖) :
    ∀ᶠ v in 𝓝 p, total v = total q → s (f v) := by
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.mp hs
  filter_upwards [Metric.ball_mem_nhds p (div_pos hρ hC)] with v hv htot
  apply hball
  rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hv
  rw [dist_comm, Real.dist_eq]
  exact (hf v htot).trans_lt (by rwa [mul_comm, ← lt_div_iff₀ hC])

private def LateAngularBroadAt (p q : Shell 2) (f : Shell 2 → ℂ) (B : ℝ) : Prop :=
  ‖f p‖ ≤ B ∧ ∀ᶠ v in 𝓝 p, total v = total q → ‖f p-f v‖ ≤ B*‖p-v‖

private theorem LateAngularBroadAt.mono {p q : Shell 2} {f : Shell 2 → ℂ} {B C : ℝ}
    (h : LateAngularBroadAt p q f B) (hBC : B ≤ C) : LateAngularBroadAt p q f C := by
  refine ⟨h.1.trans hBC, ?_⟩
  filter_upwards [h.2] with v hv ht
  exact (hv ht).trans (mul_le_mul_of_nonneg_right hBC (norm_nonneg _))

private theorem LateAngularBroadAt.mul {p q : Shell 2} {f g : Shell 2 → ℂ} {B C : ℝ}
    (hf : LateAngularBroadAt p q f B) (hg : LateAngularBroadAt p q g C) :
    LateAngularBroadAt p q (fun v => f v*g v) (3*B*C) := by
  have hB := (norm_nonneg _).trans hf.1
  have hC := (norm_nonneg _).trans hg.1
  refine ⟨?_, ?_⟩
  · rw [norm_mul]
    exact (mul_le_mul hf.1 hg.1 (norm_nonneg _) hB).trans
      (by linarith only [mul_nonneg hB hC])
  filter_upwards [hf.2, hg.2, Metric.ball_mem_nhds p (zero_lt_one : (0:ℝ)<1)]
    with v hf' hg' hv htot
  have hv₁ : ‖p-v‖ ≤ 1 := by
    rw [Metric.mem_ball, dist_comm, dist_eq_norm] at hv
    exact hv.le
  have hg₁ : ‖g v‖ ≤ 2*C := by
    have hd := (hg' htot).trans (mul_le_of_le_one_right hC hv₁)
    have hn := norm_sub_norm_le (g v) (g p)
    rw [norm_sub_rev] at hn
    linarith only [hg.1, hd, hn]
  change ‖f p*g p-f v*g v‖ ≤ _
  rw [show f p*g p-f v*g v = f p*(g p-g v)+(f p-f v)*g v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact (add_le_add (mul_le_mul hf.1 (hg' htot) (norm_nonneg _) hB)
    (mul_le_mul (hf' htot) hg₁ (norm_nonneg _) (by positivity))).trans_eq (by ring)

set_option maxHeartbeats 1800000 in
theorem late_angular_broad (A : CollisionData) (c : Constants)
    (hc : OrderedChargeEquation c A) {M : ℝ} (hM : 0 ≤ M)
    (hadj : ∀ ξ ∈ Ioc (0:ℝ) (1/2), |A.adjust ξ| ≤ M) :
    ∃ e ∈ Ioo (0:ℝ) 1, ∃ b : ℕ, ∀ᶠ δ in 𝓝[>] (0:ℝ),
      ∀ k : ℕ, δ ≤ dyad k →
        LateAngularBound (block canonicalActiveBands A c (2*k+1) 2 2) δ e (δ^b)⁻¹ := by
  classical
  obtain ⟨a, ha⟩ := late_angular_factor_price A c hc hM
  obtain ⟨b, C, hC, hTree⟩ := late_tree_jet c 2 2
  obtain ⟨D, hD, hBand⟩ := late_angular_jet
  obtain ⟨l, _, hl, _, hSupport⟩ := canonicalActiveBands.support
  let g := c.G/c.hbar
  let cap := min (1/2 : ℝ) (A.edge/2)
  let e := min (1/2 : ℝ) (cap/(1+g))
  let W := 16 + (C+1) + D
  let N := 5*a+5*b+3
  have hg : 0 < g := div_pos c.gravity c.quantum
  have hcap : 0 < cap := lt_min (by norm_num) (half_pos A.small.2.1)
  have hg₁ : 0 < 1+g := by positivity
  have he : e ∈ Ioo (0:ℝ) 1 :=
    ⟨lt_min (by norm_num) (div_pos hcap hg₁), (min_le_left _ _).trans_lt (by norm_num)⟩
  have hW : 0 < W := by dsimp only [W]; positivity
  refine ⟨e, he, 6*N+1, ?_⟩
  have hpow : Tendsto (fun δ : ℝ => δ^5) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun δ : ℝ => δ^5) 0 := continuousAt_id.pow 5
      have hlim := hcont.tendsto.mono_left
        (show 𝓝[>] (0:ℝ) ≤ 𝓝 0 from nhdsWithin_le_nhds)
      change Tendsto (fun δ : ℝ => δ^5) (𝓝[>] 0) (𝓝 ((0:ℝ)^5)) at hlim
      simpa only [zero_pow (by decide : 5 ≠ 0)] using hlim
    · filter_upwards [Ioc_mem_nhdsGT one_pos] with δ hδ
      exact pow_pos hδ.1 _
  filter_upwards [hpow.eventually ha, Ioc_mem_nhdsGT one_pos, Ioc_mem_nhdsGT hg,
    Ioc_mem_nhdsGT (show 0 < l/4 by positivity), Ioc_mem_nhdsGT (inv_pos.mpr hW)]
    with δ hFactor hδ hδg hδl hδW k hk
  let B := (δ^N)⁻¹
  let U := B^2
  have hB : 1 ≤ B := (one_le_inv₀ (pow_pos hδ.1 _)).mpr (pow_le_one₀ hδ.1.le hδ.2)
  have hB₀ : 0 < B := zero_lt_one.trans_le hB
  have hU : 1 ≤ U := one_le_pow₀ hB
  have hWδ : W*δ ≤ 1 := by
    rw [mul_comm, ← le_div_iff₀ hW, one_div]
    exact hδW.2
  have hsmall {E : ℝ} (hE : E ≤ W) : E*δ ≤ 1 :=
    (mul_le_mul_of_nonneg_right hE hδ.1.le).trans hWδ
  have hInv {j : ℕ} (hj : j ≤ N) : (δ^j)⁻¹ ≤ B :=
    inv_anti₀ (pow_pos hδ.1 _) (pow_le_pow_of_le_one hδ.1.le hδ.2 hj)
  have hPrice {E : ℝ} (hE : E ≤ W) {j : ℕ} (hj : j+1 ≤ N) : E/δ^j ≤ B := by
    rw [div_eq_mul_inv]
    exact (lateMany_mul_inv_pow hδ.1 (hsmall hE) j).trans (hInv hj)
  have hGeom : 16/δ^2 ≤ B := hPrice (by dsimp only [W]; linarith only [hC, hD])
    (by dsimp only [N]; omega)
  have hRawTree : C/(δ^5)^b < B := by
    rw [← pow_mul]
    exact (div_lt_div_of_pos_right (show C < C+1 by linarith) (pow_pos hδ.1 _)).trans_le
      (hPrice (by dsimp only [W]; linarith only [hD]) (by dsimp only [N]; omega))
  have hRawFactor : ((δ^5)^a)⁻¹ ≤ B := by
    rw [← pow_mul]
    exact hInv (by dsimp only [N]; omega)
  have hδ₅ : δ^5 ∈ Ioc (0:ℝ) 1 := ⟨pow_pos hδ.1 _, pow_le_one₀ hδ.1.le hδ.2⟩
  have hδ₅δ : δ^5 ≤ δ := pow_le_of_le_one hδ.1.le hδ.2 (by decide : 5 ≠ 0)
  apply LateAngularBound.mono (J := 9*B^6)
  swap
  · dsimp only [B]
    rw [inv_pow, ← pow_mul, Nat.mul_comm N 6]
    exact lateMany_mul_inv_pow hδ.1
      (hsmall (by dsimp only [W]; linarith only [hC, hD])) _
  rw [block_original]
  intro p q ht hq hp i j
  let r (v : Shell 2) := lateAngularBroadRatio v q i j
  let s (v : Shell 2) := pairDistance v q i j
  let θ (v : Shell 2) := (canonicalActiveBands.angular k (s v) : ℂ)
  have hfuture := hq.future hδ.1
  have henergy : (total q).1 ≤ 1 := hq.energy.trans he.2.le
  have hCos (v : Shell 2) (hv : total v = total q) :
      |pairCos p q i j - pairCos v q i j| ≤ (8/δ^2)*‖p-v‖ :=
    late_angular_cos_secant hδ.1 p q v ht hv hfuture henergy hq.mass i j
  have hRatio (v : Shell 2) (hv : total v = total q) : |r p-r v| ≤ B*‖p-v‖ := by
    have hid : r p-r v = -(pairCos p q i j-pairCos v q i j)/2 := by
      simp only [r, lateAngularBroadRatio]
      ring
    rw [hid, abs_div, abs_neg, abs_of_pos (by norm_num : (0:ℝ)<2)]
    calc
      _ ≤ ((8/δ^2)*‖p-v‖)/2 := div_le_div_of_nonneg_right (hCos v hv) (by norm_num)
      _ = (4/δ^2)*‖p-v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        ((div_le_div_of_nonneg_right (by norm_num) (sq_nonneg δ)).trans hGeom) (norm_nonneg _)
  have hDist (v : Shell 2) (hv : total v = total q) : |s p-s v| ≤ B*‖p-v‖ := by
    have hid : s p-s v = -(pairCos p q i j-pairCos v q i j)*(pairCos p q i j+pairCos v q i j) := by
      simp only [s, pairDistance]
      ring
    have hsum : |pairCos p q i j+pairCos v q i j| ≤ 2 :=
      (abs_add_le _ _).trans (by linarith only [abs_pairCos_le_one p q i j, abs_pairCos_le_one v q i j])
    rw [hid, abs_mul, abs_neg]
    calc
      _ ≤ ((8/δ^2)*‖p-v‖)*2 := mul_le_mul (hCos v hv) hsum (abs_nonneg _) (by positivity)
      _ = (16/δ^2)*‖p-v‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hGeom (norm_nonneg _)
  have hvanish (v : Shell 2) (hv : s v < l*dyad k) : θ v = 0 := by
    have hz : canonicalActiveBands.angular k (s v) = 0 := by
      by_contra hn
      exact (not_lt_of_ge (hSupport k _ hn).1) hv
    change (canonicalActiveBands.angular k (s v) : ℂ) = 0
    rw [hz, Complex.ofReal_zero]
  by_cases hz : s p < l*dyad k
  · have hnear := lateAngularBroad_pull_eventually hB₀ (gt_mem_nhds hz) hDist
    change ‖θ p * pairKernel A c true p q i j‖ ≤ _ ∧ ∀ᶠ v in 𝓝 p, total v = total q →
      ‖θ p * pairKernel A c true p q i j - θ v * pairKernel A c true v q i j‖ ≤ _
    refine ⟨by rw [hvanish p hz, zero_mul, norm_zero]; positivity, ?_⟩
    filter_upwards [hnear] with v hv hvt
    rw [hvanish p hz, hvanish v (hv hvt), zero_mul, zero_mul, sub_self, norm_zero]
    positivity
  have hsep : δ^2 ≤ s p/4 := by
    have ht₁ : δ*δ ≤ (l/4)*dyad k := mul_le_mul hδl.2 hk hδ.1.le (by positivity)
    have ht₂ : l*dyad k ≤ s p := le_of_not_gt hz
    rw [pow_two]
    exact ht₁.trans (by linarith only [ht₂])
  have hRbounds := lateAngularBroad_ratio_mem p q i j
  have hRatioDist : s p/4 = r p*(1-r p) := by
    simp only [s, pairDistance, r, lateAngularBroadRatio]
    ring
  have hfloorR : r p ∈ Icc (δ^5) (1-δ^5) := by
    have hδ₂ : δ^5 ≤ δ^2 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide)
    have hr₁ : r p*(1-r p) ≤ r p :=
      mul_le_of_le_one_right hRbounds.1 (sub_le_self _ hRbounds.1)
    have hr₂ : r p*(1-r p) ≤ 1-r p :=
      mul_le_of_le_one_left (sub_nonneg.mpr hRbounds.2) hRbounds.2
    rw [hRatioDist] at hsep
    exact ⟨hδ₂.trans (hsep.trans hr₁), le_sub_comm.mp (hδ₂.trans (hsep.trans hr₂))⟩
  let m := invariantMass (total q)
  let ξ := c.G*m^2/c.hbar
  let h := lateAngularBroadAdjust A ξ i j
  have hm : 0 < m := hδ.1.trans_le hq.mass
  have hmₑ : m ≤ e := (mass_le_lab_energy _ hfuture).trans hq.energy
  have hξeq : ξ = g*m^2 := by dsimp only [ξ, g]; ring
  have hξcap : ξ ≤ cap := by
    have hm₂ : m^2 ≤ e :=
      (pow_le_pow_left₀ hm.le hmₑ 2).trans (pow_le_of_le_one he.1.le he.2.le (by decide))
    rw [hξeq]
    calc
      _ ≤ (1+g)*e := mul_le_mul (by linarith) hm₂ (sq_nonneg _) hg₁.le
      _ ≤ (1+g)*(cap/(1+g)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hg₁.le
      _ = cap := by field_simp
  have hξlower : δ^5 ≤ ξ := by
    rw [hξeq]
    calc
      _ ≤ δ^3 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide)
      _ = δ*δ^2 := by ring
      _ ≤ _ := mul_le_mul hδg.2 (pow_le_pow_left₀ hδ.1.le hq.mass 2) (sq_nonneg _) hg.le
  have hh : |h| ≤ M := by
    by_cases hi : mixedPair i ∧ mixedPair j
    · simpa only [h, lateAngularBroadAdjust, ite_eq_left hi] using
        hadj ξ ⟨hδ₅.1.trans_le hξlower, hξcap.trans (min_le_left _ _)⟩
    · simpa only [h, lateAngularBroadAdjust, ite_eq_right hi, abs_zero] using hM
  let F (v : Shell 2) := lateAngularFactors A ξ (r v) h
  obtain ⟨hF, hFs⟩ := hFactor ξ ⟨hξlower, hξcap.trans ((min_le_left _ _).trans (by norm_num))⟩
    (r p) hfloorR h hh
  have hFnear := lateAngularBroad_pull_eventually hB₀ hFs hRatio
  have hFdiff : ∀ᶠ v in 𝓝 p, total v = total q → ‖F p-F v‖ ≤ U*‖p-v‖ := by
    filter_upwards [hFnear] with v hv hvt
    exact ((hv hvt).trans (mul_le_mul hRawFactor (hRatio v hvt)
      (abs_nonneg _) hB₀.le)).trans_eq (by dsimp only [U]; ring)
  have hCoord (f : ℝ × ℝ → ℝ) (hn : ∀ x, ‖f x‖ ≤ ‖x‖)
      (hd : ∀ x y, ‖f x-f y‖ ≤ ‖x-y‖) :
      LateAngularBroadAt p q (fun v => (f (F v) : ℂ)) U := by
    have hBU : B ≤ U := by dsimp only [U]; rw [pow_two]; exact le_mul_of_one_le_right hB₀.le hB
    refine ⟨by rw [Complex.norm_real]; exact (hn (F p)).trans ((hF.trans hRawFactor).trans hBU), ?_⟩
    filter_upwards [hFdiff] with v hv hvt
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (hd (F p) (F v)).trans (hv hvt)
  have hFirst := hCoord Prod.fst norm_fst_le (fun x y => norm_fst_le (x-y))
  have hSecond := hCoord Prod.snd norm_snd_le (fun x y => norm_snd_le (x-y))
  have hVirt (A' : Finset (PairIndex 2 2)) (hA' : A' ∈ internal (PairIndex 2 2)) :
      δ^5 ≤ |squareMass (signedLegs p q) A'| := by
    calc
      _ ≤ δ^4 := pow_le_pow_of_le_one hδ.1.le hδ.2 (by decide)
      _ = δ^2*δ^2 := by ring
      _ ≤ m^2*(s p/4) := mul_le_mul (pow_le_pow_left₀ hδ.1.le hq.mass 2) hsep
        (sq_nonneg _) (sq_nonneg _)
      _ ≤ _ := by
        change invariantMass (total q)^2*(pairDistance p q i j/4) ≤ _
        rw [← ht]
        exact late_angular_transfer_floor p q (ht.symm ▸ hfuture) ht i j A' hA'
  have hNormP : ‖p‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
    (shell_leg_norm_le_total p a).trans (ht.symm ▸ henergy)
  have hNormQ : ‖q‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun a =>
    (shell_leg_norm_le_total q a).trans henergy
  have hTj : LateLabJet (fun z : Shell 2 × Shell 2 => treeEntry c z.1 z.2 i j) (p,q)
      (C/(δ^5)^b) :=
    hTree (δ^5) hδ₅ p q hNormP hNormQ
      (fun a => hδ₅δ.trans (hp a)) (fun a => hδ₅δ.trans (hq.leg a)) hVirt i j
  have hT : LateAngularBroadAt p q (fun v => treeEntry c v q i j / 2) U := by
    have hBU : B ≤ U := by dsimp only [U]; rw [pow_two]; exact le_mul_of_one_le_right hB₀.le hB
    have hnorm (z : ℂ) : ‖z/2‖ ≤ ‖z‖ := by
      rw [norm_div, show ‖(2:ℂ)‖ = 2 by norm_num]
      exact div_le_self (norm_nonneg _) (by norm_num)
    refine ⟨(hnorm _).trans ((hTj.2.1.trans hRawTree.le).trans hBU), ?_⟩
    filter_upwards [hTj.incoming hRawTree] with v hv _
    rw [← sub_div]
    exact (hnorm _).trans (hv.trans (mul_le_mul_of_nonneg_right hBU (norm_nonneg _)))
  have hKernel : LateAngularBroadAt p q (fun v => pairKernel A c true v q i j) (3*U*U) := by
    have hEq (v : Shell 2) (hvt : total v = total q) :
        pairKernel A c true v q i j =
          if allScalar i ∧ allScalar j then ((F v).1 : ℂ)
          else treeEntry c v q i j / 2 * ((F v).2 : ℂ) := by
      have hξedge : c.G * invariantMass (total v)^2/c.hbar ≤ A.edge/2 := by
        rw [hvt]
        exact hξcap.trans (min_le_right _ _)
      simpa only [F, ξ, h, r, hvt] using lateAngularBroad_formula A c v q i j hξedge
    by_cases hi : allScalar i ∧ allScalar j
    · have hUU : U ≤ 3*U*U :=
        (le_mul_of_one_le_left (zero_le_one.trans hU) (by norm_num : (1:ℝ) ≤ 3)).trans
          (le_mul_of_one_le_right (by positivity) hU)
      have h' := hFirst.mono hUU
      refine ⟨?_, ?_⟩
      · change ‖pairKernel A c true p q i j‖ ≤ _
        rw [hEq p ht, ite_eq_left hi]
        exact h'.1
      filter_upwards [h'.2] with v hv hvt
      simp only [hEq p ht, hEq v hvt, ite_eq_left hi]
      exact hv hvt
    · have h' := hT.mul hSecond
      refine ⟨?_, ?_⟩
      · change ‖pairKernel A c true p q i j‖ ≤ _
        rw [hEq p ht, ite_eq_right hi]
        exact h'.1
      filter_upwards [h'.2] with v hv hvt
      simp only [hEq p ht, hEq v hvt, ite_eq_right hi]
      exact hv hvt
  have h₄ : (4:ℝ)^k ≤ δ⁻¹ := by
    simpa only [dyad, inv_pow, inv_inv] using inv_anti₀ hδ.1 hk
  have hBandPrice : D*(4:ℝ)^k ≤ B := by
    calc
      _ ≤ D*δ⁻¹ := mul_le_mul_of_nonneg_left h₄ hD
      _ = D/δ^1 := by rw [pow_one, div_eq_mul_inv]
      _ ≤ _ := hPrice (by dsimp only [W]; linarith only [hC]) (by dsimp only [N]; omega)
  have hθ : LateAngularBroadAt p q θ U := by
    refine ⟨?_, Eventually.of_forall fun v hvt => ?_⟩
    · change ‖(canonicalActiveBands.angular k (s p) : ℂ)‖ ≤ U
      rw [Complex.norm_real]
      exact (lateCut_angular_norm k _).trans hU
    have hL := Convex.norm_image_sub_le_of_norm_deriv_le (s := (univ : Set ℝ))
      (fun x _ => (canonicalActiveBands.smooth k 1).differentiable one_ne_zero x)
      (fun x _ => hBand k x) convex_univ (mem_univ (s v)) (mem_univ (s p))
    dsimp only [θ]
    rw [← Complex.ofReal_sub, Complex.norm_real]
    exact (hL.trans (mul_le_mul hBandPrice
      (by simpa only [Real.norm_eq_abs] using hDist v hvt) (norm_nonneg _) hB₀.le)).trans_eq
        (by dsimp only [U]; ring)
  have hBlock := hθ.mul hKernel
  have hEqPrice : 3*U*(3*U*U) = 9*B^6 := by dsimp only [U]; ring
  rw [hEqPrice] at hBlock
  exact hBlock

end QG.Scalar.Scattering
