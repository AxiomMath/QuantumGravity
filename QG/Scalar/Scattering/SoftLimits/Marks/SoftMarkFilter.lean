import QG.Scalar.Scattering.Trees.Expansion.FastTreeFilter

/-! Compactness of the rescaled gap filter at moving regular momenta. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private fastTreeFilter_normalize from QG.Scalar.Scattering.Trees.Expansion.FastTreeFilter
open private cutDyad cutDyad_pos rareGapFactor gapStageWidth gapStageWidth_tendsto
  activeDyads_eventually planeTriple_ne_zero_ae rarePlane_smul rarePlane_continuous
  rareSplitGap_continuous rareSplitGap_smul rareTripleRadius rareTripleRadius_pos
  rareTripleRadius_continuous rareTripleRadius_smul
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

private theorem softMarkFilter_finite_shifts (D : RareGapCut)
    {L U : ℝ} (hL : 0 < L) (hU : 0 < U) :
    ∃ S : Finset ℤ, ∀ q ∈ Icc L U, ∀ k ∉ S, D.rho ((2 : ℝ) ^ k * q) = 0 := by
  obtain ⟨lo, hlo⟩ := exists_mem_Ico_zpow (div_pos (by norm_num : (0 : ℝ) < 1 / 4) hU)
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hi, hhi⟩ := exists_mem_Ico_zpow (one_div_pos.mpr hL) (by norm_num : (1 : ℝ) < 2)
  refine ⟨Finset.Icc lo hi, fun q hq k hk => ?_⟩
  by_contra hn
  have hs := D.support (subset_tsupport _ (Function.mem_support.mpr hn))
  have hside : k < lo ∨ hi < k := by
    simpa only [Finset.mem_Icc, not_and_or, not_le] using hk
  rcases hside with hlo' | hhi'
  · have hle : (2 : ℝ) ^ k ≤ (1 / 4 : ℝ) / U :=
      (zpow_le_zpow_right₀ (by norm_num) hlo'.le).trans hlo.1
    exact hs.1.not_ge ((mul_le_mul_of_nonneg_left hq.2 (by positivity)).trans
      ((le_div_iff₀ hU).mp hle))
  · have hle : (1 : ℝ) / L ≤ (2 : ℝ) ^ k :=
      hhi.2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    exact hs.2.not_ge (((div_le_iff₀ hL).mp hle).trans
      (mul_le_mul_of_nonneg_left hq.1 (by positivity)))

private theorem softMarkFilter_plateau (cut : ShearCut) (D : RareGapCut)
    {z : Space3 × Space3} (hz : ∀ i, planeTriple z i ≠ 0) (hgap : 0 < rareSplitGap z) :
    ∃ T : ℝ, ∀ᶠ w in 𝓝 z, ∀ t ≥ T, ∀ d > (0 : ℝ), rareGapFactor cut D t (d • w) = 1 := by
  let R (w : Space3 × Space3) := rareTripleRadius (planeTriple w)
  have hR : Continuous R := rareTripleRadius_continuous.comp rarePlane_continuous
  have hpos : 0 < R z := rareTripleRadius_pos _ (hz 0)
  have hleg (i : Fin 3) : Continuous (fun w => ‖planeTriple w i‖) :=
    ((continuous_apply i).comp rarePlane_continuous).norm
  have hwidth := gapStageWidth_tendsto D
  have hT : ∀ᶠ t in atTop, D.firstStage ≤ D.stage t ∧
      2 * R z / rareSplitGap z + 1 ≤ gapStageWidth D t ∧
      ∀ i : Fin 3, 2 * R z / ‖planeTriple z i‖ + 1 ≤ gapStageWidth D t :=
    (D.stage_tendsto.eventually_ge_atTop _).and
      ((hwidth.eventually_ge_atTop _).and (eventually_all.mpr fun _ => hwidth.eventually_ge_atTop _))
  obtain ⟨T, hT⟩ := eventually_atTop.mp hT
  have hgapPos : ∀ᶠ w in 𝓝 z, 0 < rareSplitGap w :=
    rareSplitGap_continuous.continuousAt.eventually (Ioi_mem_nhds hgap)
  have hlegPos : ∀ᶠ w in 𝓝 z, ∀ i : Fin 3, 0 < ‖planeTriple w i‖ :=
    eventually_all.mpr fun i => (hleg i).continuousAt.eventually (Ioi_mem_nhds (norm_pos_iff.mpr (hz i)))
  have htwoR : Continuous (fun w => 2 * R w) := continuous_const.mul hR
  have hgapBound : ∀ᶠ w in 𝓝 z, 2 * R w / rareSplitGap w < 2 * R z / rareSplitGap z + 1 := by
    have hratio : ContinuousAt (fun w => 2 * R w / rareSplitGap w) z :=
      htwoR.continuousAt.div rareSplitGap_continuous.continuousAt hgap.ne'
    exact hratio.eventually (Iio_mem_nhds (lt_add_one _))
  have hlegBound : ∀ᶠ w in 𝓝 z, ∀ i : Fin 3,
      2 * R w / ‖planeTriple w i‖ < 2 * R z / ‖planeTriple z i‖ + 1 :=
    eventually_all.mpr fun i => by
      have hratio : ContinuousAt (fun w => 2 * R w / ‖planeTriple w i‖) z :=
        htwoR.continuousAt.div (hleg i).continuousAt (norm_pos_iff.mpr (hz i)).ne'
      exact hratio.eventually (Iio_mem_nhds (lt_add_one _))
  refine ⟨T, ?_⟩
  filter_upwards [hR.continuousAt.eventually (Ioi_mem_nhds hpos), hgapPos, hlegPos,
    hgapBound, hlegBound] with w hRw hgw hlw hgb hlb t ht d hd
  obtain ⟨hstage, hgwidth, hlwidth⟩ := hT t ht
  have hrad : rareTripleRadius (planeTriple (d • w)) = d * R w := by
    rw [rarePlane_smul, rareTripleRadius_smul hd.le]
  have hg : cut.mu (gapStageWidth D t * rareSplitGap (d • w) /
      rareTripleRadius (planeTriple (d • w))) = 1 := by
    apply cut.step.2.2
    rw [hrad, rareSplitGap_smul hd.le, ← mul_assoc, mul_comm (gapStageWidth D t) d,
      mul_assoc, mul_div_mul_left _ _ hd.ne']
    exact (le_div_iff₀ hRw).mpr ((div_le_iff₀ hgw).mp (hgb.le.trans hgwidth))
  have hl (i : Fin 3) : cut.mu (gapStageWidth D t * ‖planeTriple (d • w) i‖ /
      rareTripleRadius (planeTriple (d • w))) = 1 := by
    apply cut.step.2.2
    rw [hrad, rarePlane_smul, norm_smul, Real.norm_of_nonneg hd.le, ← mul_assoc,
      mul_comm (gapStageWidth D t) d, mul_assoc, mul_div_mul_left _ _ hd.ne']
    exact (le_div_iff₀ hRw).mpr ((div_le_iff₀ (hlw i)).mp ((hlb i).le.trans (hlwidth i)))
  simp only [rareGapFactor, ite_eq_left hstage, hg, hl, Finset.prod_const_one, mul_one]

/-- One subsequence of the normalized dyads converges along every sequence
of momentum pairs tending to a point with nonzero legs and positive gap. -/
theorem softMark_filter_subseq (cut : ShearCut) (D : RareGapCut) (I : ℕ → Finset ℕ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Space3 × Space3 → ℝ,
      ∀ᵐ z ∂volume, ∀ y : ℕ → Space3 × Space3, Tendsto y atTop (𝓝 z) →
        Tendsto (fun j => fastTreeFilter cut D (I (r j)) (a (r j)) (y j)) atTop (𝓝 (g z)) := by
  classical
  have haPos : ∀ᶠ j in atTop, 0 < a j := ha.eventually self_mem_nhdsWithin
  let m (j : ℕ) : ℤ := if h : 0 < a j then (fastTreeFilter_normalize h).choose else 0
  let b (j : ℕ) := (2 : ℝ) ^ m j * a j
  have hb : ∀ᶠ j in atTop, b j ∈ Icc (1 : ℝ) 2 := haPos.mono fun j hj => by
    simpa only [b, m, dite_eq_left hj] using (fastTreeFilter_normalize hj).choose_spec
  let e (j : ℕ) : ℕ ↪ ℤ := ⟨fun n => (n : ℤ) + D.first - m j, fun u v h => by
    change (u : ℤ) + D.first - m j = (v : ℤ) + D.first - m j at h
    omega⟩
  let J (j : ℕ) := (I j).map (e j)
  let mask (j : ℕ) (k : ℤ) : Bool := decide (k ∈ J j)
  let x (j : ℕ) := (b j, mask j)
  have hcompact : IsCompact (Icc (1 : ℝ) 2 ×ˢ (univ : Set (ℤ → Bool))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨p, hp, r, hr, hlim⟩ := hcompact.tendsto_subseq' (x := x)
    (hb.mono fun _ hj => ⟨hj, mem_univ _⟩).frequently
  let R (w : Space3 × Space3) := rareTripleRadius (planeTriple w)
  have hR : Continuous R := rareTripleRadius_continuous.comp rarePlane_continuous
  let weight (v : Bool) : ℝ := if v then 1 else 0
  let g (z : Space3 × Space3) := ∑' k : ℤ, weight (p.2 k) * D.rho ((2 : ℝ) ^ k * (p.1 * R z))
  refine ⟨r, hr, g, ?_⟩
  filter_upwards [planeTriple_ne_zero_ae, rareSplitGap_pos_ae] with z hz hgap
  intro y hy
  have hRpos : 0 < R z := rareTripleRadius_pos _ (hz 0)
  have hRlim : Tendsto (fun j => R (y j)) atTop (𝓝 (R z)) :=
    (hR.tendsto z).comp hy
  have hRbounds : ∀ᶠ j in atTop, R (y j) ∈ Icc (R z / 2) (2 * R z) := by
    filter_upwards [hRlim.eventually (Ioo_mem_nhds (show R z / 2 < R z by linarith)
      (show R z < 2 * R z by linarith))]
      with j hj using Ioo_subset_Icc_self hj
  obtain ⟨S, hS⟩ := softMarkFilter_finite_shifts D
    (show 0 < R z / 2 by positivity) (show 0 < 4 * R z by positivity)
  have hprod {s ρ : ℝ} (hs : s ∈ Icc (1 : ℝ) 2) (hρ : ρ ∈ Icc (R z / 2) (2 * R z)) :
      s * ρ ∈ Icc (R z / 2) (4 * R z) := by
    have hρ₀ : 0 ≤ ρ := (by positivity : 0 ≤ R z / 2).trans hρ.1
    refine ⟨hρ.1.trans (le_mul_of_one_le_left hρ₀ hs.1), ?_⟩
    calc
      s * ρ ≤ 2 * (2 * R z) := mul_le_mul hs.2 hρ.2 hρ₀ (by norm_num)
      _ = 4 * R z := by ring
  have hg : g z = ∑ k ∈ S, weight (p.2 k) * D.rho ((2 : ℝ) ^ k * (p.1 * R z)) := by
    apply tsum_eq_sum
    intro k hk
    rw [hS _ (hprod hp.1 ⟨by linarith, by linarith⟩) k hk, mul_zero]
  obtain ⟨T, hplateau⟩ := softMarkFilter_plateau cut D hz hgap
  have hlate := activeDyads_eventually (fun j => (a (r j))⁻¹)
    (tendsto_inv_nhdsGT_zero.comp (ha.comp hr.tendsto_atTop))
    (by norm_num : (0 : ℝ) < 1/4) (show 0 < 2 * R z by positivity) D.first
    (eventually_ge_atTop T)
  have hEq : (fun j => fastTreeFilter cut D (I (r j)) (a (r j)) (y j)) =ᶠ[atTop]
      (fun j => ∑ k ∈ S, weight (mask (r j) k) * D.rho ((2 : ℝ) ^ k * (b (r j) * R (y j)))) := by
    filter_upwards [hr.tendsto_atTop.eventually haPos, hr.tendsto_atTop.eventually hb,
      hRbounds, hy.eventually hplateau, hlate] with j haj hbj hRj hpj hlj
    have hrad : rareTripleRadius (planeTriple (a (r j) • y j)) = a (r j) * R (y j) := by
      rw [rarePlane_smul, rareTripleRadius_smul haj.le]
    have harg (n : ℕ) : cutDyad D.first n * (a (r j) * R (y j)) =
        (2 : ℝ) ^ e (r j) n * (b (r j) * R (y j)) := by
      have he : e (r j) n + m (r j) = ((n + D.first : ℕ) : ℤ) := by
        change (n : ℤ) + D.first - m (r j) + m (r j) = ((n + D.first : ℕ) : ℤ)
        simp
      rw [← show (2 : ℝ) ^ (e (r j) n + m (r j)) = cutDyad D.first n by
        rw [he, zpow_natCast]; rfl, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
      dsimp only [b]
      ring
    calc
      fastTreeFilter cut D (I (r j)) (a (r j)) (y j) =
          ∑ n ∈ I (r j), D.rho (cutDyad D.first n * (a (r j) * R (y j))) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [rareReturn_gapShell, hrad]
        by_cases hn : D.rho (cutDyad D.first n * (a (r j) * R (y j))) = 0
        · rw [hn, zero_mul]
        · have hlo := (D.support (subset_tsupport _ (Function.mem_support.mpr hn))).1
          have hstage := hlj n (by
            rw [inv_inv]
            exact hlo.trans_le (mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hRj.2 haj.le) (cutDyad_pos _ _).le))
          rw [hpj _ hstage _ haj, mul_one]
      _ = ∑ k ∈ J (r j), D.rho ((2 : ℝ) ^ k * (b (r j) * R (y j))) := by
        change (∑ n ∈ I (r j), _) = ∑ k ∈ (I (r j)).map (e (r j)), _
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun n _ => congrArg D.rho (harg n)
      _ = ∑ k ∈ S.filter (fun k => k ∈ J (r j)), D.rho ((2 : ℝ) ^ k * (b (r j) * R (y j))) := by
        symm
        refine Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2) ?_
        intro k hk hk'
        exact hS _ (hprod hbj hRj) k (fun hkS => hk' (Finset.mem_filter.mpr ⟨hkS, hk⟩))
      _ = ∑ k ∈ S, weight (mask (r j) k) * D.rho ((2 : ℝ) ^ k * (b (r j) * R (y j))) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ J (r j) <;> simp [weight, mask, hk]
  rw [hg]
  refine Tendsto.congr' hEq.symm (tendsto_finsetSum S fun k _ => ?_)
  have hweight : Continuous weight := continuous_of_discreteTopology
  have hcoord := hweight.comp ((continuous_apply k).comp (continuous_snd :
    Continuous (Prod.snd : ℝ × (ℤ → Bool) → (ℤ → Bool))))
  have hm : Tendsto (fun j => weight (mask (r j) k)) atTop (𝓝 (weight (p.2 k))) :=
    (hcoord.tendsto p).comp hlim
  have hbLim : Tendsto (fun j => b (r j)) atTop (𝓝 p.1) :=
    (continuous_fst.tendsto p).comp hlim
  exact hm.mul (((D.smooth 0).continuous.tendsto _).comp ((hbLim.mul hRlim).const_mul _))

end QG.Scalar.Scattering
