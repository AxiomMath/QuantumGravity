import QG.Scalar.Fields.Returns.Gap.RareReturnGapShell

/-! Compactness of an arbitrary choice of dyads after dilating the physical vertices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel Boson Fields

open private gapShell_measurable gapShell_contract gapShell_radius_bounds
  from QG.Scalar.Fields.Returns.Gap.RareReturnGapShell
open private cutDyad rareGapFactor rareGapFactor_bounded rareGapFactor_eventually_one
  activeDyads_eventually planeTriple_ne_zero_ae rarePlane_smul rareTripleRadius
  rareTripleRadius_nonneg rareTripleRadius_pos rareTripleRadius_smul
  from QG.Scalar.Fields.Returns.Laws.RareScalarFilters

/-- The gap multiplier restricted to a finite set of dyads at a common scale. -/
def fastTreeFilter (cut : ShearCut) (D : RareGapCut) (I : Finset ℕ) (a : ℝ)
    (z : Space3 × Space3) : ℝ :=
  ∑ n ∈ I, rareReturn_gapShell cut D n (a • z)

theorem fastTreeFilter_measurable (cut : ShearCut) (D : RareGapCut) (I : Finset ℕ) (a : ℝ) :
    Measurable (fastTreeFilter cut D I a) :=
  Finset.measurable_sum I fun n _ => (gapShell_measurable cut D n).comp (measurable_const_smul a)

theorem fastTreeFilter_contract (cut : ShearCut) (D : RareGapCut) (I : Finset ℕ) (a : ℝ)
    (z : Space3 × Space3) : ‖fastTreeFilter cut D I a z‖ ≤ 1 := by
  have hnonneg : 0 ≤ fastTreeFilter cut D I a z :=
    Finset.sum_nonneg fun n _ => (gapShell_contract cut D n (a • z)).1
  rw [Real.norm_of_nonneg hnonneg]
  let R := rareTripleRadius (planeTriple (a • z))
  rcases (rareTripleRadius_nonneg (planeTriple (a • z))).eq_or_lt with hzero | hR
  · have hρ : D.rho 0 = 0 := by
      by_contra hn
      have hm := D.support (subset_tsupport _ (Function.mem_support.mpr hn))
      exact (by norm_num : ¬ (1 / 4 : ℝ) < 0) hm.1
    simp [fastTreeFilter, rareReturn_gapShell, ← hzero, hρ]
  · have hpart := D.partition R hR
    let e : ℕ ↪ ℤ := ⟨fun n => ((n + D.first : ℕ) : ℤ), fun _ _ h =>
      Nat.add_right_cancel (Int.ofNat.inj h)⟩
    calc
      fastTreeFilter cut D I a z ≤ ∑ n ∈ I, D.rho ((2 : ℝ) ^ e n * R) := by
        refine Finset.sum_le_sum fun n _ => ?_
        simp only [rareReturn_gapShell, e, cutDyad, R]
        exact mul_le_of_le_one_right (D.nonneg _) (rareGapFactor_bounded cut D _ _).2
      _ = ∑ k ∈ I.map e, D.rho ((2 : ℝ) ^ k * R) := by rw [Finset.sum_map]
      _ ≤ 1 := hpart.tsum_eq ▸ hpart.summable.sum_le_tsum _ (fun k _ => D.nonneg _)

private theorem fastTreeFilter_normalize {a : ℝ} (ha : 0 < a) :
    ∃ m : ℤ, (2 : ℝ) ^ m * a ∈ Icc 1 2 := by
  obtain ⟨j, hj⟩ := exists_mem_Ico_zpow ha (by norm_num : (1 : ℝ) < 2)
  refine ⟨-j, ?_⟩
  rw [zpow_neg, ← div_eq_inv_mul]
  refine ⟨(le_div_iff₀ (by positivity)).mpr (by simpa only [one_mul] using hj.1), ?_⟩
  apply (div_le_iff₀ (by positivity)).mpr
  simpa only [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_one, mul_comm] using hj.2.le

private theorem fastTreeFilter_finite_shifts (D : RareGapCut) {R : ℝ} (hR : 0 < R) :
    ∃ S : Finset ℤ, ∀ b ∈ Icc (1 : ℝ) 2, ∀ k ∉ S, D.rho ((2 : ℝ) ^ k * b * R) = 0 := by
  obtain ⟨lo, hlo⟩ := exists_mem_Ico_zpow (show 0 < (1 / 8 : ℝ) / R by positivity)
    (by norm_num : (1 : ℝ) < 2)
  obtain ⟨hi, hhi⟩ := exists_mem_Ico_zpow (one_div_pos.mpr hR) (by norm_num : (1 : ℝ) < 2)
  refine ⟨Finset.Icc lo hi, fun b hb k hk => ?_⟩
  by_contra hn
  have hsupport := D.support (subset_tsupport _ (Function.mem_support.mpr hn))
  have hside : k < lo ∨ hi < k := by
    simpa only [Finset.mem_Icc, not_and_or, not_le] using hk
  rcases hside with hlow | hhigh
  · have hklo : (2 : ℝ) ^ k ≤ (1 / 8 : ℝ) / R :=
      (zpow_le_zpow_right₀ (by norm_num) hlow.le).trans hlo.1
    have hprod := (le_div_iff₀ hR).mp hklo
    have hupper : (2 : ℝ) ^ k * b * R ≤ (2 : ℝ) ^ k * 2 * R :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb.2 (by positivity)) hR.le
    linarith only [hsupport.1, hupper, hprod]
  · have hkhi : (1 : ℝ) / R ≤ (2 : ℝ) ^ k :=
      hhi.2.le.trans (zpow_le_zpow_right₀ (by norm_num) (by omega))
    have hprod := (div_le_iff₀ hR).mp hkhi
    have hlower : (2 : ℝ) ^ k * R ≤ (2 : ℝ) ^ k * b * R :=
      mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hb.1) hR.le
    exact (hprod.trans hlower).not_gt hsupport.2

/-- Every sequence of finite dyad selections at scales tending to zero from
above has a subsequence converging almost everywhere in the two momenta. -/
theorem fastTreeFilter_subseq (cut : ShearCut) (D : RareGapCut) (I : ℕ → Finset ℕ)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[>] 0)) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ ∃ g : Space3 × Space3 → ℝ,
      ∀ᵐ z ∂volume, Tendsto (fun j => fastTreeFilter cut D (I (r j)) (a (r j)) z) atTop (𝓝 (g z)) := by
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
  let weight (v : Bool) : ℝ := if v then 1 else 0
  let g (z : Space3 × Space3) :=
    ∑' k : ℤ, weight (p.2 k) * D.rho ((2 : ℝ) ^ k * p.1 * rareTripleRadius (planeTriple z))
  refine ⟨r, hr, g, ?_⟩
  filter_upwards [planeTriple_ne_zero_ae, rareSplitGap_pos_ae] with z hz hgap
  let R := rareTripleRadius (planeTriple z)
  have hR : 0 < R := rareTripleRadius_pos _ (hz 0)
  obtain ⟨S, hS⟩ := fastTreeFilter_finite_shifts D hR
  have hg : g z = ∑ k ∈ S, weight (p.2 k) * D.rho ((2 : ℝ) ^ k * p.1 * R) := by
    apply tsum_eq_sum
    intro k hk
    rw [hS p.1 hp.1 k hk, mul_zero]
  have hplateau := activeDyads_eventually (fun j => (a j)⁻¹) (tendsto_inv_nhdsGT_zero.comp ha)
    (by norm_num : (0 : ℝ) < 1/4) hR D.first (rareGapFactor_eventually_one cut D z hz hgap)
  have hEq : ∀ᶠ j in atTop, fastTreeFilter cut D (I j) (a j) z =
      ∑ k ∈ S, weight (mask j k) * D.rho ((2 : ℝ) ^ k * b j * R) := by
    filter_upwards [haPos, hb, hplateau] with j hj hbj hstage
    have hrad : rareTripleRadius (planeTriple (a j • z)) = a j * R := by
      rw [rarePlane_smul, rareTripleRadius_smul hj.le]
    have harg (n : ℕ) : cutDyad D.first n * (a j * R) = (2 : ℝ) ^ e j n * b j * R := by
      calc
        cutDyad D.first n * (a j * R) = (2 : ℝ) ^ (e j n + m j) * (a j * R) := by
          have he : e j n + m j = ((n + D.first : ℕ) : ℤ) := by
            change (n : ℤ) + D.first - m j + m j = ((n + D.first : ℕ) : ℤ)
            simp
          rw [he, zpow_natCast]
          rfl
        _ = (2 : ℝ) ^ e j n * b j * R := by
          rw [zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0)]
          dsimp only [b]
          ring
    calc
      fastTreeFilter cut D (I j) (a j) z =
          ∑ n ∈ I j, D.rho (cutDyad D.first n * (a j * R)) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [rareReturn_gapShell, hrad]
        by_cases hn : D.rho (cutDyad D.first n * (a j * R)) = 0
        · rw [hn, zero_mul]
        · have hρ : D.rho (cutDyad D.first n * rareTripleRadius (planeTriple (a j • z))) ≠ 0 :=
            hrad.symm ▸ hn
          have hl : 1 / 4 < cutDyad D.first n * (a j * R) := by
            simpa only [hrad] using (gapShell_radius_bounds D n (a j • z) hρ).1
          have hfactor := hstage n (by simpa only [inv_inv] using hl) _ hj
          rw [hfactor, mul_one]
      _ = ∑ k ∈ J j, D.rho ((2 : ℝ) ^ k * b j * R) := by
        change (∑ n ∈ I j, _) = ∑ k ∈ (I j).map (e j), _
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun n _ => congrArg D.rho (harg n)
      _ = ∑ k ∈ S.filter (fun k => k ∈ J j), D.rho ((2 : ℝ) ^ k * b j * R) := by
        symm
        refine Finset.sum_subset (fun k hk => (Finset.mem_filter.mp hk).2) ?_
        intro k hk hk'
        exact hS (b j) hbj k (fun hkS => hk' (Finset.mem_filter.mpr ⟨hkS, hk⟩))
      _ = ∑ k ∈ S, weight (mask j k) * D.rho ((2 : ℝ) ^ k * b j * R) := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k ∈ J j <;> simp [weight, mask, hk]
  rw [hg]
  have hEq' : (fun j => fastTreeFilter cut D (I (r j)) (a (r j)) z) =ᶠ[atTop]
      (fun j => ∑ k ∈ S, weight (mask (r j) k) * D.rho ((2 : ℝ) ^ k * b (r j) * R)) :=
    hr.tendsto_atTop.eventually hEq
  refine Tendsto.congr' hEq'.symm (tendsto_finsetSum S fun k _ => ?_)
  have hw : Continuous weight := continuous_of_discreteTopology
  have hcoord : Continuous (fun q : ℝ × (ℤ → Bool) => weight (q.2 k)) :=
    hw.comp ((continuous_apply k).comp continuous_snd)
  have hm : Tendsto (fun j => weight (mask (r j) k)) atTop (𝓝 (weight (p.2 k))) :=
    (hcoord.tendsto p).comp hlim
  have hs : Tendsto (fun j => b (r j)) atTop (𝓝 p.1) := (continuous_fst.tendsto p).comp hlim
  exact hm.mul (((D.smooth 0).continuous.tendsto _).comp ((hs.const_mul _).mul_const _))

end QG.Scalar.Scattering
