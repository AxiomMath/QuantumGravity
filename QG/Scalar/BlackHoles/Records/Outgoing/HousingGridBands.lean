import QG.Scalar.BlackHoles.Records.Outgoing.HousingMarkerProduct
import Mathlib.Order.Interval.Set.Infinite

/-! Simultaneous unshifted body columns in the prescribed retained price windows. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Boson QG.Canonical.BH.Driven
open QG.Scalar.Binding CalibratedRowSeeds
open QG.Canonical.BindingRanges (scale rowSpan)
open private rowSpan_disjoint_prices sectionWave_smul from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

private theorem distinct_window_points {ι : Type*} (T : Finset ι) (U : ι → Set ℝ)
    (hU : ∀ i, (U i).Infinite) :
    ∃ y : ι → ℝ, Set.InjOn y (↑T : Set ι) ∧ ∀ i ∈ T, y i ∈ U i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp, by simp⟩
  | @insert i T hi ih =>
    obtain ⟨y, hy, hmem⟩ := ih
    obtain ⟨a, ha, hnew⟩ := ((hU i).sdiff (T.finite_toSet.image y)).nonempty
    refine ⟨Function.update y i a, ?_, ?_⟩
    · intro j hj k hk he
      by_cases hji : j = i
      · subst j
        by_cases hki : k = i
        · exact hki.symm
        · have hk' := (Finset.mem_insert.mp hk).resolve_left hki
          rw [Function.update_self, Function.update_of_ne hki] at he
          exact (hnew ⟨k, hk', he.symm⟩).elim
      · have hj' := (Finset.mem_insert.mp hj).resolve_left hji
        by_cases hki : k = i
        · subst k
          rw [Function.update_of_ne hji, Function.update_self] at he
          exact (hnew ⟨j, hj', he⟩).elim
        · have hk' := (Finset.mem_insert.mp hk).resolve_left hki
          rw [Function.update_of_ne hji, Function.update_of_ne hki] at he
          exact hy hj' hk' he
    · intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · simpa only [Function.update_self] using ha
      · have hji : j ≠ i := fun h => hi (h ▸ hj)
        rw [Function.update_of_ne hji]
        exact hmem j hj

private theorem disjoint_window_intervals {ι : Type*} [Fintype ι] (U : ι → Set ℝ)
    (hU : ∀ i, IsOpen (U i)) (hne : ∀ i, (U i).Nonempty) :
    ∃ lo hi : ι → ℝ, (∀ i, lo i < hi i ∧ Icc (lo i) (hi i) ⊆ U i) ∧
      Pairwise (fun i j => Disjoint (Icc (lo i) (hi i)) (Icc (lo j) (hi j))) := by
  have hinter (i : ι) : (U i).Infinite := by
    obtain ⟨z, hz⟩ := hne i
    obtain ⟨a, b, hab, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp ((hU i).mem_nhds hz)
    exact (Set.Ioo_infinite (hab.1.trans hab.2)).mono hsub
  obtain ⟨y, hy, hmem⟩ := distinct_window_points Finset.univ U hinter
  have hy' : Function.Injective y := fun _ _ h => hy (by simp) (by simp) h
  obtain ⟨V, hV, hd⟩ := (Set.finite_range y).t2_separation
  have hb (i : ι) : ∃ a b, a < b ∧ Icc a b ⊆ U i ∩ V (y i) := by
    obtain ⟨a, b, h, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
      (((hU i).inter (hV (y i)).2).mem_nhds ⟨hmem i (Finset.mem_univ i), (hV (y i)).1⟩)
    refine ⟨(a + y i) / 2, (b + y i) / 2, by linarith [h.1, h.2], ?_⟩
    intro z hz
    exact hsub ⟨by linarith [hz.1, h.1], by linarith [hz.2, h.2]⟩
  choose lo hi hab hsub using hb
  refine ⟨lo, hi, fun i => ⟨hab i, fun _ h => (hsub i h).1⟩, ?_⟩
  intro i j hij
  exact (hd (mem_range_self i) (mem_range_self j) (hy'.ne hij)).mono
    (fun _ h => (hsub i h).2) (fun _ h => (hsub j h).2)

/-- Every smaller open cut in the local window supplies a high body carrying
sufficient margins for the complete soft factor. -/
structure HousingMarginWindow (R ζ : ℝ) (m : ℕ) (U : Set ℝ) : Prop where
  packet : ∀ V : Set ℝ, IsOpen V → V.Nonempty → V ⊆ U →
    ∃ (v : (housingHighFock x R).E) (g : Space3 → Sector (seedSize m true)),
      v ≠ 0 ∧ HousingMarkerMargins (c := c) R ζ (scale m) g ∧
      (∀ k, k ≠ seedSize m true + 3 → x.F.wave k (v : x.H.E) =ᵐ[volume] 0) ∧
      x.F.wave (seedSize m true + 3) (v : x.H.E) =ᵐ[volume]
        Body.sectionWave p x (scale m) false true V g

private theorem housing_seedOccupation_injective : Function.Injective (fun m => seedSize m true + 3) := by
  apply StrictMono.injective
  intro m n hmn
  have hp : m ^ 8 < n ^ 8 := Nat.pow_lt_pow_left hmn (by decide : 8 ≠ 0)
  change (m ^ 8 + 4) * 2 + 3 < (n ^ 8 + 4) * 2 + 3
  omega

/-- One body register with a separate spectral interval and hard-row identity
for every literal retained digit. -/
structure HousingGridFamily (x : Realized c) (p : Body.Calibration b)
    {d : Mesh} {R : ℝ} {s₀ : ℕ} (first : ℕ)
    (m : LevelIndex d R s₀ → ℕ) (U : LevelIndex d R s₀ → Set ℝ) where
  lo : LevelIndex d R s₀ → ℝ
  hi : LevelIndex d R s₀ → ℝ
  column : LevelIndex d R s₀ → (housingHighFock x R).E
  coeff : ∀ r : LevelIndex d R s₀, Space3 → Sector (seedSize (m r) true)
  orthonormal : Orthonormal ℂ column
  disjoint : Pairwise (fun r t => Disjoint (Icc (lo r) (hi r)) (Icc (lo t) (hi t)))
  window : ∀ r : LevelIndex d R s₀, lo r < hi r ∧ Icc (lo r) (hi r) ⊆ U r
  zero : ∀ (r : LevelIndex d R s₀) k, k ≠ seedSize (m r) true + 3 →
    x.F.wave k (column r : x.H.E) =ᵐ[volume] 0
  wave : ∀ r : LevelIndex d R s₀, x.F.wave (seedSize (m r) true + 3) (column r : x.H.E) =ᵐ[volume]
    Body.sectionWave (n := seedSize (m r) true) p x (scale (m r)) false true (Ioo (lo r) (hi r)) (coeff r)
  hard : ∀ (r : LevelIndex d R s₀) (w : (housingSoftSpace x R d.ζ).E),
    (housingFrequencySplit x R).pair (column r) (housingCutToLowFock x R d.ζ w) ∈ hardRow p x first
  row : ∀ (r : LevelIndex d R s₀) (w : (housingSoftSpace x R d.ζ).E),
    (housingFrequencySplit x R).pair (column r) (housingCutToLowFock x R d.ζ w) ∈
      rowSpan x p (m r) false Set.univ

set_option maxHeartbeats 800000 in
/-- Even when the prescribed open price windows overlap, the literal retained
register has one orthonormal high body family and simultaneous hard-row closure. -/
theorem exists_housingGridBands {d : Mesh} {R : ℝ} {s₀ first : ℕ} (hR : 0 < R)
    (m : LevelIndex d R s₀ → ℕ) (U : LevelIndex d R s₀ → Set ℝ)
    (hfloor : ∀ r, first ≤ m r) (hscale : ∀ r, 1024 ≤ m r)
    (hU : ∀ r, IsOpen (U r)) (hne : ∀ r, (U r).Nonempty)
    (hpacket : ∀ r, HousingMarginWindow (x := x) (p := p) R d.ζ (m r) (U r)) :
    Nonempty (HousingGridFamily x p first m U) := by
  obtain ⟨lo, hi, hwin, hdisj⟩ := disjoint_window_intervals U hU hne
  let O r := Ioo (lo r) (hi r)
  have hc r := (hpacket r).packet (O r) isOpen_Ioo (nonempty_Ioo.mpr (hwin r).1)
    (Ioo_subset_Icc_self.trans (hwin r).2)
  choose z g hz hm hzero hwave using hc
  let α r : ℂ := (‖z r‖⁻¹ : ℝ)
  let v r := α r • z r
  let g₁ (r : LevelIndex d R s₀) (q : Space3) (k : Shell (seedSize (m r) true))
      (σ : Spins (seedSize (m r) true)) := α r * g r q k σ
  have hv₀ r k (hk : k ≠ seedSize (m r) true + 3) :
      x.F.wave k (v r : x.H.E) =ᵐ[volume] 0 := by
    filter_upwards [(housingSectors x).wave_smul k (α r) (z r : x.H.E), hzero r k hk] with y h₁ h₂
    change x.F.wave k ((α r) • (z r : x.H.E)) y = α r • x.F.wave k (z r : x.H.E) y at h₁
    change x.F.wave k ((α r) • (z r : x.H.E)) y = 0
    rw [h₁, h₂, Pi.zero_apply, smul_zero]
  have hv r : x.F.wave (seedSize (m r) true + 3) (v r : x.H.E) =ᵐ[volume]
      Body.sectionWave p x (scale (m r)) false true (O r) (g₁ r) := by
    rw [show g₁ r = (fun q k σ => α r * g r q k σ) from rfl, sectionWave_smul]
    filter_upwards [(housingSectors x).wave_smul (seedSize (m r) true + 3) (α r) (z r : x.H.E),
      hwave r] with k h₁ h₂
    change x.F.wave _ ((α r) • (z r : x.H.E)) k = α r • x.F.wave _ (z r : x.H.E) k at h₁
    change x.F.wave _ ((α r) • (z r : x.H.E)) k = _
    rw [h₁, h₂]
    rfl
  have hmargin r : HousingMarkerMargins (c := c) R d.ζ (scale (m r)) (g₁ r) :=
    ⟨(hm r).bands, (hm r).count,
      fun q k σ hn => (hm r).momentum q k σ (fun h => hn (by simp [g₁, h])),
      fun q k σ hn => (hm r).lowEnergy q k σ (fun h => hn (by simp [g₁, h]))⟩
  have hrow r : (v r : x.H.E) ∈ rowSpan x p (m r) false (O r) :=
    subset_closure (Submodule.subset_span ⟨seedSize (m r) true, g₁ r, true, hv₀ r, hv r⟩)
  have hrow' r w := housingFrequencySplit_mem_hardRow_and_rowSpan_of_margins
    (hfloor r) hR (v r) w (O r) (g₁ r) (hv₀ r) (hv r) (hmargin r)
  refine ⟨⟨lo, hi, v, g₁, ⟨?_, ?_⟩, hdisj, hwin, hv₀, hv,
    fun r w => (hrow' r w).1, fun r w => (hrow' r w).2⟩⟩
  · intro r
    simp only [v, norm_smul, α, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hz r))
  · intro r t hrt
    change ⟪(v r : x.H.E), (v t : x.H.E)⟫_ℂ = 0
    by_cases h : m r = m t
    · have hr := hrow r
      rw [h] at hr
      exact rowSpan_disjoint_prices p c x (hscale t) false isOpen_Ioo.measurableSet isOpen_Ioo.measurableSet
        ((hdisj hrt).mono Ioo_subset_Icc_self Ioo_subset_Icc_self) hr (hrow t)
    · have hne : seedSize (m t) true + 3 ≠ seedSize (m r) true + 3 :=
        housing_seedOccupation_injective.ne (Ne.symm h)
      rw [vacancyFock_pairing x.F (hv₀ r _ hne) (EventuallyEq.refl _ _) (hv₀ t)]
      simp [sectorInner]

/-- A nonzero sector of a retained column has exactly `N - a` soft slots,
where `a` is that digit's fixed body occupation. -/
theorem HousingGridFamily.occupation {d : Mesh} {R : ℝ} {s₀ first : ℕ}
    {m : LevelIndex d R s₀ → ℕ} {U : LevelIndex d R s₀ → Set ℝ}
    (G : HousingGridFamily x p first m U) (r : LevelIndex d R s₀)
    (w : (housingSoftSpace x R d.ζ).E) (N : ℕ) :
    let a := seedSize (m r) true + 3
    ∀ᵐ k : Shell N ∂volume,
      (N < a ∨ a + 2 * ⌈loan d.ζ R⌉₊ < N ∨ housingLowOccupation (c := c) R k ≠ N - a) →
      x.F.wave N ((housingFrequencySplit x R).pair (G.column r) (housingCutToLowFock x R d.ζ w)) k = 0 :=
  housingFrequencySplit_occupation_support x R d.ζ (G.column r) w (G.zero r) N

/-- Select the entire retained register inside the prescribed bias below each
raised grid value, provided each such window meets its calibrated neighborhood. -/
theorem exists_housingGridBands_in_bias {d : Mesh} {R : ℝ} {s₀ first : ℕ} (hR : 0 < R)
    (m : LevelIndex d R s₀ → ℕ) (near far : Fin (s₀ + 1) → ℝ)
    (η : LevelIndex d R s₀ → ℝ) (hfloor : ∀ r, first ≤ m r) (hscale : ∀ r, 1024 ≤ m r)
    (hcal : ∀ r, HousingMarginWindow (x := x) (p := p) R d.ζ (m r) (Metric.ball (scale (m r)) (η r)))
    (hinter : ∀ r : LevelIndex d R s₀, ((Ioo (raised d R r.1.val - far r.1) (raised d R r.1.val - near r.1)) ∩
      Metric.ball (scale (m r)) (η r)).Nonempty) :
    Nonempty (HousingGridFamily x p first m
      (fun r => Ioo (raised d R r.1.val - far r.1) (raised d R r.1.val - near r.1))) := by
  let U (r : LevelIndex d R s₀) := Ioo (raised d R r.1.val - far r.1) (raised d R r.1.val - near r.1)
  let B (r : LevelIndex d R s₀) := Metric.ball (scale (m r)) (η r)
  obtain ⟨G⟩ := exists_housingGridBands hR m (fun r => U r ∩ B r) hfloor hscale
    (fun _ => isOpen_Ioo.inter Metric.isOpen_ball) hinter
    (fun r => ⟨fun V hV hn hsub => (hcal r).packet V hV hn (hsub.trans inter_subset_right)⟩)
  exact ⟨{ G with window := fun r => ⟨(G.window r).1, (G.window r).2.trans inter_subset_left⟩ }⟩

end QG.Scalar.Records
