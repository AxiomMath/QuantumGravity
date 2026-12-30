import QG.Scalar.Measurements.Stations.Variation.StationVaryArray
import QG.Scalar.Measurements.Stations.Variation.StationVaryStrong
import QG.Scalar.Measurements.Stations.Optics.StationInversePrior
import QG.Scalar.Fields.Flight.Instruments.FlightCompact

/-! Compact label controls for finite launch families. -/

noncomputable section
open Filter Set Metric MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.Boson
open scoped Topology

namespace QG.Scalar.Measurements.Stations

open QG.Canonical.Stations QG.Canonical.BH.RegularFlow

set_option autoImplicit false

open QG.Scalar.Geometry.DifferenceProof (mapSub mapValid normCongr)
open private stationVaryStrong_bound from QG.Scalar.Measurements.Stations.Variation.StationVaryStrong

set_option maxHeartbeats 1800000

private theorem stationLaunchCompact_dist {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    dist (ampLp f) (ampLp g) = normAmp (f-g) := by
  rw [dist_eq_norm, ← ampLp_sub hf hg, ampLp_norm (amplitude_sub hf hg)]

theorem stationLaunchCompact {K : Set Amp} (hK : IsCompact (ampLp '' K))
    (hv : ∀ f ∈ K, Amplitude f) (P : ℝ → Set Amp → Prop)
    (hP : ∀ T : Set Amp, IsCompact (ampLp '' T) → (∀ f ∈ T, Amplitude f) →
      ∀ᶠ L in atTop, ∀ D : Set Amp, D ⊆ T → P L D) :
    ∀ᶠ L in atTop, ∀ D : Set Amp, D.Finite →
      (∀ g ∈ D, Amplitude g ∧ ∃ f ∈ K, normAmp (g-f) ≤ L⁻¹) → P L D := by
  classical
  by_contra hUniform
  have hBad (n : ℕ) : ∃ L ≥ (n:ℝ), ∃ D : Set Amp, D.Finite ∧
      (∀ g ∈ D, Amplitude g ∧ ∃ f ∈ K, normAmp (g-f) ≤ L⁻¹) ∧ ¬ P L D := by
    by_contra h
    apply hUniform
    refine eventually_atTop.mpr ⟨(n:ℝ), fun L hL D hD hNear => ?_⟩
    by_contra hLP
    exact h ⟨L, hL, D, hD, hNear, hLP⟩
  choose L hL D hD hNear hFail using hBad
  have hTop : Tendsto L atTop atTop := tendsto_atTop_mono hL tendsto_natCast_atTop_atTop
  let T := K ∪ ⋃ n, D n
  have hInside (n : ℕ) : D n ⊆ T := (subset_iUnion D n).trans subset_union_right
  have hValid (g : Amp) (hg : g ∈ T) : Amplitude g := by
    rcases hg with hg | hg
    · exact hv g hg
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hg
      exact (hNear n g hn).1
  have hCompact : IsCompact (ampLp '' T) := by
    change IsCompact (ampLp '' (K ∪ ⋃ n, D n))
    rw [image_union, image_iUnion]
    refine isCompact_of_finite_subcover fun U hU hCover => ?_
    obtain ⟨a, ha⟩ := hK.elim_finite_subcover U hU (subset_union_left.trans hCover)
    obtain ⟨δ, hδ, hTube⟩ := hK.exists_thickening_subset_open
      (isOpen_biUnion fun i _ => hU i) ha
    obtain ⟨m, hm⟩ := eventually_atTop.mp
      ((tendsto_inv_atTop_zero.comp hTop).eventually_lt_const hδ)
    let E := ⋃ n ∈ Finset.range m, ampLp '' D n
    have hE : IsCompact E := (Finset.range m).isCompact_biUnion fun n _ =>
      ((hD n).image ampLp).isCompact
    obtain ⟨b, hb⟩ := hE.elim_finite_subcover U hU (by
      intro q hq
      obtain ⟨n, _, hn⟩ := mem_iUnion₂.mp hq
      exact hCover (Or.inr (mem_iUnion.mpr ⟨n, hn⟩)))
    refine ⟨a ∪ b, ?_⟩
    have ha' : (⋃ i ∈ a, U i) ⊆ ⋃ i ∈ a ∪ b, U i := by
      intro q hq
      obtain ⟨i, hi, hq⟩ := mem_iUnion₂.mp hq
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_left _ hi, hq⟩
    have hb' : (⋃ i ∈ b, U i) ⊆ ⋃ i ∈ a ∪ b, U i := by
      intro q hq
      obtain ⟨i, hi, hq⟩ := mem_iUnion₂.mp hq
      exact mem_iUnion₂.mpr ⟨i, Finset.mem_union_right _ hi, hq⟩
    intro q hq
    rcases hq with hq | hq
    · exact ha' (ha hq)
    · obtain ⟨n, hn⟩ := mem_iUnion.mp hq
      by_cases hmn : m ≤ n
      · obtain ⟨g, hg, rfl⟩ := hn
        obtain ⟨hgValid, f, hf, hfg⟩ := hNear n g hg
        refine ha' (hTube (mem_thickening_iff.mpr ⟨ampLp f, mem_image_of_mem ampLp hf, ?_⟩))
        exact ((stationLaunchCompact_dist hgValid (hv f hf)).trans_le hfg).trans_lt (hm n hmn)
      · exact hb' (hb (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (lt_of_not_ge hmn), hn⟩))
  obtain ⟨n, hn⟩ := (hTop.eventually (hP T hCompact hValid)).exists
  exact hFail n (hn (D n) (hInside n))


theorem stationLaunchCompact_ideal {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c} (hF : QG.Scalar.Integration.PilotBounds F e S)
    {χ : Test} {b : ℝ} {H : Harmonics} (P : Prior e χ b H)
    {N : ℕ} {A : ℝ} {ι : Type} [Fintype ι] {f : P.box → ι → Bool → Amp}
    (hf : ∀ θ i s, Amplitude (f θ i s)) (hv : StationVaryArray S P N A f) :
    ∃ K : Set Amp, IsCompact (ampLp '' K) ∧ (∀ g ∈ K, Amplitude g) ∧
      ∀ θ : P.box, ∀ t ∈ Set.Icc 0 P.time, ∀ i s, (S [(P.z θ.val,t)]).direct (f θ i s) ∈ K := by
  classical
  obtain ⟨B, hB, hSingleton⟩ := hF.singletons
  let R (θ : P.box) (t : ℝ) := S [(P.z θ.val,t)]
  let q (θ : P.box) (t : ℝ) (i : ι) (s : Bool) := (R θ t).direct (f θ i s)
  have hValid (θ : P.box) (t : ℝ) (i : ι) (s : Bool) : Amplitude (q θ t i s) :=
    mapValid (R θ t).continuous.1 (hf θ i s)
  have hBoth (θ : P.box) :
      (∀ t ∈ Icc 0 P.time, Geometry.TangentBound B (R θ t)) ∧
      (∀ i s, ContinuousOn (fun t => ampLp (q θ t i s)) (Icc 0 P.time)) := by
    obtain ⟨_, hR, hCont⟩ := hSingleton (stationPrior_regular θ)
    rw [uIcc_of_le P.future.1.le] at hR hCont
    exact ⟨fun t ht => stationVaryStrong_bound (hR t ht).1 (hR t ht).2.1,
      fun i s => hCont _ (hf θ i s)⟩
  let C := B * (|A| * (N:ℝ))
  have hC : 0 ≤ C := mul_nonneg (zero_le_one.trans hB) (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _))
  have hParam (θ φ : P.box) (t : ℝ) (ht : t ∈ Icc 0 P.time) (i : ι) (s : Bool) :
      dist (ampLp (q θ t i s)) (ampLp (q φ t i s)) ≤ C * dist θ φ := by
    let w := stationVaryReturn S (P.z θ.val) (P.z φ.val) t (f θ i s)
    let a (j : ι) (r : Bool) := if (j,r) = (i,s) then (1:ℝ) else 0
    have hSum (v : ι → Bool → Amp) : (∑ j, ∑ r, a j r • v j r) = v i s := by
      calc
        _ = ∑ p : ι × Bool, a p.1 p.2 • v p.1 p.2 := (Fintype.sum_prod_type _).symm
        _ = _ := by
          change (∑ p : ι × Bool, (if p = (i,s) then (1:ℝ) else 0) • v p.1 p.2) = _
          simp only [ite_smul, one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hSq : (∑ j, ∑ r, (a j r)^2) = 1 := by
      calc
        _ = ∑ p : ι × Bool, (a p.1 p.2)^2 := (Fintype.sum_prod_type _).symm
        _ = _ := by
          change (∑ p : ι × Bool, (if p = (i,s) then (1:ℝ) else 0)^2) = _
          simp only [ite_pow, one_pow, zero_pow (by decide : (2:ℕ) ≠ 0),
            Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hChange : normAmp (w - f φ i s) ≤ A*N*‖θ.val-φ.val‖ := by
      simpa only [hSum, hSq, Real.sqrt_one, mul_one] using hv θ φ (fun _ _ => t) (fun _ _ => ht) a
    have hw : Amplitude w := mapValid (stationVaryReturn.bounded S (P.z θ.val) (P.z φ.val) t) (hf θ i s)
    have hRound : (R φ t).direct w =ᵐ[volume] q θ t i s :=
      ((R φ t).onto (q θ t i s) (hValid θ t i s)).1
    have hEq : (R φ t).direct (w - f φ i s) =ᵐ[volume] q θ t i s - q φ t i s :=
      (mapSub (R φ t).continuous.1 hw (hf φ i s)).trans (hRound.sub EventuallyEq.rfl)
    rw [stationLaunchCompact_dist (hValid θ t i s) (hValid φ t i s),
      ← normCongr hEq, Subtype.dist_eq, dist_eq_norm]
    calc
      _ ≤ B * normAmp (w - f φ i s) := ((hBoth φ).1 t ht).2 _ (amplitude_sub hw (hf φ i s)) |>.1
      _ ≤ B * (A*N*‖θ.val-φ.val‖) := mul_le_mul_of_nonneg_left hChange (zero_le_one.trans hB)
      _ ≤ C * ‖θ.val-φ.val‖ := by
        have hCoeff : A*(N:ℝ) ≤ |A| * (N:ℝ) :=
          mul_le_mul_of_nonneg_right (le_abs_self A) (Nat.cast_nonneg _)
        calc
          _ ≤ B * ((|A| * N)*‖θ.val-φ.val‖) := mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hCoeff (norm_nonneg _)) (zero_le_one.trans hB)
          _ = _ := by dsimp only [C]; ring
  let U := Icc (0:ℝ) P.time
  have hDate (θ : P.box) (i : ι) (s : Bool) :
      Continuous (fun t : U => ampLp (q θ t.val i s)) :=
    continuousOn_iff_continuous_domRestrict.mp ((hBoth θ).2 i s)
  have hJoint (i : ι) (s : Bool) :
      Continuous (fun p : P.box × U => ampLp (q p.1 p.2.val i s)) := by
    refine continuous_iff_continuousAt.mpr fun p => Metric.continuousAt_iff.mpr ?_
    intro ε hε
    obtain ⟨δ, hδ, hδDate⟩ := Metric.continuousAt_iff.mp ((hDate p.1 i s).continuousAt (x := p.2))
      (ε/2) (half_pos hε)
    have hC₁ : 0 < C+1 := by linarith
    let r := ε/(2*(C+1))
    have hr : 0 < r := div_pos hε (by positivity)
    refine ⟨min δ r, lt_min hδ hr, ?_⟩
    intro p' hp'
    have hp₁ : dist p'.1 p.1 < r := (le_max_left _ _).trans_lt
      (hp'.trans_le (min_le_right _ _))
    have hp₂ : dist p'.2 p.2 < δ := (le_max_right _ _).trans_lt
      (hp'.trans_le (min_le_left _ _))
    have hSmall : C * dist p'.1 p.1 < ε/2 := by
      calc
        _ ≤ (C+1) * dist p'.1 p.1 := mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
        _ < (C+1) * r := mul_lt_mul_of_pos_left hp₁ hC₁
        _ = _ := by dsimp only [r]; field_simp
    have hθ := (hParam p'.1 p.1 p'.2.val p'.2.property i s).trans_lt hSmall
    have ht := hδDate (x := p'.2) hp₂
    exact (dist_triangle _ (ampLp (q p.1 p'.2.val i s)) _).trans_lt
      (by linarith only [hθ, ht])
  let K := ⋃ i : ι, ⋃ s : Bool, range (fun p : P.box × U => q p.1 p.2.val i s)
  refine ⟨K, ?_, ?_, ?_⟩
  · let : CompactSpace P.box := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
    let : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
    change IsCompact (ampLp '' (⋃ i : ι, ⋃ s : Bool, range (fun p : P.box × U => q p.1 p.2.val i s)))
    simp only [image_iUnion, ← range_comp']
    exact isCompact_iUnion fun i => isCompact_iUnion fun s => isCompact_range (hJoint i s)
  · intro g hg
    obtain ⟨i, hi⟩ := mem_iUnion.mp hg
    obtain ⟨s, ⟨p, rfl⟩⟩ := mem_iUnion.mp hi
    exact hValid _ _ _ _
  · intro θ t ht i s
    exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨s, ⟨(θ,⟨t,ht⟩),rfl⟩⟩⟩

end QG.Scalar.Measurements.Stations
