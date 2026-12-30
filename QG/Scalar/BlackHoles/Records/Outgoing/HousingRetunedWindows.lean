import QG.Scalar.BlackHoles.Records.Outgoing.HousingRetunedSeed

/-! Full-soft unshifted windows at the independently retuned prices. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical BigOperators Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven QG.Canonical.BH.Driven
open QG.Canonical.BindingRanges (scale)
open QG.Scalar.Binding (vacancyScalarSpin)
open QG.Scalar.Binding.CalibratedRowSeeds (seedSize)
open QG.Scalar.Binding.CalibratedRowPackets (frozenFillingPrice frozenFillingPrice_continuous)
open private stabilizes frequency_continuous localCoefficient from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- Scale-dependent conditions on the complete ordinary soft cutoff. -/
structure HousingRetunedSoftBounds (R ζ : ℝ) (m : ℕ) : Prop where
  lowCut : 3 * bandwidth R ≤ (scale m) ^ (-3 / 4 : ℝ)
  markerCut : 3 * bandwidth R ≤ (scale m) ^ (-1 / 2 : ℝ) - (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹
  secondCut : 3 * bandwidth R < (29 / 30 : ℝ) * (scale m) ^ (-3 / 5 : ℝ)
  count : ((seedSize m true + 2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) + 3 ≤ (scale m) ^ 5
  momentum : softEnergyBound R ζ < (scale m) ^ (1 / 16 : ℝ)
  energy : softEnergyBound R ζ ≤ scale m / 3

set_option maxHeartbeats 1000000 in
private theorem housingRetuned_packet {m : ℕ} {R ζ s t : ℝ} (hR : 0 < R) (H : HousingRetunedSeparation p m)
    (B : HousingRetunedSoftBounds R ζ m) (hs : s ∈ Icc (scale m / 2) (2 * scale m))
    (ht : t ∈ Icc (scale m / 2) (2 * scale m))
    (hround : |s - scale m| < 8 * (scale m) ^ (3 / 4 : ℝ))
    (hclose : |s - t| < (scale m) ^ (1 / 10 : ℝ))
    {V : Set ℝ} (hV : IsOpen V) (hsV : s ∈ V) :
    ∃ (v : (housingHighFock x R).E) (g : Space3 → Sector (seedSize m true)),
      v ≠ 0 ∧ HousingMarkerMargins (c := c) R ζ (scale m) g ∧
      (∀ j, j ≠ seedSize m true + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
      x.F.wave (seedSize m true + 3) (v : x.H.E) =ᵐ[volume]
        Body.sectionWave p x (scale m) false true V g := by
  let a := scale m
  let n := seedSize m true
  let K := housingRetunedMomenta p c m s t
  let z : Space3 × Shell n := (0, K)
  let e (i : Fin n) (u : Space3 × Shell n) := frequency c (u.2 i)
  let tot (u : Space3 × Shell n) := u.1 + c.length • ∑ i, u.2 i
  let F (u : Space3 × Shell n) := frozenFillingPrice p c a true K u.2
  let J (u : Space3 × Shell n) := ∑ i, if e i z ∈ Body.hardBand a then e i u else 0
  have hcenter := housingRetunedMomenta_reads p c H hs ht
  have he (i : Fin n) : Continuous (e i) :=
    (frequency_continuous c).comp ((continuous_apply i).comp continuous_snd)
  have hbands (i : Fin n) : ∀ᶠ u in 𝓝 z,
      (e i u ∈ Body.filling a ↔ e i z ∈ Body.filling a) ∧
      (e i u ∈ Body.hardBand a ↔ e i z ∈ Body.hardBand a) ∧
      a ^ (-3 / 4 : ℝ) < e i u ∧ (31 / 30) * a ^ (-3 / 5 : ℝ) < e i u := by
    have hf : e i z ∈ Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) ∨
        e i z < a ^ (-2 / 5 : ℝ) ∨ a ^ (-1 / 4 : ℝ) < e i z := by
      rcases hcenter.support i with h | h
      · exact Or.inl h.1
      · exact Or.inr (Or.inr h.2)
    have hd : e i z ∈ Ioo (a / 25) (a / 3) ∨ e i z < a / 25 ∨ a / 3 < e i z := by
      rcases hcenter.support i with h | h
      · exact Or.inr (Or.inl h.2)
      · exact Or.inl h.1
    filter_upwards [stabilizes (he i) hf, stabilizes (he i) hd,
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hcenter.aboveLow i)),
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hcenter.aboveSecond i))] with u hf' hd' hl hm
    exact ⟨hf'.1, hd'.2, hl, hm⟩
  have hagree : ∀ᶠ u in 𝓝 z,
      Body.bandSum c u.2 (Body.low a) = 0 ∧ Body.num c u.2 {h | Body.secondMarker a h} = 0 ∧
      Body.num c u.2 (Body.hardBand a) = 8 ∧ Body.bandSum c u.2 (Body.hardBand a) = J u ∧
      Body.price p c a true u.2 = F u ∧
      (∀ i, e i u ∈ Body.filling a ∨ e i u ∈ Body.hardBand a) ∧ ∀ i, a ^ (-3 / 4 : ℝ) < e i u := by
    filter_upwards [eventually_all.mpr hbands] with u h
    have hlo i : e i u ∉ Body.low a := fun h' => (h i).2.2.1.not_ge h'.2
    have hse i : e i u ∉ {h | Body.secondMarker a h} := fun h' => by
      change |e i u - a ^ (-3 / 5 : ℝ)| ≤ a ^ (-3 / 5 : ℝ) / 30 at h'
      linarith only [(abs_le.mp h').2, (h i).2.2.2]
    have hl : Body.bandSum c u.2 (Body.low a) = 0 := by simp [Body.bandSum, ← show ∀ i, e i u = frequency c (u.2 i) from fun _ => rfl, hlo]
    have hm : Body.num c u.2 {h | Body.secondMarker a h} = 0 := by simp [Body.num, ← show ∀ i, e i u = frequency c (u.2 i) from fun _ => rfl, hse]
    have hn : Body.num c u.2 (Body.hardBand a) = Body.num c K (Body.hardBand a) := by
      unfold Body.num
      congr 1
      ext i
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using (h i).2.1
    have hj : Body.bandSum c u.2 (Body.hardBand a) = J u := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change (if e i u ∈ Body.hardBand a then _ else _) = _
      rw [(h i).2.1]
    have hf : Body.price p c a true u.2 = F u := by
      have hfill : Body.bandSum c u.2 (Body.filling a) =
          ∑ i, if e i z ∈ Body.filling a then e i u else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        change (if e i u ∈ Body.filling a then _ else _) = _
        rw [(h i).1]
      simp only [Body.price, ↓reduceIte, hl, hfill, add_zero, F, frozenFillingPrice, e, z]
      rfl
    refine ⟨hl, hm, hn.trans hcenter.hardCount, hj, hf, fun i => ?_, fun i => (h i).2.2.1⟩
    rcases hcenter.support i with h' | h'
    · exact Or.inl ((h i).1.mpr (Ioo_subset_Icc_self h'.1))
    · exact Or.inr ((h i).2.1.mpr h'.1)
  have hF0 : F z = s := hagree.self_of_nhds.2.2.2.2.1.symm.trans hcenter.price
  have hJ0 : J z = t := hagree.self_of_nhds.2.2.2.1.symm.trans hcenter.hardTotal
  have htot0 : tot z = 0 := by
    change (0 : Space3) + c.length • ∑ i, K i = 0
    rw [hcenter.momentum, smul_zero, add_zero]
  have hF : Continuous F := (frozenFillingPrice_continuous p c a true K).comp continuous_snd
  have hJ : Continuous J := continuous_finsetSum _ fun i _ => by
    by_cases h : e i z ∈ Body.hardBand a <;> simp [h, he i, continuous_const]
  have htot : Continuous tot := by
    have hsum : Continuous (fun u : Space3 × Shell n => ∑ i, u.2 i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
    exact continuous_fst.add (hsum.const_smul c.length)
  have hq : ∀ᶠ u in 𝓝 z, ‖u.1‖ < a ^ (-7 / 8 : ℝ) :=
    continuous_fst.norm.continuousAt (isOpen_Iio.mem_nhds (by simpa [z] using
      (Real.rpow_pos_of_pos H.positive (-7 / 8 : ℝ))))
  have htot' : ∀ᶠ u in 𝓝 z, ‖tot u‖ + softEnergyBound R ζ < a ^ (1 / 16 : ℝ) :=
    (htot.norm.add continuous_const).continuousAt (isOpen_Iio.mem_nhds (by simpa [htot0] using B.momentum))
  have hround' : ∀ᶠ u in 𝓝 z, |F u - a| < 8 * a ^ (3 / 4 : ℝ) :=
    (hF.sub continuous_const).abs.continuousAt (isOpen_Iio.mem_nhds (by
      change |F z - a| < _
      rw [hF0]
      exact hround))
  have hclose' : ∀ᶠ u in 𝓝 z, |J u - F u| < a ^ (1 / 10 : ℝ) :=
    (hJ.sub hF).abs.continuousAt (isOpen_Iio.mem_nhds (by
      change |J z - F z| < _
      rw [hJ0, hF0, abs_sub_comm]
      exact hclose))
  have hcut : ∀ᶠ u in 𝓝 z, F u ∈ V := hF.continuousAt (hV.mem_nhds (by rwa [hF0]))
  have htests : ∀ᶠ u in 𝓝 z, (Body.row p c a false true u.1 u.2 (vacancyScalarSpin n) ∧
      Body.price p c a true u.2 ∈ V) ∧ (∀ i, a ^ (-3 / 4 : ℝ) < e i u) ∧
      Body.bandSum c u.2 (Body.low a) = 0 ∧ ‖tot u‖ + softEnergyBound R ζ < a ^ (1 / 16 : ℝ) := by
    filter_upwards [hagree, hq, htot', hround', hclose', hcut] with u he₀ hq₀ htot₀ hround₀ hclose₀ hcut₀
    rcases he₀ with ⟨hl, hm, hn, hj, hf, hbands₀, hhigh⟩
    refine ⟨⟨?_, hf ▸ hcut₀⟩, hhigh, hl, htot₀⟩
    have hcnt : (n : ℝ) + 3 ≤ a ^ 5 := by
      have hh : (n : ℝ) ≤ ((n + 2 * ⌈loan ζ R⌉₊ : ℕ) : ℝ) := Nat.cast_le.mpr (Nat.le_add_right _ _)
      linarith only [hh, B.count]
    have htotal : ‖tot u‖ ≤ a ^ (1 / 16 : ℝ) := by
      linarith only [htot₀, softEnergyBound_nonneg R ζ hR]
    unfold Body.row
    simp only [Bool.false_eq_true, ↓reduceIte, hl, hm, hn, hj, hf, sub_zero,
      true_or, false_and, or_false, true_and]
    refine ⟨hq₀.le, hcnt, htotal, hround₀.le, ?_, (div_nonneg H.positive.le (by norm_num)), hclose₀.le⟩
    intro i
    rcases hbands₀ i with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, h⟩)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.mp htests
  obtain ⟨v, hv, hz, hw⟩ := exists_housingHighPacket_of_residual_ball (x := x) R H.positive hρ B.markerCut
    (fun u hu i => B.lowCut.trans_lt ((hball u hu).2.1 i)) (fun u hu => (hball u hu).1)
  refine ⟨v, _, hv, ⟨?_, B.count, ?_, ?_⟩, hz, hw⟩
  · intro f hf
    refine ⟨⟨hf.1, hf.2.trans B.lowCut⟩, ?_, ?_, ?_⟩
    · intro h
      exact (hf.2.trans_lt (B.lowCut.trans_lt H.aboveLow)).not_ge h.1
    · intro h
      have hb : (3 * bandwidth R) < a / 25 := B.lowCut.trans_lt (H.aboveLow.trans
        ((H.filling s hs).1.trans ((H.filling s hs).2.trans H.fillingHard)))
      exact (hf.2.trans_lt hb).not_ge h.1.le
    · intro h
      have hh := (abs_le.mp h).1
      linarith only [hf.2, B.secondCut, hh]
  · intro q k σ hn
    have hmem : (q, k) ∈ Metric.ball z ρ := by
      by_contra h
      rw [localCoefficient, ite_eq_right (fun h' => h h'.1)] at hn
      exact hn rfl
    exact (hball _ hmem).2.2.2.le
  · intro q k σ hn
    have hmem : (q, k) ∈ Metric.ball z ρ := by
      by_contra h
      rw [localCoefficient, ite_eq_right (fun h' => h h'.1)] at hn
      exact hn rfl
    change Body.bandSum c k (Body.low a) + softEnergyBound R ζ ≤ a / 3
    rw [(hball _ hmem).2.2.1, zero_add]
    exact B.energy

/-- Retuning covers every nonempty open window contained in the explicit
hard-price tolerance about the nominal centre at the nearest fourth power. -/
theorem housingRetunedMarginWindow {m : ℕ} {R ζ t : ℝ} (hR : 0 < R)
    (hm : 1024 ≤ m) (H : HousingRetunedSeparation p m) (B : HousingRetunedSoftBounds R ζ m)
    (ht : |t - scale m| ≤ 5 * (scale m) ^ (3 / 4 : ℝ)) :
    HousingMarginWindow (x := x) (p := p) R ζ m (Metric.ball t ((scale m) ^ (1 / 10 : ℝ))) := by
  refine ⟨fun V hV hne hsub => ?_⟩
  obtain ⟨s, hs⟩ := hne
  have hst : |s - t| < (scale m) ^ (1 / 10 : ℝ) := by simpa only [Metric.mem_ball, Real.dist_eq] using hsub hs
  have ha : 1 ≤ scale m := by
    unfold scale
    exact one_le_pow₀ (by exact_mod_cast (show 1 ≤ m by omega))
  obtain ⟨habs, hs', ht'⟩ := housingNearestScale_retuned_bounds hm ht
    (hst.trans_le (Real.rpow_le_rpow_of_exponent_le ha (by norm_num)))
  exact housingRetuned_packet hR H B hs' ht' habs hst hV hs

end QG.Scalar.Records
