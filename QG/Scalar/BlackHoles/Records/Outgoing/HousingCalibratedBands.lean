import QG.Scalar.BlackHoles.Records.Outgoing.HousingBodyBands

/-! Ordinary calibrated price windows inside the canonical high Fock space. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical BigOperators InnerProductSpace Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH.Driven
open ScalarModel.BH.Driven (bandwidth)
open QG.Scalar.Binding CalibratedRowSeeds CalibratedRowPackets
open QG.Canonical.BindingRanges (scale rowSpan)
open private frozenFillingPrice_smul rowSpan_disjoint_prices disjoint_open_bins sectionWave_smul
  from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowMultiplicity
open private localCoefficient from QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowPackets
open private housingSectors from QG.Scalar.BlackHoles.Records.Outgoing.HousingFrequencySplit

variable {c : Constants} {x : Realized c} {b : Radius} {p : Body.Calibration b}

/-- The local calibrated packet preserves any residual support condition
valid in a neighborhood of the calibrated seed. -/
theorem exists_housingHighPacket_priceWindow_with (R : ℝ) {m : ℕ} (ha : 0 < scale m)
    (hs : Reads p c m true)
    (hr : 3 * bandwidth R ≤ (scale m) ^ (-3 / 4 : ℝ))
    (hm : 3 * bandwidth R ≤ (scale m) ^ (-1 / 2 : ℝ) - (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹)
    (P : Space3 × Shell (seedSize m true) → Prop)
    (hP : ∀ᶠ z in 𝓝 (0, seedMomenta p c m true), P z) :
    ∃ η > 0, ∀ s ∈ Metric.ball (scale m) η, ∀ U : Set ℝ, IsOpen U → s ∈ U →
      ∃ (v : (housingHighFock x R).E) (g : Space3 → Sector (seedSize m true)), v ≠ 0 ∧
        (∀ q k σ, g q k σ ≠ 0 → P (q, k)) ∧
        (∀ j, j ≠ seedSize m true + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
        x.F.wave (seedSize m true + 3) (v : x.H.E) =ᵐ[volume]
          Body.sectionWave p x (scale m) false true U g := by
  let a := scale m
  let k := seedMomenta p c m true
  let price := frozenFillingPrice p c a true k
  let dilation (s : ℝ) := (s / a) ^ (8 / 3 : ℝ)
  let centre (s : ℝ) : Space3 × Shell (seedSize m true) := (0, dilation s • k)
  have hstable := seed_stable_price p c (copy := false) ha hs (fun _ => rfl)
  have hhigh : ∀ᶠ z : Space3 × Shell (seedSize m true) in 𝓝 (0, k),
      ∀ i, 3 * bandwidth R < frequency c (z.2 i) := by
    apply Filter.eventually_all.mpr
    intro i
    have hc : Continuous (fun z : Space3 × Shell (seedSize m true) => frequency c (z.2 i)) :=
      continuous_const.mul ((continuous_apply i).comp continuous_snd).norm
    exact hc.continuousAt (isOpen_Ioi.mem_nhds (hr.trans_lt (hs.aboveLow i)))
  have hprice0 : price k = a := hstable.self_of_nhds.2.symm.trans hs.price
  have hcentre0 : centre a = (0, k) := by
    have hne : a ≠ 0 := ha.ne'
    simp [centre, dilation, hne]
  have hcentre : Continuous centre := by
    have hd : Continuous dilation :=
      (continuous_id.div_const a).rpow_const (fun _ => Or.inr (by norm_num))
    exact continuous_const.prodMk (hd.smul continuous_const)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hstable.and (hhigh.and hP))
  have hnear : ∀ᶠ s in 𝓝 a, centre s ∈ Metric.ball (0, k) ε ∧ 0 < s := by
    have hb : centre a ∈ Metric.ball (0, k) ε := hcentre0 ▸ Metric.mem_ball_self hε
    have hh : ∀ᶠ s in 𝓝 a, centre s ∈ Metric.ball (0, k) ε :=
      hcentre.continuousAt (Metric.isOpen_ball.mem_nhds hb)
    exact hh.and (isOpen_Ioi.mem_nhds ha)
  obtain ⟨η, hη, hwindow⟩ := Metric.eventually_nhds_iff_ball.mp hnear
  refine ⟨η, hη, fun s hsd U hU hsU => ?_⟩
  obtain ⟨hsnear, hspos⟩ := hwindow s hsd
  have hs0 := div_nonneg hspos.le ha.le
  have hprice : price (centre s).2 = s := by
    change frozenFillingPrice p c a true k (dilation s • k) = s
    rw [frozenFillingPrice_smul p c ha.le (Real.rpow_nonneg hs0 _)]
    change dilation s ^ (3 / 8 : ℝ) * price k = s
    rw [hprice0, ← Real.rpow_mul hs0, show (8 / 3 * (3 / 8) : ℝ) = 1 by norm_num,
      Real.rpow_one, div_mul_cancel₀ _ ha.ne']
  have hcont : Continuous (price ∘ Prod.snd : Space3 × Shell (seedSize m true) → ℝ) :=
    (frozenFillingPrice_continuous p c a true k).comp continuous_snd
  have hpriceU : price (centre s).2 ∈ U := by rwa [hprice]
  have hu : ∀ᶠ z in 𝓝 (centre s), price z.2 ∈ U := hcont.continuousAt (hU.mem_nhds hpriceU)
  have hmem := hu.and (Metric.isOpen_ball.mem_nhds hsnear)
  obtain ⟨ρ, hρ, htests⟩ := Metric.eventually_nhds_iff_ball.mp hmem
  obtain ⟨v, hv, hz, hw⟩ := exists_housingHighPacket_of_residual_ball (x := x) R ha hρ hm
    (fun z hz => (hball z (htests z hz).2).2.1) (fun z hz => by
      obtain ⟨⟨hrow, he⟩, _⟩ := hball z (htests z hz).2
      refine ⟨hrow, ?_⟩
      rw [he]
      exact (htests z hz).1)
  refine ⟨v, _, hv, ?_, hz, hw⟩
  intro q k σ hn
  have hb : (q, k) ∈ Metric.ball (centre s) ρ := by
    by_contra h
    rw [localCoefficient, ite_eq_right (fun ht => h ht.1)] at hn
    exact hn rfl
  exact (hball (q, k) (htests (q, k) hb).2).2.2

/-- Around one calibrated unshifted hard scale, the ordinary price packets
can all be constructed in the same strict high frequency factor. -/
theorem exists_housingHighPacket_priceWindow (R : ℝ) {m : ℕ} (ha : 0 < scale m)
    (hs : Reads p c m true)
    (hr : 3 * bandwidth R ≤ (scale m) ^ (-3 / 4 : ℝ))
    (hm : 3 * bandwidth R ≤ (scale m) ^ (-1 / 2 : ℝ) - (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹) :
    ∃ η > 0, ∀ s ∈ Metric.ball (scale m) η, ∀ U : Set ℝ, IsOpen U → s ∈ U →
      ∃ (v : (housingHighFock x R).E) (g : Space3 → Sector (seedSize m true)), v ≠ 0 ∧
        (∀ j, j ≠ seedSize m true + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
        x.F.wave (seedSize m true + 3) (v : x.H.E) =ᵐ[volume]
          Body.sectionWave p x (scale m) false true U g := by
  obtain ⟨η, hη, h⟩ := exists_housingHighPacket_priceWindow_with (x := x) R ha hs hr hm
    (fun _ => True) (Eventually.of_forall fun _ => trivial)
  refine ⟨η, hη, fun s hs U hU hmem => ?_⟩
  obtain ⟨v, g, hv, -, hzero, hwave⟩ := h s hs U hU hmem
  exact ⟨v, g, hv, hzero, hwave⟩

/-- Any finite rank within the common window admits exact, high-frequency
orthonormal marker columns with disjoint ordinary price cuts. -/
theorem exists_housingHighOrthonormal_priceWindow (R : ℝ) {m : ℕ} (hm₀ : 1024 ≤ m)
    (ha : 0 < scale m) (hs : Reads p c m true)
    (hr : 3 * bandwidth R ≤ (scale m) ^ (-3 / 4 : ℝ))
    (hm : 3 * bandwidth R ≤ (scale m) ^ (-1 / 2 : ℝ) - (20 * (scale m) ^ (3 / 4 : ℝ))⁻¹) :
    ∃ η > 0, ∀ U : Set ℝ, IsOpen U → U.Nonempty → U ⊆ Metric.ball (scale m) η → ∀ N : ℕ,
      ∃ (V : Fin N → Set ℝ) (v : Fin N → (housingHighFock x R).E)
        (g : Fin N → Space3 → Sector (seedSize m true)),
        Pairwise (fun i j => Disjoint (V i) (V j)) ∧ Orthonormal ℂ v ∧
        ∀ i, IsOpen (V i) ∧ (V i).Nonempty ∧ V i ⊆ U ∧
          (∀ j, j ≠ seedSize m true + 3 → x.F.wave j (v i : x.H.E) =ᵐ[volume] 0) ∧
          x.F.wave (seedSize m true + 3) (v i : x.H.E) =ᵐ[volume]
            Body.sectionWave p x (scale m) false true (V i) (g i) := by
  obtain ⟨η, hη, hpacket⟩ := exists_housingHighPacket_priceWindow (x := x) R ha hs hr hm
  refine ⟨η, hη, fun U hU hne hwin N => ?_⟩
  obtain ⟨V, hV, hd⟩ := disjoint_open_bins hU hne N
  have hex (i : Fin N) : ∃ (v : (housingHighFock x R).E) (g : Space3 → Sector (seedSize m true)),
      v ≠ 0 ∧ (∀ j, j ≠ seedSize m true + 3 → x.F.wave j (v : x.H.E) =ᵐ[volume] 0) ∧
      x.F.wave (seedSize m true + 3) (v : x.H.E) =ᵐ[volume]
        Body.sectionWave p x (scale m) false true (V i) g := by
    obtain ⟨s, hsi⟩ := (hV i).2.1
    exact hpacket s (hwin ((hV i).2.2 hsi)) (V i) (hV i).1 hsi
  choose w g hn hz hw using hex
  let α (i : Fin N) : ℂ := (‖w i‖⁻¹ : ℝ)
  let v (i : Fin N) := α i • w i
  let g₁ (i : Fin N) (q : Space3) (k : Shell (seedSize m true)) (σ : Spins (seedSize m true)) :=
    α i * g i q k σ
  have hwave (i : Fin N) : x.F.wave (seedSize m true + 3) (v i : x.H.E) =ᵐ[volume]
      Body.sectionWave p x (scale m) false true (V i) (g₁ i) := by
    rw [show g₁ i = (fun q k σ => α i * g i q k σ) from rfl, sectionWave_smul]
    filter_upwards [(housingSectors x).wave_smul (seedSize m true + 3) (α i) (w i : x.H.E),
      hw i] with k hk hkw
    change x.F.wave _ ((α i) • (w i : x.H.E)) k = α i • x.F.wave _ (w i : x.H.E) k at hk
    change x.F.wave _ ((α i) • (w i : x.H.E)) k = _
    rw [hk, hkw]
    rfl
  have hzero (i : Fin N) (j : ℕ) (hj : j ≠ seedSize m true + 3) :
      x.F.wave j (v i : x.H.E) =ᵐ[volume] 0 := by
    filter_upwards [(housingSectors x).wave_smul j (α i) (w i : x.H.E), hz i j hj]
      with k hk hkw
    change x.F.wave j ((α i) • (w i : x.H.E)) k = α i • x.F.wave j (w i : x.H.E) k at hk
    change x.F.wave j ((α i) • (w i : x.H.E)) k = 0
    rw [hk, hkw, Pi.zero_apply, smul_zero]
  have hvrow (i : Fin N) : (v i : x.H.E) ∈ rowSpan x p m false (V i) :=
    subset_closure (Submodule.subset_span ⟨seedSize m true, g₁ i, true, hzero i, hwave i⟩)
  refine ⟨V, v, g₁, hd, ⟨?_, ?_⟩, fun i => ⟨(hV i).1, (hV i).2.1, (hV i).2.2, hzero i, hwave i⟩⟩
  · intro i
    simp only [v, norm_smul, α, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _))]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hn i))
  · intro i j hij
    exact rowSpan_disjoint_prices p c x hm₀ false (hV i).1.measurableSet (hV j).1.measurableSet
      (hd hij) (hvrow i) (hvrow j)

end QG.Scalar.Records
