import QG.Scalar.BlackHoles.Binding.PrivateRegisters.CalibratedRowSeeds
import QG.Scalar.BlackHoles.Binding.Vacancies.VacancyCoarea

/-! Ordinary scalar Fock packets in each calibrated section range. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical BigOperators Topology ENNReal InnerProductSpace
open QG.ScalarModel QG.ScalarModel.BH
open QG.Canonical.BindingRanges (scale rowSpan)

namespace QG.Scalar.Binding.CalibratedRowPackets

open QG.Scalar.Binding.CalibratedRowSeeds

variable {r : Radius} (p : Body.Calibration r) (c : Constants)

private def markerCentre (a : ℝ) (copy : Bool) : ℝ :=
  a ^ (-1 / 2 : ℝ) + if copy then a ^ (-3 / 4 : ℝ) / 2 else 0

private theorem markerCentre_pos {a : ℝ} (ha : 0 < a) (copy : Bool) :
    0 < markerCentre a copy := by
  cases copy with
  | false => simpa only [markerCentre, Bool.false_eq_true, ↓reduceIte, add_zero] using
      Real.rpow_pos_of_pos ha (-1 / 2 : ℝ)
  | true => exact add_pos (Real.rpow_pos_of_pos ha _) (half_pos (Real.rpow_pos_of_pos ha _))

private def triangle : Fin 3 → Space3 :=
  ![WithLp.toLp 2 ![1, 0, 0],
    WithLp.toLp 2 ![-1 / 2, Real.sqrt 3 / 2, 0],
    WithLp.toLp 2 ![-1 / 2, -(Real.sqrt 3 / 2), 0]]

private theorem triangle_sum : ∑ i, triangle i = 0 := by
  ext j
  fin_cases j <;> norm_num [triangle, Fin.sum_univ_three]

private theorem triangle_norm (i : Fin 3) : ‖triangle i‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  have hsq : Real.sqrt 3 ^ 2 = (3 : ℝ) := Real.sq_sqrt (by norm_num)
  fin_cases i <;> simp [triangle] <;> nlinarith only [hsq]

/-- The equilateral marker triple, with the exact physical frequency of each
leg at the centre of the signed-copy marker bump. -/
def markerTriangle (a : ℝ) (copy : Bool) : Fin 3 → Space3 :=
  fun i => (markerCentre a copy / c.length) • triangle i

theorem markerTriangle_sum (a : ℝ) (copy : Bool) : ∑ i, markerTriangle c a copy i = 0 := by
  simp [markerTriangle, ← Finset.smul_sum, triangle_sum]

private theorem markerTriangle_frequency {a : ℝ} (ha : 0 < a) (copy : Bool) (i : Fin 3) :
    frequency c (markerTriangle c a copy i) = markerCentre a copy := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  rw [frequency, markerTriangle, norm_smul, triangle_norm, mul_one,
    Real.norm_of_nonneg (div_nonneg (markerCentre_pos ha copy).le hc.le),
    mul_div_cancel₀ _ hc.ne']

private theorem markerTriangle_arg {a : ℝ} (ha : 0 < a) (copy : Bool) (i : Fin 3) :
    |20 * a ^ (3 / 4 : ℝ) *
      (frequency c (markerTriangle c a copy i) - a ^ (-1 / 2 : ℝ) -
        if copy then a ^ (-3 / 4 : ℝ) / 2 else 0)| < 1 := by
  rw [markerTriangle_frequency c ha]
  simp [markerCentre]

private theorem frequency_continuous : Continuous (frequency c) :=
  continuous_const.mul continuous_norm

private theorem stabilizes {Z : Type*} [TopologicalSpace Z] {z : Z} {u : Z → ℝ}
    (h : Continuous u) {l t : ℝ}
    (hpos : u z ∈ Set.Ioo l t ∨ u z < l ∨ t < u z) :
    ∀ᶠ x in 𝓝 z, (u x ∈ Set.Icc l t ↔ u z ∈ Set.Icc l t) ∧
      (u x ∈ Set.Ioo l t ↔ u z ∈ Set.Ioo l t) := by
  rcases hpos with hi | hi | hi
  · filter_upwards [h.continuousAt (isOpen_Ioo.mem_nhds hi)] with x hx
    exact ⟨iff_of_true (Set.Ioo_subset_Icc_self hx) (Set.Ioo_subset_Icc_self hi), iff_of_true hx hi⟩
  · filter_upwards [h.continuousAt (isOpen_Iio.mem_nhds hi)] with x hx
    have hn (y : ℝ) (hy : y < l) : y ∉ Set.Icc l t := fun hy' => hy.not_ge hy'.1
    exact ⟨iff_of_false (hn _ hx) (hn _ hi),
      iff_of_false (fun hx' => hn _ hx (Set.Ioo_subset_Icc_self hx'))
        (fun hi' => hn _ hi (Set.Ioo_subset_Icc_self hi'))⟩
  · filter_upwards [h.continuousAt (isOpen_Ioi.mem_nhds hi)] with x hx
    have hn (y : ℝ) (hy : t < y) : y ∉ Set.Icc l t := fun hy' => hy.not_ge hy'.2
    exact ⟨iff_of_false (hn _ hx) (hn _ hi),
      iff_of_false (fun hx' => hn _ hx (Set.Ioo_subset_Icc_self hx'))
        (fun hi' => hn _ hi (Set.Ioo_subset_Icc_self hi'))⟩

/-- The filling price with band membership fixed at the reference tuple. -/
def frozenFillingPrice {n : ℕ} (a : ℝ) (hard : Bool) (k v : Shell n) : ℝ :=
  Body.charge p hard
    (a * ∑ i, if frequency c (k i) ∈ Body.filling a then frequency c (v i) else 0)

theorem frozenFillingPrice_continuous {n : ℕ} (a : ℝ) (hard : Bool) (k : Shell n) :
    Continuous (frozenFillingPrice p c a hard k) := by
  unfold frozenFillingPrice Body.charge
  apply continuous_const.mul
  apply Continuous.rpow_const (continuous_const.mul ?_) (fun _ => Or.inr (by norm_num))
  apply continuous_finsetSum
  intro i _
  by_cases h : frequency c (k i) ∈ Body.filling a
  · simpa only [ite_eq_left h, Function.comp_def] using
      (frequency_continuous c).comp (continuous_apply i)
  · simpa only [ite_eq_right h] using
      (continuous_const : Continuous (fun _ : Shell n => (0 : ℝ)))

/-- On a neighborhood of the balanced seed the row tests hold, and its true
price is the filling price with labels fixed at the seed. -/
theorem seed_stable_price {m : ℕ} {copy hard : Bool} (ha : 0 < scale m)
    (hseed : Reads p c m hard) (hcopy : copy → hard) :
    ∀ᶠ t : Space3 × Shell (seedSize m hard) in 𝓝 (0, seedMomenta p c m hard),
      Body.row p c (scale m) copy hard t.1 t.2 (seedSpins m hard) ∧
        Body.price p c (scale m) hard t.2 =
          frozenFillingPrice p c (scale m) hard (seedMomenta p c m hard) t.2 := by
  let a := scale m
  let n := seedSize m hard
  let k := seedMomenta p c m hard
  let z : Space3 × Shell n := (0, k)
  let e (i : Fin n) (t : Space3 × Shell n) := frequency c (t.2 i)
  have he (i : Fin n) : Continuous (e i) :=
    (frequency_continuous c).comp ((continuous_apply i).comp continuous_snd)
  have hs (i : Fin n) : ∀ᶠ t in 𝓝 z,
      (e i t ∈ Body.filling a ↔ e i z ∈ Body.filling a) ∧
      (e i t ∈ Body.hardBand a ↔ e i z ∈ Body.hardBand a) ∧
      a ^ (-3 / 4 : ℝ) < e i t ∧ (31 / 30) * a ^ (-3 / 5 : ℝ) < e i t := by
    have hfill :
        e i z ∈ Set.Ioo (a ^ (-2 / 5 : ℝ)) (a ^ (-1 / 4 : ℝ)) ∨
          e i z < a ^ (-2 / 5 : ℝ) ∨ a ^ (-1 / 4 : ℝ) < e i z := by
      rcases hseed.support i with ⟨hh, _⟩ | ⟨_, _, hh⟩
      · exact Or.inl hh
      · exact Or.inr (Or.inr hh)
    have hhard : e i z ∈ Set.Ioo (a / 25) (a / 3) ∨ e i z < a / 25 ∨ a / 3 < e i z := by
      rcases hseed.support i with ⟨_, hh⟩ | ⟨_, hh, _⟩
      · exact Or.inr (Or.inl hh)
      · exact Or.inl hh
    filter_upwards [stabilizes (he i) hfill, stabilizes (he i) hhard,
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hseed.aboveLow i)),
      (he i).continuousAt (isOpen_Ioi.mem_nhds (hseed.aboveSecond i))] with t hf hh hl hm
    exact ⟨hf.1, hh.2, hl, hm⟩
  let fill (t : Space3 × Shell n) :=
    ∑ i, if e i z ∈ Body.filling a then e i t else 0
  let hot (t : Space3 × Shell n) :=
    ∑ i, if e i z ∈ Body.hardBand a then e i t else 0
  let price (t : Space3 × Shell n) := frozenFillingPrice p c a hard k t.2
  have hhot : Continuous hot := continuous_finsetSum _ fun i _ => by
    by_cases hi : e i z ∈ Body.hardBand a <;> simp [hi, he i, continuous_const]
  have hprice : Continuous price :=
    (frozenFillingPrice_continuous p c a hard k).comp continuous_snd
  have h_agree : ∀ᶠ t in 𝓝 z, Body.bandSum c t.2 (Body.low a) = 0 ∧
      Body.num c t.2 {h | Body.secondMarker a h} = 0 ∧
      Body.num c t.2 (Body.hardBand a) = Body.num c k (Body.hardBand a) ∧
      Body.bandSum c t.2 (Body.hardBand a) = hot t ∧
      Body.price p c a hard t.2 = price t ∧
      ∀ i, e i t ∈ Body.filling a ∨ e i t ∈ Body.hardBand a := by
    filter_upwards [eventually_all.mpr hs] with t ht
    have hlo (i : Fin n) : e i t ∉ Body.low a := fun h => (ht i).2.2.1.not_ge h.2
    have hsecond (i : Fin n) : e i t ∉ {h | Body.secondMarker a h} := fun h => by
      have hm : Body.secondMarker a (e i t) := h
      unfold Body.secondMarker at hm
      linarith only [(abs_le.mp hm).2, (ht i).2.2.2]
    have hlo' : Body.bandSum c t.2 (Body.low a) = 0 := by
      simp [Body.bandSum, ← show ∀ i, e i t = frequency c (t.2 i) from fun _ => rfl, hlo]
    have hsecond' : Body.num c t.2 {h | Body.secondMarker a h} = 0 := by
      simp [Body.num, ← show ∀ i, e i t = frequency c (t.2 i) from fun _ => rfl, hsecond]
    have hhotCount : Body.num c t.2 (Body.hardBand a) = Body.num c k (Body.hardBand a) := by
      unfold Body.num
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ht i).2.1
    have hhot' : Body.bandSum c t.2 (Body.hardBand a) = hot t := by
      apply Finset.sum_congr rfl
      intro i _
      change (if e i t ∈ Body.hardBand a then _ else _) = _
      rw [(ht i).2.1]
    have hfill' : Body.bandSum c t.2 (Body.filling a) = fill t := by
      apply Finset.sum_congr rfl
      intro i _
      change (if e i t ∈ Body.filling a then _ else _) = _
      rw [(ht i).1]
    have hp' : Body.price p c a hard t.2 = price t := by
      change Body.price p c a hard t.2 = Body.charge p hard (a * fill t)
      simp only [Body.price, hlo', hfill']
      cases hard <;> simp
    refine ⟨hlo', hsecond', hhotCount, hhot', hp', fun i => ?_⟩
    rcases hseed.support i with ⟨hh, _⟩ | ⟨_, hh, _⟩
    · exact Or.inl ((ht i).1.mpr (Set.Ioo_subset_Icc_self hh))
    · exact Or.inr ((ht i).2.1.mpr hh)
  have hZ := h_agree.self_of_nhds
  have hprice0 : price z = a := hZ.2.2.2.2.1.symm.trans hseed.price
  have hhot0 : hot z = if hard then a else 0 := hZ.2.2.2.1.symm.trans hseed.hardSum
  let limit : ℝ := if copy then a / 50 else a ^ (1 / 16 : ℝ)
  have hlimit : 0 < limit := by
    cases copy with
    | false => exact Real.rpow_pos_of_pos ha _
    | true => exact div_pos ha (by norm_num)
  let tot (t : Space3 × Shell n) := t.1 + c.length • ∑ i, t.2 i
  have htot : Continuous tot := by
    have hsum : Continuous (fun t : Space3 × Shell n => ∑ i, t.2 i) :=
      continuous_finsetSum _ fun i _ => (continuous_apply i).comp continuous_snd
    exact continuous_fst.add (hsum.const_smul c.length)
  have htot0 : tot z = 0 := by
    change 0 + c.length • ∑ i, k i = 0
    rw [hseed.momentum, smul_zero, add_zero]
  have hq : ∀ᶠ t : Space3 × Shell n in 𝓝 z, ‖t.1‖ < a ^ (-7 / 8 : ℝ) :=
    continuous_fst.norm.continuousAt (isOpen_Iio.mem_nhds
      (by simpa [z] using Real.rpow_pos_of_pos ha (-7 / 8 : ℝ)))
  have ht : ∀ᶠ t in 𝓝 z, ‖tot t‖ < limit :=
    htot.norm.continuousAt (isOpen_Iio.mem_nhds (by simpa [htot0] using hlimit))
  have hw : ∀ᶠ t in 𝓝 z, |price t - a| < 8 * a ^ (3 / 4 : ℝ) := by
    have hc : |price z - a| < 8 * a ^ (3 / 4 : ℝ) := by
      rw [hprice0, sub_self, abs_zero]
      exact mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _)
    exact (hprice.sub continuous_const).abs.continuousAt (isOpen_Iio.mem_nhds hc)
  have hh : ∀ᶠ t in 𝓝 z, hard → |hot t - price t| < a ^ (1 / 10 : ℝ) := by
    cases hard with
    | false => simp
    | true =>
      have hc : |hot z - price z| < a ^ (1 / 10 : ℝ) := by
        rw [hprice0, hhot0, ite_eq_left rfl, sub_self, abs_zero]
        exact Real.rpow_pos_of_pos ha _
      have he : ∀ᶠ t in 𝓝 z, |hot t - price t| < a ^ (1 / 10 : ℝ) :=
        (hhot.sub hprice).abs.continuousAt (isOpen_Iio.mem_nhds hc)
      exact he.mono fun _ h _ => h
  filter_upwards [h_agree, hq, ht, hw, hh] with t hag hq' ht' hw' hh'
  rcases hag with ⟨hl, hs, hc, hb, hp, hlhs⟩
  refine ⟨?_, hp⟩
  change Body.row p c a copy hard t.1 t.2 (seedSpins m hard)
  unfold Body.row
  have hcnt : Body.num c k (Body.hardBand a) = if hard then 8 else 0 := hseed.hardCount
  simp only [hl, hs, hc, hb, hp, ite_self, sub_zero, true_or, hcnt]
  refine ⟨hq'.le, hseed.size.le, ht'.le, hw'.le, ?_, ?_⟩
  · intro i
    rcases hlhs i with h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr ⟨rfl, Or.inl h⟩)
  · cases hard with
    | false =>
      have hnc : ¬copy := fun h => by simpa using hcopy h
      simpa only [Bool.false_eq_true, ↓reduceIte, true_and] using
        (show ¬copy ∧ 0 ≤ a ^ (17 / 16 : ℝ) from ⟨hnc, Real.rpow_nonneg ha.le _⟩)
    | true =>
      simp only [↓reduceIte, true_or, true_and]
      exact ⟨by cases copy <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> positivity, (hh' rfl).le⟩

private theorem stableReads {m : ℕ} {copy hard : Bool} (ha : 0 < scale m)
    (hseed : Reads p c m hard) (hcopy : copy → hard) {U : Set ℝ}
    (hU : IsOpen U) (hUcentre : scale m ∈ U) :
    ∀ᶠ t : Space3 × Shell (seedSize m hard) in 𝓝 (0, seedMomenta p c m hard),
      Body.row p c (scale m) copy hard t.1 t.2 (seedSpins m hard) ∧
        Body.price p c (scale m) hard t.2 ∈ U := by
  let k := seedMomenta p c m hard
  let z : Space3 × Shell (seedSize m hard) := (0, k)
  let price := frozenFillingPrice p c (scale m) hard k
  have hn := seed_stable_price p c ha hseed hcopy
  have he : price k = scale m := hn.self_of_nhds.2.symm.trans hseed.price
  have hmem : (price ∘ Prod.snd : Space3 × Shell (seedSize m hard) → ℝ) z ∈ U := by
    change price k ∈ U
    rwa [he]
  have hp : ∀ᶠ t : Space3 × Shell (seedSize m hard) in 𝓝 z, price t.2 ∈ U :=
    ((frozenFillingPrice_continuous p c (scale m) hard k).comp continuous_snd).continuousAt
      (hU.mem_nhds hmem)
  filter_upwards [hn, hp] with t h ht
  exact ⟨h.1, h.2 ▸ ht⟩

private def markerArg (a : ℝ) (copy : Bool) (h : ℝ) :=
  20 * a ^ (3 / 4 : ℝ) * (h - markerCentre a copy)

private theorem markerArg_continuous (a : ℝ) (copy : Bool) : Continuous (markerArg a copy) :=
  continuous_const.mul (continuous_id.sub continuous_const)

private theorem marker_formula (a : ℝ) (copy : Bool) (h : ℝ) :
    Body.marker a copy h = if |markerArg a copy h| < 1 then
      Real.exp (-(1 - (markerArg a copy h) ^ 2)⁻¹) else 0 := by
  rw [Body.marker, baseBump, markerArg, markerCentre, sub_add_eq_sub_sub]

private theorem marker_measurable (a : ℝ) (copy : Bool) : Measurable (Body.marker a copy) := by
  rw [show Body.marker a copy = _ from funext (marker_formula a copy)]
  have h := (markerArg_continuous a copy).measurable
  exact (Real.continuous_exp.measurable.comp ((measurable_const.sub (h.pow_const 2)).inv.neg)).ite
    (measurableSet_lt h.abs measurable_const) measurable_const

private theorem marker_bounds (a : ℝ) (copy : Bool) (h : ℝ) :
    Body.marker a copy h ∈ Set.Icc (0 : ℝ) 1 := by
  rw [marker_formula]
  split
  · rename_i happ
    have hs := (sq_lt_sq (a := markerArg a copy h) (b := 1)).mpr (by simpa using happ)
    exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (by nlinarith)))⟩
  · exact ⟨le_rfl, zero_le_one⟩

private def ordered {n : ℕ} (w : Shell (n + 3)) : Space3 × Shell n :=
  (c.length • ∑ i : Fin 3, w (Fin.natAdd n i), fun i => w (Fin.castAdd 3 i))

private theorem ordered_continuous (n : ℕ) : Continuous (ordered c (n := n)) :=
  ((continuous_const : Continuous fun _ : Shell (n + 3) => c.length).smul
    (continuous_finsetSum _ fun i _ => continuous_apply (Fin.natAdd n i))).prodMk
    (continuous_pi fun i => continuous_apply (Fin.castAdd 3 i))

private def localCoefficient {n : ℕ} (k : Shell n) (ε : ℝ)
    (q : Space3) (v : Shell n) (σ : Spins n) : ℂ :=
  if (q, v) ∈ Metric.ball (0, k) ε ∧ ∀ i, σ i = sc then 1 else 0

private def packetTerm {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ)
    (w : Shell (n + 3)) : ℝ :=
  if ordered c w ∈ Metric.ball (0, k) ε then
    ∏ i : Fin 3, Body.marker a copy (frequency c (w (Fin.natAdd n i)))
  else 0

private def packet {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ)
    (w : Shell (n + 3)) : ℂ :=
  ((∑ τ : Equiv.Perm (Fin (n + 3)), packetTerm c a copy k ε (w ∘ τ) : ℝ) : ℂ)

private theorem section_eq_packet {x : Realized c} {n : ℕ} {a : ℝ} {copy hard : Bool}
    {U : Set ℝ} {k : Shell n} {ε : ℝ}
    (hrow : ∀ t ∈ Metric.ball (0, k) ε,
      Body.row p c a copy hard t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a hard t.2 ∈ U) :
    Body.sectionWave p x a copy hard U (localCoefficient k ε) =
      vacancyScalarSector (packet c a copy k ε) := by
  funext w σ
  unfold Body.sectionWave vacancyScalarSector packet
  by_cases hs : σ = vacancyScalarSpin (n + 3)
  · subst σ
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro τ _
    let t := ordered c (w ∘ τ)
    change (if (∀ i, (vacancyScalarSpin (n + 3)) (τ (Fin.natAdd n i)) = sc) ∧
        Body.row p c a copy hard t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a hard t.2 ∈ U
      then (∏ i, Body.marker a copy (frequency c (w (τ (Fin.natAdd n i))))) *
        localCoefficient k ε t.1 t.2 (vacancyScalarSpin n) else 0) =
        ((if t ∈ Metric.ball (0, k) ε then
          ∏ i : Fin 3, Body.marker a copy (frequency c (w (τ (Fin.natAdd n i))))
          else 0 : ℝ) : ℂ)
    by_cases ht : t ∈ Metric.ball (0, k) ε
    · obtain ⟨hr, hU⟩ := hrow t ht
      rw [ite_eq_left ⟨fun _ => rfl, hr, hU⟩, localCoefficient,
        ite_eq_left ⟨ht, fun _ => rfl⟩, mul_one, ite_eq_left ht, Complex.ofReal_prod]
    · have hzero : localCoefficient k ε t.1 t.2 (vacancyScalarSpin n) = 0 :=
        ite_eq_right fun h => ht h.1
      rw [hzero, mul_zero, ite_self, ite_eq_right ht, Complex.ofReal_zero]
  · rw [ite_eq_right hs]
    apply Finset.sum_eq_zero
    intro τ _
    dsimp only
    split
    · rename_i ht
      have hn : ¬ (∀ i : Fin n, σ (τ (Fin.castAdd 3 i)) = sc) := by
        intro hz
        apply hs
        funext j
        have h : ∀ i : Fin (n + 3), σ (τ i) = sc :=
          fun i => Fin.addCases hz ht.1 i
        simpa only [Equiv.apply_symm_apply, vacancyScalarSpin] using h (τ.symm j)
      rw [localCoefficient, ite_eq_right (fun h => hn h.2), mul_zero]
    · rfl

private theorem packet_perm {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ)
    (ρ : Equiv.Perm (Fin (n + 3))) (w : Shell (n + 3)) :
    packet c a copy k ε (w ∘ ρ) = packet c a copy k ε w := by
  unfold packet
  congr 1
  exact Equiv.sum_comp (Equiv.mulLeft ρ) (fun τ : Equiv.Perm (Fin (n + 3)) =>
    packetTerm c a copy k ε (w ∘ τ))

private theorem packetTerm_measurable {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ) :
    Measurable (packetTerm c a copy k ε) := by
  unfold packetTerm
  apply Measurable.ite ((ordered_continuous c n).measurable Metric.isOpen_ball.measurableSet) _ measurable_const
  exact Finset.measurable_prod _ fun i _ => (marker_measurable a copy).comp
    ((frequency_continuous c).comp (continuous_apply (Fin.natAdd n i))).measurable

private theorem packetTerm_bounds {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ)
    (w : Shell (n + 3)) : packetTerm c a copy k ε w ∈ Set.Icc 0 1 := by
  unfold packetTerm
  split
  · exact ⟨Finset.prod_nonneg (fun _ _ => (marker_bounds _ _ _).1),
      Finset.prod_le_one₀ (fun _ _ => (marker_bounds _ _ _).1)
        (fun _ _ => (marker_bounds _ _ _).2)⟩
  · exact ⟨le_rfl, zero_le_one⟩

private theorem packetTerm_memLp {n : ℕ} {a : ℝ} (ha : 0 < a) (copy : Bool) (k : Shell n)
    {ε : ℝ} (hε : 0 < ε) (ρ : Equiv.Perm (Fin (n + 3))) :
    MemLp (fun w => (packetTerm c a copy k ε (w ∘ ρ) : ℂ)) 2 volume := by
  have hc : 0 < c.length := Real.sqrt_pos_of_pos (mul_pos c.gravity c.quantum)
  let η := 20 * a ^ (3 / 4 : ℝ)
  have hη : 0 < η := mul_pos (by norm_num) (Real.rpow_pos_of_pos ha _)
  let R := max (‖k‖ + ε) ((markerCentre a copy + η⁻¹) / c.length)
  have hR : 0 ≤ R := (add_nonneg (norm_nonneg _) hε.le).trans (le_max_left _ _)
  let K : Set (Shell (n + 3)) := Metric.closedBall 0 R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hχ : MemLp (K.indicator fun _ : Shell (n + 3) => (1 : ℝ)) 2 volume :=
    (memLp_indicator_iff_restrict hK.measurableSet.nullMeasurableSet).2
      (letI : IsFiniteMeasure (volume.restrict K) := ⟨by
        simpa only [Measure.restrict_apply_univ] using hK.measure_lt_top⟩
       memLp_const 1)
  have hm : Measurable (fun w => (packetTerm c a copy k ε (w ∘ ρ) : ℂ)) :=
    Complex.continuous_ofReal.measurable.comp ((packetTerm_measurable c a copy k ε).comp
      (continuous_pi fun i => continuous_apply (ρ i)).measurable)
  refine hχ.mono' hm.aestronglyMeasurable ?_
  apply ae_of_all
  intro w
  by_cases hz : packetTerm c a copy k ε (w ∘ ρ) = 0
  · rw [hz, Complex.ofReal_zero, norm_zero]
    exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
  have hb : ordered c (w ∘ ρ) ∈ Metric.ball (0, k) ε := by
    by_contra h
    exact hz (ite_eq_right h)
  have hk : w ∈ K := by
    apply Metric.mem_closedBall.mpr
    rw [dist_zero_right]
    apply (pi_norm_le_iff_of_nonneg hR).2
    suffices h : ∀ i : Fin (n + 3), ‖w (ρ i)‖ ≤ R by
      intro i
      simpa only [Equiv.apply_symm_apply] using h (ρ.symm i)
    intro i
    refine Fin.addCases ?_ ?_ i
    · intro i
      have hd := Metric.mem_ball.mp hb
      rw [Prod.dist_eq, max_lt_iff] at hd
      have hd' : ‖(ordered c (w ∘ ρ)).2 - k‖ < ε := by
        simpa only [dist_eq_norm] using hd.2
      have hs : ‖(ordered c (w ∘ ρ)).2‖ ≤ ‖k‖ + ε := calc
        _ = ‖((ordered c (w ∘ ρ)).2 - k) + k‖ := by rw [sub_add_cancel]
        _ ≤ ‖(ordered c (w ∘ ρ)).2 - k‖ + ‖k‖ := norm_add_le _ _
        _ ≤ _ := by linarith only [hd']
      have hi := norm_le_pi_norm (f := (ordered c (w ∘ ρ)).2) i
      exact hi.trans (hs.trans (le_max_left _ _))
    · intro i
      have hn : Body.marker a copy (frequency c (w (ρ (Fin.natAdd n i)))) ≠ 0 := by
        intro hi
        apply hz
        rw [packetTerm, ite_eq_left hb, Finset.prod_eq_zero (Finset.mem_univ i) hi]
      have hm : |markerArg a copy (frequency c (w (ρ (Fin.natAdd n i))))| < 1 := by
        by_contra h
        exact hn (by rw [marker_formula, ite_eq_right h])
      have hu := (abs_lt.mp hm).2
      change η * (frequency c (w (ρ (Fin.natAdd n i))) - markerCentre a copy) < 1 at hu
      have hh : frequency c (w (ρ (Fin.natAdd n i))) - markerCentre a copy < η⁻¹ := by
        rw [← one_div, lt_div_iff₀ hη, mul_comm]
        exact hu
      apply le_trans _ (le_max_right _ _)
      rw [le_div_iff₀ hc, mul_comm, ← frequency]
      linarith
  rw [Set.indicator_of_mem hk, Complex.norm_real,
    Real.norm_of_nonneg (packetTerm_bounds c a copy k ε _).1]
  exact (packetTerm_bounds c a copy k ε _).2

private theorem packet_memLp {n : ℕ} {a : ℝ} (ha : 0 < a) (copy : Bool) (k : Shell n)
    {ε : ℝ} (hε : 0 < ε) : MemLp (packet c a copy k ε) 2 volume := by
  change MemLp (fun w => ((∑ ρ : Equiv.Perm (Fin (n + 3)),
    packetTerm c a copy k ε (w ∘ ρ) : ℝ) : ℂ)) 2 volume
  simp_rw [Complex.ofReal_sum]
  exact memLp_finsetSum _ fun ρ _ => packetTerm_memLp c ha copy k hε ρ

private def positivePatch {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ) :
    Set (Shell (n + 3)) :=
  {w | ordered c w ∈ Metric.ball (0, k) ε ∧ ∀ i : Fin 3,
    |markerArg a copy (frequency c (w (Fin.natAdd n i)))| < 1}

private theorem patch_open {n : ℕ} (a : ℝ) (copy : Bool) (k : Shell n) (ε : ℝ) :
    IsOpen (positivePatch c a copy k ε) := by
  refine (Metric.isOpen_ball.preimage (ordered_continuous c n)).inter ?_
  change IsOpen {w : Shell (n + 3) | ∀ i : Fin 3,
    |markerArg a copy (frequency c (w (Fin.natAdd n i)))| < 1}
  rw [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i => isOpen_lt
    ((markerArg_continuous a copy).comp
      ((frequency_continuous c).comp (continuous_apply (Fin.natAdd n i)))).abs continuous_const

private theorem patch_nonempty {n : ℕ} {a : ℝ} (ha : 0 < a) (copy : Bool) (k : Shell n)
    {ε : ℝ} (hε : 0 < ε) : (positivePatch c a copy k ε).Nonempty := by
  refine ⟨Fin.addCases k (markerTriangle c a copy), ?_, fun i => ?_⟩
  · have he : ordered c (Fin.addCases k (markerTriangle c a copy)) = (0, k) := by
      simp only [ordered, Fin.addCases_right, Fin.addCases_left, markerTriangle_sum, smul_zero]
    rw [he]
    exact Metric.mem_ball_self hε
  · change |markerArg a copy (frequency c
      (Fin.addCases k (markerTriangle c a copy) (Fin.natAdd n i)))| < 1
    rw [Fin.addCases_right, markerTriangle_frequency c ha]
    simp [markerArg]

private theorem packet_positive {n : ℕ} {a : ℝ} {copy : Bool} {k : Shell n} {ε : ℝ}
    {w : Shell (n + 3)} (h : w ∈ positivePatch c a copy k ε) :
    0 < (packet c a copy k ε w).re := by
  let F (ρ : Equiv.Perm (Fin (n + 3))) := packetTerm c a copy k ε (w ∘ ρ)
  rw [packet, Complex.ofReal_re]
  change 0 < ∑ ρ, F ρ
  have hpos : 0 < F 1 := by
    change 0 < packetTerm c a copy k ε w
    rw [packetTerm, ite_eq_left h.1]
    exact Finset.prod_pos fun i _ => by
      rw [marker_formula, ite_eq_left (h.2 i)]
      exact Real.exp_pos _
  exact hpos.trans_le (Finset.single_le_sum (f := F)
    (fun ρ _ => (packetTerm_bounds c a copy k ε (w ∘ ρ)).1) (Finset.mem_univ 1))

private theorem packet_not_ae_zero {n : ℕ} {a : ℝ} (ha : 0 < a) (copy : Bool)
    (k : Shell n) {ε : ℝ} (hε : 0 < ε) :
    ¬ packet c a copy k ε =ᵐ[volume] 0 := by
  have hp := (patch_open c a copy k ε).measure_pos volume (patch_nonempty c ha copy k hε)
  intro hz
  apply hp.ne'
  refine measure_mono_null (fun w hw => ?_) (ae_iff.mp hz)
  intro hn
  have hpw := packet_positive c hw
  change packet c a copy k ε w = 0 at hn
  rw [hn, Complex.zero_re] at hpw
  exact hpw.false

/-- An open residual ball satisfying the scalar row and price tests gives an
ordinary nonzero Fock vector in that exact canonical cut. -/
theorem packet_of_residual_ball (x : Realized c) {n : ℕ} {a : ℝ}
    {copy hard : Bool} {U : Set ℝ} {k : Shell n} {ε : ℝ} (ha : 0 < a) (hε : 0 < ε)
    (hrow : ∀ t ∈ Metric.ball (0, k) ε,
      Body.row p c a copy hard t.1 t.2 (vacancyScalarSpin n) ∧ Body.price p c a hard t.2 ∈ U) :
    ∃ (v : x.H.E) (g : Space3 → Sector n), v ≠ 0 ∧
      (∀ j, j ≠ n + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
      x.F.wave (n + 3) v =ᵐ[volume] Body.sectionWave p x a copy hard U g := by
  let f := packet c a copy k ε
  have hLp : MemLp f 2 volume := packet_memLp c ha copy k hε
  have hv := vacancyScalarSector_valid hLp (packet_perm c a copy k ε)
  obtain ⟨v, hvWave, hvOther⟩ := vacancyFock_singleSector x.F hv
  have heq := section_eq_packet (x := x) p c hrow
  refine ⟨v, localCoefficient k ε, ?_, hvOther, hvWave.trans (Filter.EventuallyEq.of_eq heq.symm)⟩
  intro hv0
  have he := (vacancyFock_pairing x.F hvWave hvWave hvOther).trans (vacancyScalarSector_L2 hLp hLp)
  rw [hv0, inner_zero_left] at he
  have hz : hLp.toLp f = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp he.symm
  have hz' := hLp.coeFn_toLp
  rw [hz] at hz'
  exact packet_not_ae_zero c ha copy k hε (hz'.symm.trans (Lp.coeFn_zero ℂ 2 volume))

/-- Each sufficiently large calibrated row has a nonzero single-sector Fock
vector in any open price window containing the calibrated scale. -/
theorem eventually_packet (x : Realized c) :
    ∀ᶠ m : ℕ in atTop, ∀ copy hard : Bool, (copy → hard) →
      ∀ U : Set ℝ, IsOpen U → scale m ∈ U →
      ∃ (v : x.H.E) (g : Space3 → Sector (seedSize m hard)), v ≠ 0 ∧
        (∀ j, j ≠ seedSize m hard + 3 → x.F.wave j v =ᵐ[volume] 0) ∧
        x.F.wave (seedSize m hard + 3) v =ᵐ[volume] Body.sectionWave p x (scale m) copy hard U g := by
  filter_upwards [eventually_reads p c, eventually_gt_atTop (0 : ℕ)] with m hm hm0 copy hard hc U hU hUcentre
  have ha : 0 < scale m := pow_pos (by exact_mod_cast hm0) _
  obtain ⟨ε, hε, hrow⟩ := Metric.eventually_nhds_iff_ball.mp
    (stableReads p c ha (hm hard) hc hU hUcentre)
  exact packet_of_residual_ball p c x ha hε hrow

/-- The canonical row span is nontrivial at every sufficiently large scale in
each admitted copy. -/
theorem eventually_rowSpan_nonzero (x : Realized c) :
    ∀ᶠ m : ℕ in atTop, ∀ copy hard : Bool, (copy → hard) →
      ∀ U : Set ℝ, IsOpen U → scale m ∈ U →
      ∃ v : x.H.E, v ≠ 0 ∧ v ∈ rowSpan x p m copy U := by
  filter_upwards [eventually_packet p c x] with m hm copy hard hc U hU ha
  obtain ⟨v, g, hv, hzero, hw⟩ := hm copy hard hc U hU ha
  exact ⟨v, hv, subset_closure (Submodule.subset_span ⟨seedSize m hard, g, hard, hzero, hw⟩)⟩

end QG.Scalar.Binding.CalibratedRowPackets
