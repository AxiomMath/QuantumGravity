import QG.ScalarModel.LabFrame
import QG.Boson.Removal
import QG.Scalar.Laboratory.Controls.ScoreScale
import QG.Scalar.Scattering.Collision.Occupation.Triple
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The exact labelled occupation count for the forty high bands. -/

noncomputable section
open Filter MeasureTheory
open scoped InnerProductSpace Classical

namespace QG.Scalar.Laboratory
open ScalarModel ScalarModel.Lab QG.Boson.Removal

variable {c : Constants} {x : Realized c} {j : ℕ}

private theorem labelBand_radius_le (hj : 2 ≤ j) : (j : ℝ) ^ (-3 : ℤ) ≤ 1 / 8 := by
  have hj' : (2 : ℝ) ≤ j := by exact_mod_cast hj
  rw [zpow_neg, ← one_div]
  apply one_div_le_one_div_of_le (by norm_num)
  convert pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hj' 3 using 1 <;> norm_num

private theorem labelBand_high (hj : 2 ≤ j) {r : ℝ} {i : Fin 40}
    (hr : |r - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)) : 1 < r := by
  have hcarrier := one_le_carrier j
  have hslot : 100 ≤ bandSlot j i := by
    unfold bandSlot
    have hi : 100 ≤ 100 + (i.val : ℝ) := le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right hi (zero_le_one.trans hcarrier)).trans'
      (le_mul_of_one_le_right (by norm_num) hcarrier)
  linarith [(abs_lt.mp (hr.trans_le (labelBand_radius_le hj))).1]

private theorem labelBand_unique (hj : 2 ≤ j) {r : ℝ} {i l : Fin 40}
    (hi : |r - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ))
    (hl : |r - bandSlot j l| < (j : ℝ) ^ (-3 : ℤ)) : i = l := by
  have hp {a b : Fin 40} (hab : a < b) : 1 ≤ bandSlot j b - bandSlot j a := by
    have hab' : (a.val : ℝ) + 1 ≤ b.val := by
      exact_mod_cast (show a.val + 1 ≤ b.val from hab)
    have hcarrier := one_le_carrier j
    unfold bandSlot
    nlinarith only [hcarrier, mul_le_mul_of_nonneg_right hab' (zero_le_one.trans hcarrier)]
  by_contra h
  have hi' := abs_lt.mp (hi.trans_le (labelBand_radius_le hj))
  have hl' := abs_lt.mp (hl.trans_le (labelBand_radius_le hj))
  rcases lt_or_gt_of_ne h with h | h
  · linarith only [hp h, hi'.1, hi'.2, hl'.1, hl'.2]
  · linarith only [hp h, hi'.1, hi'.2, hl'.1, hl'.2]

private def labelMark {n : ℕ} (c : Constants) (j : ℕ) (b : Fin 40 ↪ Fin n)
    (y : Modes n) : Prop :=
  highSupport c j (y.1 ∘ b) ∧ ∀ l, y.2 (b l) = sc

private theorem labelMark_measurable {n : ℕ} (b : Fin 40 ↪ Fin n) :
    MeasurableSet {y : Modes n | labelMark c j b y} := by
  apply MeasurableSet.inter
  · change MeasurableSet {y : Modes n | highSupport c j (y.1 ∘ b)}
    rw [show {y : Modes n | highSupport c j (y.1 ∘ b)} =
        ⋂ i : Fin 40, {y : Modes n |
          |c.length * ‖y.1 (b i)‖ - bandSlot j i| < (j : ℝ) ^ (-3 : ℤ)} by
        ext y
        simp [highSupport]]
    exact MeasurableSet.iInter fun i =>
      measurableSet_lt (((measurable_pi_apply (b i)).comp measurable_fst).norm.const_mul _
        |>.sub_const _ |>.abs) measurable_const
  · change MeasurableSet {y : Modes n | ∀ l, y.2 (b l) = sc}
    rw [show {y : Modes n | ∀ l, y.2 (b l) = sc} =
        ⋂ l : Fin 40, {y : Modes n | y.2 (b l) = sc} by ext y; simp]
    exact MeasurableSet.iInter fun l =>
      ((measurable_pi_apply (b l)).comp measurable_snd) (measurableSet_singleton _)

private theorem labelMark_eq {n : ℕ} (hj : 2 ≤ j) {y : Modes n}
    {b e : Fin 40 ↪ Fin n} (hb : labelMark c j b y)
    (hlow : ∀ i, i ∉ Set.range b → c.length * ‖y.1 i‖ < 1)
    (he : labelMark c j e y) : e = b := by
  apply Function.Embedding.ext
  intro l
  have hr : 1 < c.length * ‖y.1 (e l)‖ := labelBand_high hj (he.1 l)
  have hm : e l ∈ Set.range b := by
    by_contra hh
    exact (not_lt_of_ge hr.le) (hlow _ hh)
  obtain ⟨i, hi⟩ := hm
  have hs := hb.1 i
  change |c.length * ‖y.1 (b i)‖ - bandSlot j i| < _ at hs
  rw [hi] at hs
  have hli : l = i := labelBand_unique hj (he.1 l) hs
  calc
    e l = b i := hi.symm
    _ = b l := congrArg b hli.symm

private def markDensity {n : ℕ} (u : Sector n) (b : Fin 40 ↪ Fin n) (y : Modes n) : ℝ :=
  if labelMark c j b y then ‖u y.1 y.2‖ ^ 2 else 0

private theorem markDensity_integrable {n : ℕ} {u : Sector n} (hu : SymmetricSector u)
    (b : Fin 40 ↪ Fin n) : Integrable (markDensity (c := c) (j := j) u b) (dm n) := by
  exact ((sector_memLp hu).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).indicator
    (labelMark_measurable b)

private def permModes {n : ℕ} (σ : Equiv.Perm (Fin n)) : Modes n ≃ᵐ Modes n :=
  (MeasurableEquiv.piCongrLeft (fun _ => Space3) σ.symm).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm)

private theorem permModes_apply {n : ℕ} (σ : Equiv.Perm (Fin n)) (y : Modes n) :
    permModes σ y = (y.1 ∘ σ, y.2 ∘ σ) := by
  have h (α : Type) [MeasurableSpace α] (z : Fin n → α) :
      (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) z = z ∘ σ := by
    funext i
    calc
      _ = (MeasurableEquiv.piCongrLeft (fun _ => α) σ.symm) z (σ.symm (σ i)) := by
        rw [Equiv.symm_apply_apply]
      _ = z (σ i) := MeasurableEquiv.piCongrLeft_apply_apply
        (β := fun _ : Fin n => α) σ.symm z (σ i)
  exact Prod.ext (h Space3 y.1) (h Component y.2)

private theorem permModes_preserving {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    MeasurePreserving (permModes σ) (dm n) (dm n) := by
  have hk := volume_measurePreserving_piCongrLeft (fun _ : Fin n => Space3) σ.symm
  let e := MeasurableEquiv.piCongrLeft (fun _ => Component) σ.symm
  have hs : MeasurePreserving e (Measure.count : Measure (Spins n)) Measure.count := by
    refine ⟨e.measurable, Measure.ext_of_singleton fun a => ?_⟩
    rw [e.map_apply, show (e ⁻¹' {a}) = {e.symm a} by
      ext b
      exact e.toEquiv.eq_symm_apply.symm]
    simp
  exact hk.prod hs

private theorem markDensity_integral_eq {n : ℕ} {u : Sector n} (hu : SymmetricSector u)
    (b e : Fin 40 ↪ Fin n) :
    (∫ y, markDensity (c := c) (j := j) u b y ∂dm n) =
      ∫ y, markDensity (c := c) (j := j) u e y ∂dm n := by
  obtain ⟨σ, hσ⟩ := Equiv.Perm.exists_extending_pair b e b.injective e.injective
  rw [← (permModes_preserving σ).integral_comp'
    (markDensity (c := c) (j := j) u b)]
  apply integral_congr_ae
  have hae : ∀ᵐ y : Modes n ∂dm n, ∀ a, u (y.1 ∘ σ) (a ∘ σ) = u y.1 a :=
    Measure.quasiMeasurePreserving_fst.ae (hu.2.1 σ)
  filter_upwards [hae] with y hy
  rw [markDensity, markDensity, permModes_apply, hy y.2]
  have hm : labelMark c j b (y.1 ∘ σ, y.2 ∘ σ) ↔ labelMark c j e y := by
    simp only [labelMark, Function.comp_def, hσ]
  by_cases hb : labelMark c j b (y.1 ∘ σ, y.2 ∘ σ)
  · simp only [hb, hm.mp hb, ite_true]
  · simp only [hb, mt hm.mpr hb, ite_false]

private def labelHead (m : ℕ) : Fin 40 ↪ Fin (40 + m) :=
  ⟨Fin.castAdd m, Fin.castAdd_injective 40 m⟩

private theorem card_labelEmbeddings (m : ℕ) :
    (Fintype.card (Fin 40 ↪ Fin (40 + m)) : ℝ) = ((40 + m).factorial : ℝ) / m.factorial := by
  rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fin, eq_div_iff (by positivity), mul_comm]
  exact_mod_cast (show m.factorial * (40 + m).descFactorial 40 = (40 + m).factorial from by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.factorial_mul_descFactorial (Nat.le_add_right 40 m))

private theorem selected_markDensity_sum (D : Labels x j) (v : x.H.E) {n : ℕ}
    (hj : 2 ≤ j) :
    ∀ᵐ y : Modes n ∂dm n,
      (∑ b : Fin 40 ↪ Fin n, markDensity (c := c) (j := j) (x.F.wave n (D.U v)) b y) =
        ‖x.F.wave n (D.U v) y.1 y.2‖ ^ 2 := by
  have hs : ∀ᵐ y : Modes n ∂dm n,
      ∀ a, x.F.wave n (D.U v) y.1 a =
        if multiplier c j y.1 a then x.F.wave n v y.1 a else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (D.selects n v)
  filter_upwards [hs] with y hy
  by_cases hm : multiplier c j y.1 y.2
  · obtain ⟨b, hb, ha, hlow, _⟩ := hm
    have hB : labelMark c j b y := ⟨hb, ha⟩
    rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
    · simp [markDensity, hB]
    · intro e _ he
      exact ite_eq_right (fun h => he (labelMark_eq hj hB hlow h))
  · have hz := hy y.2
    simp only [hm, ite_false] at hz
    simp [markDensity, hz]

private theorem selected_sector_count (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j) (m : ℕ) :
    (((40 + m).factorial : ℝ) / m.factorial) *
      (∫ y, markDensity (c := c) (j := j) (x.F.wave (40 + m) (D.U v)) (labelHead m) y
        ∂dm (40 + m)) =
      (sectorInner (x.F.wave (40 + m) (D.U v)) (x.F.wave (40 + m) (D.U v))).re := by
  let u := x.F.wave (40 + m) (D.U v)
  have hu := x.F.valid (40 + m) (D.U v)
  rw [← card_labelEmbeddings m, ← sector_integral_sq hu]
  calc
    _ = ∑ b : Fin 40 ↪ Fin (40 + m), ∫ y, markDensity (c := c) (j := j) u b y ∂dm (40 + m) := by
      rw [Finset.sum_congr rfl (fun b _ => markDensity_integral_eq (c := c) (j := j) hu b (labelHead m)),
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∫ y, ∑ b : Fin 40 ↪ Fin (40 + m), markDensity (c := c) (j := j) u b y ∂dm (40 + m) :=
      (integral_finsetSum _ fun b _ => markDensity_integrable hu b).symm
    _ = _ := integral_congr_ae (selected_markDensity_sum D v hj)


private theorem labelMark_join (m : ℕ) (a : Modes 40) (y : Modes m) :
    labelMark c j (labelHead m) (QG.Boson.Removal.join a y) ↔
      highSupport c j a.1 ∧ a.2 = (fun _ : Fin 40 => sc) := by
  simp only [labelMark, QG.Boson.Removal.join, labelHead, Function.Embedding.coeFn_mk,
    Function.comp_def, Fin.append_left]
  exact and_congr_right fun _ => funext_iff.symm

private theorem splitHigh_markDensity (u : x.H.E) (p : Forty) (m : ℕ) (y : Modes m) :
    ‖splitHigh x j u p m y.1 y.2‖ ^ 2 =
      (((40 + m).factorial : ℝ) / m.factorial) *
        markDensity (c := c) (j := j) (x.F.wave (40 + m) u) (labelHead m)
          (QG.Boson.Removal.join (p, fun _ => sc) y) := by
  by_cases hp : highSupport c j p
  · have hm : labelMark c j (labelHead m) (QG.Boson.Removal.join (p, fun _ => sc) y) :=
      (labelMark_join m _ _).2 ⟨hp, rfl⟩
    simp only [markDensity, hm, ite_true]
    simp only [splitHigh, hp, ite_true, QG.Boson.Removal.join, norm_mul, mul_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity :
        0 ≤ ((40 + m).factorial : ℝ) / m.factorial)]
  · have hm : ¬ labelMark c j (labelHead m) (QG.Boson.Removal.join (p, fun _ => sc) y) :=
      fun h => hp ((labelMark_join m _ _).1 h).1
    simp [splitHigh, hp, markDensity, hm]

private theorem splitHigh_sector_integral (u : x.H.E) (m : ℕ) :
    (∫ p : Forty, ∫ y : Modes m, ‖splitHigh x j u p m y.1 y.2‖ ^ 2 ∂dm m) =
      (((40 + m).factorial : ℝ) / m.factorial) *
        (∫ y, markDensity (c := c) (j := j) (x.F.wave (40 + m) u) (labelHead m) y
          ∂dm (40 + m)) := by
  let G := markDensity (c := c) (j := j) (x.F.wave (40 + m) u) (labelHead m)
  have hp : MeasurePreserving (joinEquiv 40 m) ((dm 40).prod (dm m)) (dm (40 + m)) := by
    simpa only [funext (joinEquiv_apply (d := 40) (n := m)), Function.uncurry_def] using
      join_preserving 40 m
  have hG : Integrable G (dm (40 + m)) := markDensity_integrable (x.F.valid _ u) _
  have hGj : Integrable (fun z : Modes 40 × Modes m => G (QG.Boson.Removal.join z.1 z.2)) ((dm 40).prod (dm m)) := by
    simpa only [Function.comp_def, joinEquiv_apply] using
      (hp.integrable_comp_emb (joinEquiv 40 m).measurableEmbedding).2 hG
  have hOuter : Integrable (fun a : Modes 40 => ∫ y, G (QG.Boson.Removal.join a y) ∂dm m) (dm 40) :=
    hGj.integral_prod_left
  have hSpins (p : Forty) :
      (∑ a : Spins 40, ∫ y, G (QG.Boson.Removal.join (p, a) y) ∂dm m) =
        ∫ y, G (QG.Boson.Removal.join (p, fun _ => sc) y) ∂dm m := by
    rw [Finset.sum_eq_single_of_mem (fun _ => sc) (Finset.mem_univ _)]
    intro a _ ha
    have hz (y : Modes m) : G (QG.Boson.Removal.join (p,a) y) = 0 :=
      ite_eq_right fun h => ha ((labelMark_join m _ _).1 h).2
    simp only [hz, integral_zero]
  calc
    _ = (((40 + m).factorial : ℝ) / m.factorial) *
        (∫ p : Forty, ∫ y : Modes m, G (QG.Boson.Removal.join (p, fun _ => sc) y) ∂dm m) := by
      simp_rw [splitHigh_markDensity (j := j) u, integral_const_mul]
      rfl
    _ = _ := by
      congr 1
      rw [← hp.integral_comp' G]
      simp only [joinEquiv_apply]
      rw [integral_prod _ hGj]
      change _ = ∫ a : Modes 40, (∫ y, G (QG.Boson.Removal.join a y) ∂dm m)
        ∂(volume : Measure Forty).prod Measure.count
      rw [integral_prod _ hOuter]
      simp only [integral_count, hSpins]

private def labelSectorMass (u : x.H.E) (m : ℕ) : ℝ :=
  (sectorInner (x.F.wave m u) (x.F.wave m u)).re

private theorem labelSectorMass_nonneg (u : x.H.E) (m : ℕ) : 0 ≤ labelSectorMass u m := by
  rw [labelSectorMass, ← sector_integral_sq (x.F.valid m u)]
  exact integral_nonneg (fun _ => sq_nonneg _)

private theorem labelSectorMass_hasSum (u : x.H.E) :
    HasSum (labelSectorMass u) (‖u‖ ^ 2) := by
  have h := Complex.reCLM.hasSum (x.F.inner u u)
  change HasSum (labelSectorMass u) (Complex.re ⟪u, u⟫_ℂ) at h
  have hnorm : Complex.re ⟪u, u⟫_ℂ = ‖u‖ ^ 2 := (norm_sq_eq_re_inner (𝕜 := ℂ) u).symm
  rwa [hnorm] at h

private theorem selected_sector_zero (D : Labels x j) (v : x.H.E) {n : ℕ} (hn : n < 40) :
    labelSectorMass (D.U v) n = 0 := by
  have hm (k : Shell n) (a : Spins n) : ¬ multiplier c j k a := by
    rintro ⟨b, -⟩
    have h := Fintype.card_le_of_injective b b.injective
    simp only [Fintype.card_fin] at h
    omega
  rw [labelSectorMass, ← sector_integral_sq (x.F.valid n (D.U v))]
  apply integral_eq_zero_of_ae
  have hs : ∀ᵐ y : Modes n ∂dm n,
      ∀ a, x.F.wave n (D.U v) y.1 a =
        if multiplier c j y.1 a then x.F.wave n v y.1 a else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (D.selects n v)
  filter_upwards [hs] with y hy
  simp [hy y.2, hm y.1 y.2]

private theorem selected_sector_integral (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j)
    (m : ℕ) :
    (∫ p : Forty, labelSectorMass (D.momentum v p) m) = labelSectorMass (D.U v) (40 + m) := by
  calc
    _ = ∫ p : Forty, ∫ y : Modes m, ‖splitHigh x j (D.U v) p m y.1 y.2‖ ^ 2 ∂dm m := by
      apply integral_congr_ae
      filter_upwards [(D.reads v).2.2 m] with p hp
      rw [labelSectorMass, ← sector_integral_sq (x.F.valid m (D.momentum v p))]
      apply integral_congr_ae
      have he : ∀ᵐ y : Modes m ∂dm m, x.F.wave m (D.momentum v p) y.1 = splitHigh x j (D.U v) p m y.1 :=
        Measure.quasiMeasurePreserving_fst.ae hp
      filter_upwards [he] with y hy
      rw [hy]
    _ = _ := (splitHigh_sector_integral (j := j) (D.U v) m).trans
      (selected_sector_count D v hj m)

/-- The labelled momentum norm is exactly the selected Fock norm once
the forty high bands are disjoint. -/
theorem labels_momentum_sq_eq_selected (D : Labels x j) (v : x.H.E) (hj : 2 ≤ j) :
    (∫ p, ‖D.momentum v p‖ ^ 2) = ‖D.U v‖ ^ 2 := by
  have hTail : HasSum (fun m => labelSectorMass (D.U v) (40 + m)) (‖D.U v‖ ^ 2) := by
    have hprefix : (∑ n ∈ Finset.range 40, labelSectorMass (D.U v) n) = 0 := by
      exact Finset.sum_eq_zero fun n hn => selected_sector_zero D v (Finset.mem_range.mp hn)
    have hsum : HasSum (fun m => labelSectorMass (D.U v) (m + 40)) (‖D.U v‖ ^ 2) :=
      (hasSum_nat_add_iff (f := labelSectorMass (D.U v)) 40).2 (by
        rw [hprefix, add_zero]
        exact labelSectorMass_hasSum (D.U v))
    simpa only [Nat.add_comm] using hsum
  have hInt (m : ℕ) : Integrable (fun p => labelSectorMass (D.momentum v p) m) volume := by
    simp only [labelSectorMass, QG.Scalar.Scattering.sectorInner_projected]
    exact ((x.F.number.P {(m : ℝ)}).comp_memLp' (D.reads v).2.1).integrable_norm_pow
      (by decide : (2 : ℕ) ≠ 0)
  have hIntSum : Summable (fun m => ∫ p, ‖labelSectorMass (D.momentum v p) m‖) := by
    simp_rw [Real.norm_of_nonneg (labelSectorMass_nonneg (D.momentum v _) _)]
    simpa only [selected_sector_integral D v hj] using hTail.summable
  calc
    _ = ∫ p, ∑' m, labelSectorMass (D.momentum v p) m := by
      simp_rw [(labelSectorMass_hasSum (D.momentum v _)).tsum_eq]
    _ = ∑' m, ∫ p, labelSectorMass (D.momentum v p) m :=
      (integral_tsum_of_summable_integral_norm hInt hIntSum).symm
    _ = _ := by
      simp_rw [selected_sector_integral D v hj]
      exact hTail.tsum_eq

/-- The pointwise sector multiplier defining the selection acts as a contraction. -/
theorem labels_selection_norm_le (D : Labels x j) (v : x.H.E) : ‖D.U v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← (labelSectorMass_hasSum (D.U v)).tsum_eq, ← (labelSectorMass_hasSum v).tsum_eq]
  apply (labelSectorMass_hasSum (D.U v)).summable.tsum_le_tsum _
    (labelSectorMass_hasSum v).summable
  intro n
  simp only [labelSectorMass, ← sector_integral_sq (x.F.valid n _)]
  apply integral_mono_ae
    ((sector_memLp (x.F.valid n (D.U v))).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
    ((sector_memLp (x.F.valid n v)).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0))
  have hs : ∀ᵐ y : Modes n ∂dm n,
      ∀ a, x.F.wave n (D.U v) y.1 a =
        if multiplier c j y.1 a then x.F.wave n v y.1 a else 0 :=
    Measure.quasiMeasurePreserving_fst.ae (D.selects n v)
  filter_upwards [hs] with y hy
  rw [hy]
  split_ifs
  · exact le_rfl
  · simp

end QG.Scalar.Laboratory
