import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFillingFamilies

/-! The residual of an ordered moving tuple satisfies the frozen shifted hard row. -/

noncomputable section

open Filter
open scoped BigOperators Classical Topology
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.MovingCanonicalRow

open private sharp_midpoint scale_ge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private mid_pos boundaries from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

variable {b : Radius} {p : Body.Calibration b} {c : Constants}

private theorem midpoint_error {a : Cell} (ha : 10 ≤ a.scaleIndex) :
    |a.mid - a.scale| ≤ 3 * a.scale ^ (3 / 4 : ℝ) := by
  let m : ℝ := a.scaleIndex
  let t : ℝ := a.mid ^ (1 / 4 : ℝ)
  have hm : 10 ≤ m := by
    dsimp [m]
    exact_mod_cast ha
  have ht : 0 ≤ t := Real.rpow_nonneg (mid_pos a).le _
  have hround := MovingFilling.midpoint_rounding a (show 0 < a.scaleIndex by omega)
  change m - 1 / 2 < t ∧ t ≤ m + 1 / 2 at hround
  have hdiff : |t - m| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hround.1], by linarith [hround.2]⟩
  have hupper : t ≤ (11 / 10 : ℝ) * m := by linarith [hround.2]
  have hsum : t + m ≤ (21 / 10 : ℝ) * m := by linarith
  have hsquare : t ^ 2 + m ^ 2 ≤ (221 / 100 : ℝ) * m ^ 2 := by
    have h := pow_le_pow_left₀ ht hupper 2
    nlinarith only [h]
  have ht4 : t ^ 4 = a.mid := by
    dsimp [t]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (mid_pos a).le]
    norm_num
  have hscale : a.scale = m ^ 4 := rfl
  have hpower : a.scale ^ (3 / 4 : ℝ) = m ^ 3 := by
    rw [hscale, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ m)]
    norm_num [Real.rpow_natCast]
  rw [hpower, ← ht4, hscale, show t ^ 4 - m ^ 4 = (t - m) * (t + m) * (t ^ 2 + m ^ 2) by ring,
    abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ t + m),
    abs_of_nonneg (by positivity : 0 ≤ t ^ 2 + m ^ 2)]
  calc
    _ ≤ (1 / 2 : ℝ) * ((21 / 10 : ℝ) * m) * ((221 / 100 : ℝ) * m ^ 2) := by
      have hm₀ : 0 ≤ m := by linarith
      gcongr
    _ ≤ 3 * m ^ 3 := by nlinarith only [show 0 ≤ m ^ 3 by positivity]

/-- One scale-index floor absorbs the charge and mesh errors for every admitted cell. -/
theorem uniform_floor (C : ℝ) :
    ∃ first : ℕ, 10 ≤ first ∧ ∀ a : Cell, first ≤ a.scaleIndex →
      2 + C ≤ a.scale ^ (1 / 10 : ℝ) := by
  have hs : Tendsto QG.Canonical.BindingRanges.scale atTop atTop :=
    (tendsto_pow_atTop (n := 4) (by decide)).comp tendsto_natCast_atTop_atTop
  have h := ((tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).comp hs)
    |>.eventually_ge_atTop (2 + C)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  exact ⟨max 10 N, le_max_left _ _, fun a ha => hN a.scaleIndex ((le_max_right 10 N).trans ha)⟩

private theorem bandSum_append {n l : ℕ} (u : Shell n) (v : Shell l) (I : Set ℝ) :
    Body.bandSum c (Fin.append u v) I = Body.bandSum c u I + Body.bandSum c v I := by
  simp [Body.bandSum, Fin.sum_univ_add]

private theorem num_eq_sum {n : ℕ} (k : Shell n) (I : Set ℝ) :
    Body.num c k I = ∑ i, if frequency c (k i) ∈ I then 1 else 0 := by
  simp [Body.num]

private theorem num_append {n l : ℕ} (u : Shell n) (v : Shell l) (I : Set ℝ) :
    Body.num c (Fin.append u v) I = Body.num c u I + Body.num c v I := by
  simp only [num_eq_sum, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private theorem momentum_append {n l : ℕ} (u : Shell n) (v : Shell l) :
    Body.momentum c (Fin.append u v) = Body.momentum c u + Body.momentum c v := by
  simp [Body.momentum, Fin.sum_univ_add, smul_add]

/-- The residual keeps travel, hard, filling and secondary legs in that order. -/
def residual {a : Cell} {n : ℕ} (travel : Shell n) (hard : Shell a.hardCount)
    (fill : Shell (a.scaleIndex ^ 8 * 2)) (secondary : Shell 3) :
    Shell (n + (a.hardCount + (a.scaleIndex ^ 8 * 2 + 3))) :=
  Fin.append travel (Fin.append hard (Fin.append fill secondary))

/-- The added legs are scalar. The travelling spin configuration is preserved. -/
def residualSpins (a : Cell) {n : ℕ} (σ : Spins n) :
    Spins (n + (a.hardCount + (a.scaleIndex ^ 8 * 2 + 3))) :=
  Fin.append σ (fun _ => sc)

/-- The literal row test and the exact residual reads used by marker attachment. -/
structure Reads (p : Body.Calibration b) (c : Constants) {a : Cell} {n : ℕ}
    (travel : Shell n) (hard : Shell a.hardCount)
    (fill : Shell (a.scaleIndex ^ 8 * 2)) (secondary : Shell 3)
    (q : Space3) (σ : Spins n) : Prop where
  row : Body.row p c a.scale true true q (residual travel hard fill secondary) (residualSpins a σ)
  low : Body.bandSum c (residual travel hard fill secondary) (Body.low a.scale) = Body.energy c travel
  filling : Body.bandSum c (residual travel hard fill secondary) (Body.filling a.scale) =
    Body.energy c fill
  hardEnergy : Body.bandSum c (residual travel hard fill secondary) (Body.hardBand a.scale) =
    Body.energy c hard
  hardCount : Body.num c (residual travel hard fill secondary) (Body.hardBand a.scale) = a.hardCount
  secondaryCount : Body.num c (residual travel hard fill secondary) {h | Body.secondMarker a.scale h} = 3
  price : Body.price p c a.scale true (residual travel hard fill secondary) =
    Body.charge p true (a.scale * Body.energy c fill) + Body.energy c travel

/-- The admitted centre momentum includes the separated primary triple.
The normalized hard frequencies and the filling charge produce the frozen shifted row. -/
theorem ordered_reads {a : Cell} {n first : ℕ} {C τ : ℝ}
    {travel : Shell n} {hard : Shell a.hardCount} {fill : Shell (a.scaleIndex ^ 8 * 2)}
    {secondary : Shell 3} {q : Space3}
    (h10 : 10 ≤ a.scaleIndex) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hb : MovingFilling.Bands p a) (hC : 0 ≤ C) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.scale ^ (1 / 10 : ℝ))
    (hcell : a.enlarged (Body.energy c hard)
      (Body.momentum c hard + (Body.momentum c fill + q + Body.momentum c secondary)) n travel c)
    (hleg : ∀ i, frequency c (hard i) / Body.energy c hard ∈ Set.Ioo (1 / 10 : ℝ) (15 / 100))
    (hfill : ∀ i, frequency c (fill i) ∈ Body.filling a.scale)
    (hsec : ∀ i, Body.secondMarker a.scale (frequency c (secondary i)))
    (hq : ‖q‖ ≤ a.scale ^ (-1 + τ : ℝ))
    (hcharge : |Body.charge p true (a.scale * Body.energy c fill) - a.mid| ≤
      C * a.scale ^ (-5 / 3 + 2 * τ : ℝ))
    (σ : Spins n) :
    Reads p c travel hard fill secondary q σ := by
  have hfibre := Cell.fibreDomain_of_enlarged hfirst hband hcell
  have hhard i := MovingCellGeometry.hardLeg_bands h10 hfibre (hleg i)
  obtain ⟨hlf, hsf, _, _⟩ := boundaries p hb
  have hfh := hb.fillingHard
  have hfillWidth := hb.fillingInterior.1.trans hb.fillingInterior.2
  have hsh := hsf.trans (hfillWidth.trans hfh)
  have hlh := hlf.trans (hfillWidth.trans hfh)
  have hs₀ := hb.lowSecond
  have hlow i := (hcell.2.2.2.2.2.2 i).1
  have hlF i : frequency c (travel i) ∉ Body.filling a.scale :=
    fun h => (not_lt_of_ge h.1) ((hlow i).2.trans_lt hlf)
  have hlH i : frequency c (travel i) ∉ Body.hardBand a.scale :=
    fun h => (not_lt_of_ge ((hlow i).2.trans hlh.le)) h.1
  have hlS i : ¬Body.secondMarker a.scale (frequency c (travel i)) := by
    intro h
    linarith only [(abs_le.mp h).1, (hlow i).2, hs₀]
  have hhF i : frequency c (hard i) ∉ Body.filling a.scale :=
    fun h => (not_lt_of_ge (h.2.trans hfh.le)) (hhard i).1.1
  have hhS i : ¬Body.secondMarker a.scale (frequency c (hard i)) := by
    intro h
    linarith only [(abs_le.mp h).2, (hhard i).1.1, hsh]
  have hfL i : frequency c (fill i) ∉ Body.low a.scale :=
    fun h => (not_lt_of_ge (h.2.trans' (hfill i).1)) hlf
  have hfH i : frequency c (fill i) ∉ Body.hardBand a.scale :=
    fun h => (not_lt_of_ge ((hfill i).2.trans hfh.le)) h.1
  have hfS i : ¬Body.secondMarker a.scale (frequency c (fill i)) := by
    intro h
    linarith only [(abs_le.mp h).2, (hfill i).1, hsf]
  have hsL i : frequency c (secondary i) ∉ Body.low a.scale := by
    intro h
    linarith only [(abs_le.mp (hsec i)).1, h.2, hs₀]
  have hsF i : frequency c (secondary i) ∉ Body.filling a.scale := by
    intro h
    linarith only [(abs_le.mp (hsec i)).2, h.1, hsf]
  have hsH i : frequency c (secondary i) ∉ Body.hardBand a.scale := by
    intro h
    linarith only [(abs_le.mp (hsec i)).2, h.1, hsh]
  have hL : Body.bandSum c (residual travel hard fill secondary) (Body.low a.scale) =
      Body.energy c travel := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, Body.energy, hlow,
      fun i => (hhard i).2, hfL, hsL]
  have hF : Body.bandSum c (residual travel hard fill secondary) (Body.filling a.scale) =
      Body.energy c fill := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, Body.energy, hlF, hhF, hfill, hsF]
  have hH : Body.bandSum c (residual travel hard fill secondary) (Body.hardBand a.scale) =
      Body.energy c hard := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, Body.energy, hlH,
      fun i => (hhard i).1, hfH, hsH]
  have hN : Body.num c (residual travel hard fill secondary) (Body.hardBand a.scale) =
      a.hardCount := by
    simp only [residual, num_append]
    simp only [num_eq_sum]
    simp [hlH, fun i => (hhard i).1, hfH, hsH]
  have hS : Body.num c (residual travel hard fill secondary) {h | Body.secondMarker a.scale h} =
      3 := by
    simp only [residual, num_append]
    simp only [num_eq_sum]
    simp [hlS, hhS, hfS, hsec]
  have hprice : Body.price p c a.scale true (residual travel hard fill secondary) =
      Body.charge p true (a.scale * Body.energy c fill) + Body.energy c travel := by
    simp only [Body.price, hL, hF, ite_true]
  refine ⟨?_, hL, hF, hH, hN, hS, hprice⟩
  have ha := scale_ge h10
  have ha₁ : 1 ≤ a.scale := by linarith
  have hR₁ : 1 ≤ r a.dyad := one_le_pow₀ (by norm_num)
  have hR : r a.dyad ≤ 8 * a.scale := by
    linarith [(MovingFillingFamilies.midpoint_bounds a).1, (sharp_midpoint h10).2]
  have htravel : Body.energy c travel ≤ 2 * a.scale := by
    linarith only [hcell.2.2.2.2.1, hR, hb.scale]
  have hq' : ‖q‖ ≤ a.scale ^ (-7 / 8 : ℝ) :=
    hq.trans (Real.rpow_le_rpow_of_exponent_le ha₁ (by linarith))
  have hcountHard : a.hardCount = 8 ∨ a.hardCount = 9 := by
    cases h : a.parity <;> simp [Cell.hardCount, h]
  have hcountHard' : (a.hardCount : ℝ) ≤ 9 := by
    rcases hcountHard with h | h <;> rw [h] <;> norm_num
  have hn : (n : ℝ) ≤ 512 * a.scale ^ 3 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hR₁) hR 3
    exact hcell.2.2.2.2.2.1.trans (by simpa only [mul_pow, show (8 : ℝ) ^ 3 = 512 by norm_num] using h)
  have hfillCount : (a.scaleIndex : ℝ) ^ 8 = a.scale ^ 2 := by
    change (a.scaleIndex : ℝ) ^ 8 = ((a.scaleIndex : ℝ) ^ 4) ^ 2
    ring
  have hA23 : a.scale ^ 2 ≤ a.scale ^ 3 := pow_le_pow_right₀ ha₁ (by decide)
  have hA3 : 1 ≤ a.scale ^ 3 := one_le_pow₀ ha₁
  have hA4 : 10000 * a.scale ^ 3 ≤ a.scale ^ 4 := by
    rw [pow_succ, mul_comm (10000 : ℝ)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hA45 : a.scale ^ 4 ≤ a.scale ^ 5 := pow_le_pow_right₀ ha₁ (by decide)
  have hcount : ((n + (a.hardCount + (a.scaleIndex ^ 8 * 2 + 3)) : ℕ) : ℝ) + 3 ≤
      a.scale ^ 5 := by
    push_cast
    rw [hfillCount]
    linarith only [hn, hcountHard', hA23, hA3, hA4, hA45]
  have htotal : ‖q + Body.momentum c (residual travel hard fill secondary)‖ ≤ a.scale / 50 := by
    rw [residual, momentum_append, momentum_append, momentum_append,
      show q + (Body.momentum c travel + (Body.momentum c hard +
        (Body.momentum c fill + Body.momentum c secondary))) =
        Body.momentum c hard + (Body.momentum c fill + q + Body.momentum c secondary) +
          Body.momentum c travel by abel]
    linarith only [hcell.2.2.1, hR, hb.scale]
  let f := Body.charge p true (a.scale * Body.energy c fill)
  have hcharge' : |f - a.mid| ≤ C := hcharge.trans <| by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (Real.rpow_le_one_of_one_le_of_nonpos ha₁ (show (-5 / 3 + 2 * τ : ℝ) ≤ 0 by linarith)) hC
  have hmesh : |Body.energy c hard - a.mid| ≤ 2 := by
    have h₁ := Real.rpow_le_one_of_one_le_of_nonpos hR₁ (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
    have h₂ := Real.rpow_le_one_of_one_le_of_nonpos hR₁ (show (-2 : ℝ) ≤ 0 by norm_num)
    linarith only [hcell.2.1, h₁, h₂]
  have hcloseHard : |Body.energy c hard - f| ≤ a.scale ^ (1 / 10 : ℝ) := by
    calc
      _ = |(Body.energy c hard - a.mid) - (f - a.mid)| := by
        congr 1
        ring
      _ ≤ |Body.energy c hard - a.mid| + |f - a.mid| := abs_sub _ _
      _ ≤ 2 + C := add_le_add hmesh hcharge'
      _ ≤ _ := hfloor
  have hcloseScale : |f - a.scale| ≤ 8 * a.scale ^ (3 / 4 : ℝ) := by
    have hpow := Real.rpow_le_rpow_of_exponent_le ha₁ (show (1 / 10 : ℝ) ≤ 3 / 4 by norm_num)
    calc
      _ = |(f - a.mid) + (a.mid - a.scale)| := by
        congr 1
        ring
      _ ≤ |f - a.mid| + |a.mid - a.scale| := abs_add_le ..
      _ ≤ _ := by linarith only [hcharge', midpoint_error h10, hfloor, hpow,
        Real.rpow_nonneg hb.scale.le (3 / 4 : ℝ)]
  unfold Body.row
  simp only [ite_true, hL, hH, hN, hS, hprice, add_sub_cancel_right]
  refine ⟨hq', hcount, htotal, hcloseScale, ?_, Or.inr ⟨trivial, trivial⟩,
    hcountHard, htravel, hcloseHard⟩
  intro i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · exact Or.inl (by simpa [residual] using hlow j)
  · refine Fin.addCases (fun j => ?_) (fun j => ?_) j
    · exact Or.inr (Or.inr ⟨by simp [residualSpins], Or.inl (by simpa [residual] using (hhard j).1)⟩)
    · refine Fin.addCases (fun l => ?_) (fun l => ?_) j
      · exact Or.inr (Or.inl (by simpa [residual] using hfill l))
      · exact Or.inr (Or.inr ⟨by simp [residualSpins], Or.inr ⟨trivial, by simpa [residual] using hsec l⟩⟩)

open private index positioned_masks positioned_reads fillingEnergy fillingMomentum
  primaryMomentum secondaryMomentum momentum_split momentum_perm bandSum_perm
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling

/-- The filling block followed by the primary and secondary triples, before
applying a permutation witnessing the filling event. -/
def fillingIndex (a : Cell) :
    (Fin (a.scaleIndex ^ 8 * 2) ⊕ (Fin 3 ⊕ Fin 3)) ≃ Fin (MovingFilling.size a) :=
  (Equiv.sumCongr finProdFinEquiv.symm (Equiv.refl _)).trans (index a)

/-- A labeling of the actual filling sample yields the separated marker
and the literal shifted row with the original filling energy read. -/
theorem event_reads {a : Cell} {n first : ℕ} {C τ : ℝ} {V : Set ℝ}
    {travel : Shell n} {hard : Shell a.hardCount} {k : Shell (MovingFilling.size a)}
    (h10 : 10 ≤ a.scaleIndex) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hb : MovingFilling.Bands p a) (hC : 0 ≤ C) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.scale ^ (1 / 10 : ℝ))
    (hcell : a.enlarged (Body.energy c hard) (Body.momentum c hard + Body.momentum c k) n travel c)
    (hleg : ∀ i, frequency c (hard i) / Body.energy c hard ∈ Set.Ioo (1 / 10 : ℝ) (15 / 100))
    (hV : V ⊆ MovingFilling.energyWindow p a C τ)
    (hk : k ∈ MovingFilling.event c a C τ V) (σ : Spins n) :
    ∃ π : Equiv.Perm (Fin (MovingFilling.size a)),
      let idx := (fillingIndex a).trans π
      let fill := fun i => k (idx (.inl i))
      let primary := fun i => k (idx (.inr (.inl i)))
      let secondary := fun i => k (idx (.inr (.inr i)))
      (∀ i, Body.marker a.scale true (frequency c (primary i)) ≠ 0) ∧
      Body.energy c fill = Body.bandSum c k (Body.filling a.scale) ∧
      Body.energy c fill ∈ V ∧
      Reads p c travel hard fill secondary (Body.momentum c primary) σ := by
  obtain ⟨π, hk⟩ := hk
  obtain ⟨hpos, hbin, _, hprimary, _, _⟩ := hk
  let ordered := k ∘ π
  let idx := (fillingIndex a).trans π
  let fill : Shell (a.scaleIndex ^ 8 * 2) := fun i => k (idx (.inl i))
  let primary : Shell 3 := fun i => k (idx (.inr (.inl i)))
  let secondary : Shell 3 := fun i => k (idx (.inr (.inr i)))
  let e : Fin (a.scaleIndex ^ 8) × Fin 2 ≃ Fin (a.scaleIndex ^ 8 * 2) := finProdFinEquiv
  have hfillAt (i : Fin (a.scaleIndex ^ 8 * 2)) :
      fill i = ordered (index a (.inl (e.symm i))) := rfl
  have hfillEnergy : Body.energy c fill = fillingEnergy c a ordered := by
    simp only [Body.energy, hfillAt, fillingEnergy]
    exact e.symm.sum_comp (fun i => frequency c (ordered (index a (.inl i))))
  have hfillMomentum : Body.momentum c fill = fillingMomentum c a ordered := by
    simp only [Body.momentum, hfillAt, fillingMomentum]
    exact congrArg (c.length • ·) (e.symm.sum_comp (fun i => ordered (index a (.inl i))))
  have hmomentum : Body.momentum c k =
      Body.momentum c fill + Body.momentum c primary + Body.momentum c secondary := by
    calc
      _ = Body.momentum c ordered := (momentum_perm c k π).symm
      _ = Body.momentum c fill + (Body.momentum c primary + Body.momentum c secondary) := by
        rw [hfillMomentum]
        exact momentum_split c a ordered
      _ = _ := (add_assoc _ _ _).symm
  have hm := positioned_masks p c hb hpos
  have hD : Body.energy c fill = Body.bandSum c k (Body.filling a.scale) :=
    hfillEnergy.trans ((positioned_reads p c hb hpos).1.symm.trans (bandSum_perm c k _ π))
  have hmem : Body.energy c fill ∈ V := hfillEnergy.symm ▸ hbin
  have hprim (i : Fin 3) : Body.marker a.scale true (frequency c (primary i)) ≠ 0 :=
    (hm (.inr (.inl i))).2.1.mpr trivial
  have hfill (i : Fin (a.scaleIndex ^ 8 * 2)) : frequency c (fill i) ∈ Body.filling a.scale :=
    (hm (.inl (e.symm i))).1.mpr trivial
  have hsec (i : Fin 3) : Body.secondMarker a.scale (frequency c (secondary i)) :=
    (hm (.inr (.inr i))).2.2.1.mpr trivial
  rw [hmomentum] at hcell
  exact ⟨π, hprim, hD, hmem, ordered_reads h10 hfirst hband hb hC hτ hfloor hcell hleg hfill hsec
    hprimary.le (hV hmem).2.2.le σ⟩

end QG.Scalar.Binding.MovingCanonicalRow
