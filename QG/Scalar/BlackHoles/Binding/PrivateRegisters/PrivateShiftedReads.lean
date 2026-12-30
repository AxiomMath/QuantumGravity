import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateMarkedLayout
import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

/-! Residual row reads for a symmetrized filling with optional secondary markers. -/

noncomputable section

open scoped Classical
open QG.ScalarModel QG.ScalarModel.BH QG.Canonical.MovingProduct

namespace QG.Scalar.Binding.PrivateShiftedReads

open private sharp_midpoint scale_ge from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellGeometry
open private boundaries bandSum_perm from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFilling
open private midpoint_error bandSum_append num_eq_sum num_append momentum_append
  from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCanonicalRow

variable {b : Radius} {p : Body.Calibration b} {c : Constants}

/-- The actual residual momenta in their three assembled blocks. -/
def residual {a : Cell} {t m : ℕ} (travel : Shell t) (hard : Shell a.hardCount) (u : Shell m) :
    Shell (t + (a.hardCount + m)) :=
  Fin.append travel (Fin.append hard u)

/-- The travel and inner spin strings are retained and the hard block is scalar. -/
def residualSpins (a : Cell) {t m : ℕ} (σtravel : Spins t) (σu : Spins m) :
    Spins (t + (a.hardCount + m)) :=
  Fin.append σtravel (Fin.append (fun _ : Fin a.hardCount => sc) σu)

/-- The shifted row and exact band reads on the actual residual. -/
structure Reads (p : Body.Calibration b) (c : Constants) {a : Cell} {t n l : ℕ}
    (travel : Shell t) (hard : Shell a.hardCount) (u : Shell (n+l))
    (q : Space3) (σtravel : Spins t) (σu : Spins (n+l)) : Prop where
  row : Body.row p c a.scale true true q (residual travel hard u) (residualSpins a σtravel σu)
  low : Body.bandSum c (residual travel hard u) (Body.low a.scale) = Body.energy c travel
  filling : Body.bandSum c (residual travel hard u) (Body.filling a.scale) =
    Body.bandSum c u (Body.filling a.scale)
  hardEnergy : Body.bandSum c (residual travel hard u) (Body.hardBand a.scale) = Body.energy c hard
  hardCount : Body.num c (residual travel hard u) (Body.hardBand a.scale) = a.hardCount
  secondaryCount : Body.num c (residual travel hard u) {h | Body.secondMarker a.scale h} = l
  price : Body.price p c a.scale true (residual travel hard u) =
    Body.charge p true (a.scale * Body.bandSum c u (Body.filling a.scale)) + Body.energy c travel

private theorem inner_reads {a : Cell} {n l : ℕ} {C τ : ℝ}
    {u : Shell (n+l)} {σu : Spins (n+l)} (hb : MovingFilling.Bands p a)
    (hinner : PrivateMarkedLayout.inner p c a C τ (n := n) l u σu) :
    (∀ i, frequency c (u i) ∈ Body.filling a.scale ∨
      (σu i = sc ∧ Body.secondMarker a.scale (frequency c (u i)))) ∧
    Body.num c u {h | Body.secondMarker a.scale h} = l ∧
    |Body.charge p true (a.scale * Body.bandSum c u (Body.filling a.scale)) - a.mid| ≤
      C * a.scale ^ (-5 / 3 + 2 * τ : ℝ) := by
  obtain ⟨_, π, f, w, σf, σw, huf, hσuf, hbase, _, hw, hσw, _⟩ := hinner
  obtain ⟨hf, _, _, hcharge, _⟩ := hbase
  have hsf := (boundaries p hb).2.1
  let S : Set ℝ := {h | Body.secondMarker a.scale h}
  have hfS (i : Fin n) : frequency c (f i) ∉ S := by
    intro h
    change Body.secondMarker a.scale (frequency c (f i)) at h
    linarith only [(abs_le.mp h).2, (hf i).1, hsf]
  have hwF (i : Fin l) : frequency c (w i) ∉ Body.filling a.scale := by
    intro h
    linarith only [(abs_le.mp (hw i)).2, h.1, hsf]
  have hwS (i : Fin l) : frequency c (w i) ∈ S := hw i
  have hcount : Body.num c (u ∘ π) S = Body.num c u S := by
    simp only [num_eq_sum]
    exact Equiv.sum_comp π (fun i => if frequency c (u i) ∈ S then (1 : ℕ) else 0)
  have hD : Body.bandSum c u (Body.filling a.scale) = Body.energy c f := by
    rw [← bandSum_perm c u (Body.filling a.scale) π, huf, bandSum_append]
    simp [Body.bandSum, Body.energy, hf, hwF]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    obtain ⟨j, rfl⟩ := π.surjective i
    change frequency c ((u ∘ π) j) ∈ Body.filling a.scale ∨
      ((σu ∘ π) j = sc ∧ Body.secondMarker a.scale (frequency c ((u ∘ π) j)))
    rw [huf, hσuf]
    refine Fin.addCases ?fill ?secondary j
    case fill =>
      intro i
      exact Or.inl (by simpa only [Fin.append_left] using hf i)
    case secondary =>
      intro i
      exact Or.inr (by simpa only [Fin.append_right] using And.intro (hσw i) (hw i))
  · change Body.num c u S = l
    rw [← hcount, huf, num_append]
    simp [num_eq_sum, hfS, hwS]
  · rw [hD]
    exact hcharge

/-- The admitted centre momentum uses the actual inner shell and the separated
primary momentum. The row reads preserve the filling-band charge of that shell. -/
theorem ordered_reads {a : Cell} {t n l first : ℕ} {C τ : ℝ}
    {travel : Shell t} {hard : Shell a.hardCount} {u : Shell (n+l)}
    {σu : Spins (n+l)} {q : Space3}
    (h10 : 10 ≤ a.scaleIndex) (hfirst : first ≤ a.scaleIndex) (hband : a.band.Nonempty)
    (hb : MovingFilling.Bands p a) (hC : 0 ≤ C) (hτ : τ ≤ 1 / 2048)
    (hfloor : 2 + C ≤ a.scale ^ (1 / 10 : ℝ))
    (hcell : a.enlarged (Body.energy c hard)
      (Body.momentum c hard + (Body.momentum c u + q)) t travel c)
    (hleg : ∀ i, frequency c (hard i) / Body.energy c hard ∈ Set.Ioo (1 / 10 : ℝ) (15 / 100))
    (hinner : PrivateMarkedLayout.inner p c a C τ (n := n) l u σu)
    (hn : (n : ℝ) ≤ a.scale ^ 3)
    (hq : ‖q‖ ≤ a.scale ^ (-1 + τ : ℝ))
    (σtravel : Spins t) :
    Reads p c (n := n) (l := l) travel hard u q σtravel σu := by
  obtain ⟨husupport, hucount, hcharge⟩ := inner_reads hb hinner
  have hl := hinner.1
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
  have huL i : frequency c (u i) ∉ Body.low a.scale := by
    intro h
    rcases husupport i with hf | ⟨_, hs⟩
    · exact (not_lt_of_ge (h.2.trans' hf.1)) hlf
    · linarith only [(abs_le.mp hs).1, h.2, hs₀]
  have huH i : frequency c (u i) ∉ Body.hardBand a.scale := by
    intro h
    rcases husupport i with hf | ⟨_, hs⟩
    · exact (not_lt_of_ge (hf.2.trans hfh.le)) h.1
    · linarith only [(abs_le.mp hs).2, h.1, hsh]
  have hL : Body.bandSum c (residual travel hard u) (Body.low a.scale) = Body.energy c travel := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, Body.energy, hlow, fun i => (hhard i).2, huL]
  have hF : Body.bandSum c (residual travel hard u) (Body.filling a.scale) =
      Body.bandSum c u (Body.filling a.scale) := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, hlF, hhF]
  have hH : Body.bandSum c (residual travel hard u) (Body.hardBand a.scale) = Body.energy c hard := by
    simp only [residual, bandSum_append]
    simp [Body.bandSum, Body.energy, hlH, fun i => (hhard i).1, huH]
  have hN : Body.num c (residual travel hard u) (Body.hardBand a.scale) = a.hardCount := by
    simp only [residual, num_append]
    simp only [num_eq_sum]
    simp [hlH, fun i => (hhard i).1, huH]
  have hS : Body.num c (residual travel hard u) {h | Body.secondMarker a.scale h} = l := by
    simp only [residual, num_append, hucount]
    simp [num_eq_sum, hlS, hhS]
  let f := Body.charge p true (a.scale * Body.bandSum c u (Body.filling a.scale))
  have hprice : Body.price p c a.scale true (residual travel hard u) = f + Body.energy c travel := by
    simp only [Body.price, hL, hF, ite_true, f]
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
  have ht : (t : ℝ) ≤ 512 * a.scale ^ 3 := by
    have h := pow_le_pow_left₀ (zero_le_one.trans hR₁) hR 3
    exact hcell.2.2.2.2.2.1.trans (by simpa only [mul_pow, show (8 : ℝ) ^ 3 = 512 by norm_num] using h)
  have hlR : (l : ℝ) ≤ 3 := by exact_mod_cast (show l ≤ 3 by omega)
  have hA3 : 1 ≤ a.scale ^ 3 := one_le_pow₀ ha₁
  have hA4 : 10000 * a.scale ^ 3 ≤ a.scale ^ 4 := by
    rw [pow_succ, mul_comm (10000 : ℝ)]
    exact mul_le_mul_of_nonneg_left ha (by positivity)
  have hA45 : a.scale ^ 4 ≤ a.scale ^ 5 := pow_le_pow_right₀ ha₁ (by decide)
  have hcount : ((t + (a.hardCount + (n+l)) : ℕ) : ℝ) + 3 ≤ a.scale ^ 5 := by
    push_cast
    linarith only [ht, hn, hlR, hcountHard', hA3, hA4, hA45]
  have htotal : ‖q + Body.momentum c (residual travel hard u)‖ ≤ a.scale / 50 := by
    rw [residual, momentum_append, momentum_append,
      show q + (Body.momentum c travel + (Body.momentum c hard + Body.momentum c u)) =
        Body.momentum c hard + (Body.momentum c u + q) + Body.momentum c travel by abel]
    linarith only [hcell.2.2.1, hR, hb.scale]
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
  refine ⟨hq', hcount, htotal, hcloseScale, ?_, ?_, hcountHard, htravel, hcloseHard⟩
  · intro i
    refine Fin.addCases ?travelLeg ?rest i
    case travelLeg =>
      intro j
      exact Or.inl (by simpa only [residual, Fin.append_left] using hlow j)
    case rest =>
      intro j
      simp only [residual, residualSpins, Fin.append_right]
      refine Fin.addCases ?hardLeg ?innerLeg j
      case hardLeg =>
        intro k
        simp only [Fin.append_left]
        exact Or.inr (Or.inr ⟨trivial, Or.inl (hhard k).1⟩)
      case innerLeg =>
        intro k
        simp only [Fin.append_right]
        rcases husupport k with hf | ⟨hspin, hs⟩
        · exact Or.inr (Or.inl hf)
        · exact Or.inr (Or.inr ⟨hspin, Or.inr ⟨trivial, hs⟩⟩)
  · rcases hl with hthree | hzero
    · exact Or.inr ⟨trivial, hthree⟩
    · exact Or.inl hzero


end QG.Scalar.Binding.PrivateShiftedReads
