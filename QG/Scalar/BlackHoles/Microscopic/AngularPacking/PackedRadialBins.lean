import QG.ScalarModel.BlackHoles.Carrier
import QG.Canonical.BlackHoles.ClockChart
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! The equal radial bins, restricted columns and outgoing pulses in
Volume V's live clock-shape map. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open scoped Topology InnerProductSpace ComplexConjugate

namespace QG.Scalar.Microscopic
namespace PackedRadialBins

/-- The radial resolution of the clock-shape map. -/
def resolution (s : IdleLaw.Setting) : ℝ := r s.1 ^ (-1 / 2 : ℝ)

private theorem resolution_pos (s : IdleLaw.Setting) : 0 < resolution s := by
  unfold resolution r
  positivity

/-- A ceiling partition needs at least one target width in the radial window. -/
def Margin (s : IdleLaw.Setting) : Prop := 1 ≤ (3 * reserve s / 2) / resolution s

def bins (s : IdleLaw.Setting) : ℕ := ⌈(3 * reserve s / 2) / resolution s⌉₊

def width (s : IdleLaw.Setting) : ℝ := (3 * reserve s / 2) / bins s

def interval (s : IdleLaw.Setting) (j : Fin (bins s)) : Set ℝ :=
  Ico (reserve s / 2 + j.val * width s) (reserve s / 2 + (j.val + 1 : ℝ) * width s)

def center (s : IdleLaw.Setting) (j : Fin (bins s)) : ℝ :=
  reserve s / 2 + (j.val + 1 / 2 : ℝ) * width s

theorem reserve_pos {s : IdleLaw.Setting} (h : Margin s) : 0 < reserve s := by
  have hlen := (le_div_iff₀ (resolution_pos s)).mp h
  linarith [resolution_pos s]

theorem small {s : IdleLaw.Setting} (h : Margin s) :
    width s ∈ Icc (resolution s / 2) (resolution s) ∧
      (bins s : ℝ) * width s = 3 * reserve s / 2 := by
  have hδ := resolution_pos s
  have hceil : (3 * reserve s / 2) / resolution s ≤ (bins s : ℝ) := Nat.le_ceil _
  have hbins : 0 < (bins s : ℝ) := by linarith [show 1 ≤ (3 * reserve s / 2) / resolution s from h]
  have hnonneg : 0 ≤ (3 * reserve s / 2) / resolution s :=
    zero_le_one.trans h
  have hupper : (bins s : ℝ) ≤ (3 * reserve s / 2) / resolution s * 2 := by
    have hlt := Nat.ceil_lt_add_one hnonneg
    change (bins s : ℝ) < (3 * reserve s / 2) / resolution s + 1 at hlt
    linarith [show 1 ≤ (3 * reserve s / 2) / resolution s from h]
  have hupper' := (le_div_iff₀ hδ).mp
    (show (bins s : ℝ) ≤ ((3 * reserve s / 2) * 2) / resolution s by
      rwa [mul_div_right_comm])
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · apply (le_div_iff₀ hbins).mpr
    linarith only [hupper']
  · apply (div_le_iff₀ hbins).mpr
    simpa only [mul_comm] using (div_le_iff₀ hδ).mp hceil
  · unfold width
    exact mul_div_cancel₀ _ hbins.ne'

theorem width_pos {s : IdleLaw.Setting} (h : Margin s) : 0 < width s :=
  (half_pos (resolution_pos s)).trans_le (small h).1.1

theorem interval_subset_positive {s : IdleLaw.Setting} (h : Margin s) (j : Fin (bins s)) :
    interval s j ⊆ Ioi 0 := by
  intro x hx
  have hj : 0 ≤ (j.val : ℝ) * width s := mul_nonneg (Nat.cast_nonneg _) (width_pos h).le
  exact (show 0 < reserve s / 2 + j.val * width s by linarith [reserve_pos h]).trans_le hx.1

theorem disjoint_intervals {s : IdleLaw.Setting} (h : Margin s) :
    Pairwise (fun j k : Fin (bins s) => Disjoint (interval s j) (interval s k)) := by
  intro j k hjk
  have ordered {i j : Fin (bins s)} (hij : i < j) :
      Disjoint (interval s i) (interval s j) := by
    apply disjoint_left.mpr
    intro x hi hj
    have hcast : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast (Nat.succ_le_of_lt hij)
    have hle := mul_le_mul_of_nonneg_right hcast (width_pos h).le
    exact (not_lt_of_ge (hj.1.trans' (add_le_add_right hle _))) hi.2
  rcases lt_or_gt_of_ne hjk with hlt | hgt
  · exact ordered hlt
  · exact (ordered hgt).symm

theorem union_intervals {s : IdleLaw.Setting} (h : Margin s) :
    (⋃ j : Fin (bins s), interval s j) = Ico (reserve s / 2) (2 * reserve s) := by
  have hw := width_pos h
  have htotal := (small h).2
  ext x
  constructor
  · intro hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx
    have hleft := mul_nonneg (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ)) hw.le
    have hcast : (j.val : ℝ) + 1 ≤ bins s := by exact_mod_cast (Nat.succ_le_of_lt j.isLt)
    have hright := mul_le_mul_of_nonneg_right hcast hw.le
    exact ⟨by linarith only [hj.1, hleft], by linarith only [hj.2, hright, htotal]⟩
  · intro hx
    let t := (x - reserve s / 2) / width s
    have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hx.1) hw.le
    have hlt : t < bins s := (div_lt_iff₀ hw).mpr (by linarith only [hx.2, htotal])
    have hfloor := Nat.floor_le ht
    have hsucc := Nat.lt_floor_add_one t
    have hj : ⌊t⌋₊ < bins s := by exact_mod_cast (hfloor.trans_lt hlt)
    refine mem_iUnion.mpr ⟨⟨⌊t⌋₊, hj⟩, ?_⟩
    have hleft := (le_div_iff₀ hw).mp hfloor
    have hright := (div_lt_iff₀ hw).mp hsucc
    exact ⟨by linarith only [hleft], by linarith only [hright]⟩

private theorem middle_subset_interval {s : IdleLaw.Setting} (h : Margin s) (j : Fin (bins s)) :
    Metric.ball (center s j) (width s / 4) ⊆ interval s j := by
  intro x hx
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
  change _ ≤ x ∧ x < _
  unfold center at hx
  have hw := width_pos h
  constructor <;> linarith only [hx.1, hx.2, hw]

private def bump {s : IdleLaw.Setting} (h : Margin s) (j : Fin (bins s)) : ContDiffBump (center s j) :=
  ⟨width s / 16, width s / 8, by linarith [width_pos h], by linarith [width_pos h]⟩

/-- A real, smooth, normalized pulse, viewed as a complex wave. -/
def pulse {s : IdleLaw.Setting} (h : Margin s) (j : Fin (bins s)) : Wave :=
  fun x => ((bump h j x / Real.sqrt (∫ t, bump h j t ^ 2) : ℝ) : ℂ)

theorem middle {s : IdleLaw.Setting} (h : Margin s) (j : Fin (bins s)) :
    unitWave (pulse h j) ∧ tsupport (pulse h j) ⊆ Metric.ball (center s j) (width s / 4) := by
  let b := bump h j
  let A : ℝ := ∫ t, b t ^ 2
  have hA : 0 < A := by
    have hcompact : HasCompactSupport (fun t : ℝ => b t ^ 2) :=
      b.hasCompactSupport.comp_left (g := fun t : ℝ => t ^ 2) (by norm_num)
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
      (μ := volume) (f := fun t : ℝ => b t ^ 2) (x := center s j)
      (b.continuous.pow 2) hcompact (fun t => sq_nonneg (b t)) ?_
    rw [b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)]
    norm_num
  have hsupp : tsupport (pulse h j) ⊆ tsupport b := by
    apply closure_mono
    intro x hx
    contrapose! hx
    have hx' : b x = 0 := Function.notMem_support.mp hx
    simp [pulse, ← show b = bump h j from rfl, hx']
  have hmid : tsupport (pulse h j) ⊆ Metric.ball (center s j) (width s / 4) := by
    refine hsupp.trans ?_
    rw [b.tsupport_eq]
    intro x hx
    exact (Metric.mem_closedBall.mp hx).trans_lt (show width s / 8 < width s / 4 by
      linarith [width_pos h])
  have hpos := hmid.trans ((middle_subset_interval h j).trans (interval_subset_positive h j))
  have hgram : waveGram (pulse h j) (pulse h j) = 1 := by
    unfold waveGram
    rw [← integral_indicator measurableSet_Ioi]
    have he : (Ioi (0 : ℝ)).indicator (fun k => conj (pulse h j k) * pulse h j k) =
        fun k => ((b k ^ 2 / A : ℝ) : ℂ) := by
      funext k
      by_cases hk : k ∈ Ioi (0 : ℝ)
      · rw [indicator_of_mem hk]
        change conj (↑(b k / Real.sqrt A) : ℂ) * ↑(b k / Real.sqrt A) = _
        rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← _root_.sq, div_pow, Real.sq_sqrt hA.le]
      · have hb : b k = 0 := by
          apply b.zero_of_le_dist
          by_contra! hd
          have hk' : k ∈ Metric.ball (center s j) (width s / 4) :=
            hd.trans (show width s / 8 < width s / 4 by linarith [width_pos h])
          exact hk (interval_subset_positive h j (middle_subset_interval h j hk'))
        simp [indicator_of_notMem hk, hb]
    rw [he]
    change (∫ k, ((b k ^ 2 / A : ℝ) : ℂ)) = 1
    rw [integral_complex_ofReal (f := fun k : ℝ => b k ^ 2 / A)]
    rw [integral_div A (fun k : ℝ => b k ^ 2)]
    change ((A / A : ℝ) : ℂ) = 1
    simp [hA.ne']
  refine ⟨⟨⟨?_, ?_, hpos⟩, hgram⟩, hmid⟩
  · intro n
    exact Complex.ofRealCLM.contDiff.comp (b.contDiff.div_const (Real.sqrt A))
  · exact b.hasCompactSupport.of_isClosed_subset isClosed_closure hsupp

/-- The margin already holds when the setting's mass is at least two. -/
theorem margin_of_mass {s : IdleLaw.Setting} (hm : 2 ≤ s.2.1) : Margin s := by
  have hm₀ : 0 < s.2.1 := by linarith
  have hsqrt : 0 < Real.sqrt (Real.log s.2.1) :=
    Real.sqrt_pos.2 (Real.log_pos (by linarith))
  have hlog : Real.log s.2.1 ≤ s.2.1 ^ 2 := by
    have h := Real.log_le_sub_one_of_pos hm₀
    nlinarith only [h, sq_nonneg (s.2.1 - 1 / 2)]
  have hreserve : 1 ≤ reserve s := by
    unfold reserve
    rw [le_div_iff₀ hsqrt, one_mul, Real.sqrt_le_iff]
    exact ⟨hm₀.le, hlog⟩
  have hδ : resolution s ≤ 1 := by
    unfold resolution
    apply Real.rpow_le_one_of_one_le_of_nonpos _ (by norm_num)
    unfold r
    exact one_le_pow₀ (by norm_num)
  unfold Margin
  rw [le_div_iff₀ (resolution_pos s), one_mul]
  linarith only [hδ, hreserve]

/-- The same dyad threshold works for every actual live setting. -/
theorem eventually_margin {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F} :
    ∀ᶠ j : ℕ in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j → Margin l.val := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [hr.eventually_ge_atTop 5] with j hj l hl
  apply margin_of_mass
  have hm := l.property.2.1.1
  change 0.45 * r l.val.1 ≤ l.val.2.1 at hm
  rw [hl] at hm
  linarith only [hm, hj]

abbrev RadialL2 := Lp ℂ 2 (volume : Measure ℝ)

/-- The original radial key cut to the bin, as an ambient L² class. -/
def restrictedKey (I : Set ℝ) (hI : MeasurableSet I) (f : Wave)
    (hf : MemLp f 2 volume) : RadialL2 :=
  (hf.indicator hI.nullMeasurableSet).toLp (I.indicator f)

/-- The complex linear span of the supplied keys after restriction to the bin. -/
def restrictedSpan {n : ℕ} (I : Set ℝ) (hI : MeasurableSet I) (key : Fin n → Wave)
    (hkey : ∀ k, MemLp (key k) 2 volume) : Submodule ℂ RadialL2 :=
  Submodule.span ℂ (range fun k => restrictedKey I hI (key k) (hkey k))

/-- The orthonormal basis of the restricted span, including its zero-dimensional case. -/
def restrictedBasis {n : ℕ} (I : Set ℝ) (hI : MeasurableSet I) (key : Fin n → Wave)
    (hkey : ∀ k, MemLp (key k) 2 volume) :
    OrthonormalBasis (Fin (Module.finrank ℂ (restrictedSpan I hI key hkey))) ℂ
      (restrictedSpan I hI key hkey) := by
  letI : FiniteDimensional ℂ (restrictedSpan I hI key hkey) :=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  exact stdOrthonormalBasis ℂ _

private theorem ae_indicator_eq {I : Set ℝ} {u : RadialL2}
    (hu : ∀ᵐ x ∂volume, x ∉ I → u x = 0) : ⇑u =ᵐ[volume] I.indicator u := by
  filter_upwards [hu] with x hx
  by_cases h : x ∈ I
  · rw [indicator_of_mem h]
  · rw [indicator_of_notMem h, hx h]

private theorem gram_eq_inner {I : Set ℝ} {g : Wave} {u v : RadialL2}
    (hI : I ⊆ Ioi 0) (hu : ∀ᵐ x ∂volume, x ∉ I → u x = 0)
    (hv : ⇑v =ᵐ[volume] I.indicator g) : waveGram u g = ⟪u, v⟫_ℂ := by
  rw [waveGram, ← integral_indicator measurableSet_Ioi, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hu, hv] with x hux hvx
  rw [RCLike.inner_apply']
  by_cases hx : x ∈ I
  · rw [indicator_of_mem (hI hx), hvx, indicator_of_mem hx]
  · have hz := hux hx
    by_cases hp : x ∈ Ioi (0 : ℝ)
    · simp [indicator_of_mem hp, hz]
    · simp [indicator_of_notMem hp, hz]

private theorem span_supported {ι : Type*} {I : Set ℝ} (u : ι → RadialL2)
    (hu : ∀ k, ∀ᵐ x ∂volume, x ∉ I → u k x = 0)
    {v : RadialL2} (hv : v ∈ Submodule.span ℂ (range u)) :
    ∀ᵐ x ∂volume, x ∉ I → v x = 0 := by
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, rfl⟩ := hy
    exact hu k
  | zero =>
    filter_upwards [Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ))] with x hx _
    exact hx
  | add y z _ _ hy hz =>
    filter_upwards [hy, hz, Lp.coeFn_add y z] with x hyx hzx hsum hx
    simpa only [Pi.add_apply, hyx hx, hzx hx, add_zero] using hsum
  | smul a y _ hy =>
    filter_upwards [hy, Lp.coeFn_smul a y] with x hyx hmul hx
    simpa only [Pi.smul_apply, hyx hx, smul_zero] using hmul

/-- The finite columns for one positive measurable bin and the supplied radial keys. -/
structure Columns {n : ℕ} (I : Set ℝ) (key : Fin n → Wave) where
  size : ℕ
  v : Fin size → Wave
  laws : (∀ a b, waveGram (v a) (v b) = if a = b then 1 else 0) ∧
    (∀ a, MemLp (v a) 2 volume ∧ v a =ᵐ[volume] I.indicator (v a)) ∧
    ∀ k, I.indicator (key k) =ᵐ[volume] ∑ i, waveGram (v i) (key k) • v i

/-- Use an orthonormal basis of the span of the restricted keys in ambient
complex L². The coefficients are the literal `waveGram` against the original
keys because each basis vector vanishes a.e. off the bin. -/
def restrictedColumns {n : ℕ} (I : Set ℝ) (hI : MeasurableSet I) (hpos : I ⊆ Ioi 0)
    (key : Fin n → Wave) (hkey : ∀ k, MemLp (key k) 2 volume) : Columns I key := by
  let u (k : Fin n) := restrictedKey I hI (key k) (hkey k)
  let S := restrictedSpan I hI key hkey
  let b := restrictedBasis I hI key hkey
  let v (i : Fin (Module.finrank ℂ S)) : RadialL2 := (b i).val
  have hu (k : Fin n) : ⇑(u k) =ᵐ[volume] I.indicator (key k) :=
    ((hkey k).indicator hI.nullMeasurableSet).coeFn_toLp
  have hs (i : Fin (Module.finrank ℂ S)) : ∀ᵐ x ∂volume, x ∉ I → v i x = 0 := by
    apply span_supported u _ (b i).property
    intro k
    filter_upwards [hu k] with x hx h
    rw [hx, indicator_of_notMem h]
  have hs' (i : Fin (Module.finrank ℂ S)) : ⇑(v i) =ᵐ[volume] I.indicator (v i) :=
    ae_indicator_eq (hs i)
  refine ⟨Module.finrank ℂ S, fun i => v i, ⟨?_, ?_, ?_⟩⟩
  · intro i j
    rw [gram_eq_inner hpos (hs i) (hs' j)]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  · exact fun i => ⟨Lp.memLp (v i), hs' i⟩
  · intro k
    let w : S := ⟨u k, Submodule.subset_span (mem_range_self k)⟩
    have hsum : (∑ i, waveGram (v i) (key k) • v i) = u k := by
      have hexp := congrArg S.subtype (b.sum_repr' w)
      simp only [map_sum, map_smul] at hexp
      simp_rw [gram_eq_inner hpos (hs _) (hu k)]
      exact hexp
    have hsmul : ∀ᵐ x ∂volume, ∀ i,
        ((waveGram (v i) (key k) • v i : RadialL2) : Wave) x =
          (waveGram (v i) (key k) • (v i : Wave)) x :=
      ae_all_iff.mpr fun i => Lp.coeFn_smul _ _
    have hcoe := Lp.coeFn_finsetSum Finset.univ (fun i => waveGram (v i) (key k) • v i)
    rw [hsum] at hcoe
    filter_upwards [(hu k).symm, hcoe, hsmul] with x hx hsumx hsmulx
    rw [hx, hsumx]
    simp only [Finset.sum_apply, hsmulx]

/-- The restricted radial basis at the literal half-open bin. -/
def binColumns {s : IdleLaw.Setting} (h : Margin s) {n : ℕ} (key : Fin n → Wave)
    (hkey : ∀ k, MemLp (key k) 2 volume) (j : Fin (bins s)) : Columns (interval s j) key :=
  restrictedColumns (interval s j) measurableSet_Ico (interval_subset_positive h j) key hkey

/-- Assemble the literal packed radial fields with the supplied cutoff
basis and polygon digits. -/
def toPacked {s : IdleLaw.Setting} (h : Margin s) (χ : ℝ → ℝ)
    (window : Driven.positivePlateau χ 0.5 0.8 1.2 2)
    {n : ℕ} (key : Fin n → Wave) (hkey : ∀ k, MemLp (key k) 2 volume)
    (cutoff : ∀ j, ∃ p ≥ (1 : ℝ) / 2, radialCap s χ (key j) =ᵐ[volume] p • key j)
    (unit : ∀ i j, waveGram (key i) (key j) = if i = j then 1 else 0)
    (full : ∀ f, MemLp f 2 volume → ∀ p ≥ (1 : ℝ) / 2,
      radialCap s χ f =ᵐ[volume] p • f →
        ∃ z : Fin n → ℂ, f =ᵐ[volume] ∑ j, z j • key j)
    (digit : ∀ j, Fin (binColumns h key hkey j).size → Shape41 → ℂ)
    (boxes : ∀ j l, (∀ m : ℕ, ContDiff ℝ m (digit j l)) ∧
      (∫ y, ‖digit j l y‖ ^ 2) = 1 ∧
      (∃ y, tsupport (digit j l) ⊆ Metric.ball y (resolution s)) ∧
      ∀ k m, (Sigma.mk j l : Σ j, Fin (binColumns h key hkey j).size) ≠ ⟨k, m⟩ →
        Disjoint (tsupport (digit j l)) (tsupport (digit k m))) : Packed s where
  χ := χ
  window := window
  n := n
  key := key
  cutoff := cutoff
  unit := unit
  full := full
  bins := bins s
  width := width s
  small := small h
  I := interval s
  slices := fun _ => rfl
  size := fun j => (binColumns h key hkey j).size
  v := fun j => (binColumns h key hkey j).v
  columns := fun j => (binColumns h key hkey j).laws
  pulse := pulse h
  middle := middle h
  digit := digit
  boxes := boxes

end PackedRadialBins
end QG.Scalar.Microscopic
