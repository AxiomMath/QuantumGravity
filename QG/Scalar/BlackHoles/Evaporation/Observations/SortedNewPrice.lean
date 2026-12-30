import QG.Scalar.BlackHoles.Evaporation.Observations.SortedCountCoverage
import QG.Scalar.BlackHoles.Evaporation.Observations.RecordPrice
import QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower
import QG.Scalar.BlackHoles.Evaporation.Observations.Collection
import QG.Scalar.BlackHoles.Evaporation.Observations.BalanceEmptyPrice
import QG.Scalar.BlackHoles.Evaporation.Observations.PhotoAssembly
import QG.Scalar.BlackHoles.Evaporation.Observations.RemainingPrice
import Mathlib.Data.Finsupp.Multiset

/-! The clipped frequency price on the original reached right leg. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical InnerProductSpace ComplexOrder
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw (Smoother Bin Mesh mass index spacing period)
open QG.Canonical QG.Canonical.BH.IdleLaw QG.Recognition
open QG.Scalar.Records QG.Boson

namespace QG.Scalar.Evaporation.SortedNewPrice

open private boundedAdd boundedSub boundedSmul bbSub from QG.Spectral.Continuous
open private channelBorn_nonneg from QG.Scalar.BlackHoles.Evaporation.Observations.CoupledPower
open private clockFockSectors from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceClockSpectrum
open private total_div_mass from QG.Scalar.BlackHoles.Evaporation.Observations.BalanceEmptyPrice

variable {c : Constants} {x : Realized c}

/-- Physical energies whose frequencies in grid units lie within the
prescribed error of the nominal price. -/
def priceWindow (c : Constants) (nominal width : ℝ) : Set ℝ :=
  (fun e : ℝ => e / c.mass) ⁻¹' Icc (nominal - width) (nominal + width)

theorem priceWindow_measurable (c : Constants) (nominal width : ℝ) :
    MeasurableSet (priceWindow c nominal width) :=
  measurableSet_Icc.preimage (measurable_id.div_const _)

private def clip (c : Constants) (cap e : ℝ) : ℝ :=
  min cap (max 0 (e / c.mass))

private theorem clip_bounds {cap : ℝ} (hcap : 0 ≤ cap) (e : ℝ) :
    0 ≤ clip c cap e ∧ clip c cap e ≤ cap :=
  ⟨le_min hcap (le_max_left _ _), min_le_left _ _⟩

private theorem clip_borel {cap : ℝ} (hcap : 0 ≤ cap) :
    IsBoundedBorel (fun e => (clip c cap e : ℂ)) := by
  refine ⟨(measurable_const.min (measurable_const.max (measurable_id.div_const _))).complex_ofReal,
    cap, fun e => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (clip_bounds hcap e).1]
  exact (clip_bounds hcap e).2

private theorem clip_deviation {cap p w : ℝ} (hp : p ∈ Icc 0 cap) {e : ℝ}
    (he : e ∈ priceWindow c p w) : |clip c cap e - p| ≤ w := by
  change p - w ≤ e / c.mass ∧ e / c.mass ≤ p + w at he
  have hw : 0 ≤ w := by linarith [he.1, he.2]
  have h₁ : p - w ≤ clip c cap e :=
    le_min ((sub_le_self _ hw).trans hp.2) (he.1.trans (le_max_right _ _))
  have h₂ : clip c cap e ≤ p + w :=
    (min_le_right _ _).trans (max_le (add_nonneg hp.1 hw) he.2)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

private def born {K H : Hilbert} (C : Channel K H) (v : K.E) (A : Op H) : ℝ :=
  (ev v (C.pull A)).re

@[simp] private theorem born_one {K H : Hilbert} (C : Channel K H) (v : K.E) :
    born C v 1 = ‖v‖ ^ 2 := by
  simp only [born, C.total, ev, one_apply_eq_self, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]

@[simp] private theorem born_add {K H : Hilbert} (C : Channel K H) (v : K.E) (A B : Op H) :
    born C v (A + B) = born C v A + born C v B := by
  simp only [born, ev, map_add, add_apply, inner_add_right, Complex.add_re]

@[simp] private theorem born_sub {K H : Hilbert} (C : Channel K H) (v : K.E) (A B : Op H) :
    born C v (A - B) = born C v A - born C v B := by
  simp only [born, ev, map_sub, sub_apply, inner_sub_right, Complex.sub_re]

@[simp] private theorem born_smul {K H : Hilbert} (C : Channel K H) (v : K.E) (p : ℝ) (A : Op H) :
    born C v ((p : ℂ) • A) = p * born C v A := by
  simp only [born, ev, map_smul, smul_apply, inner_smul_right, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

private theorem bounded_nonnegative {H : Hilbert} (A : Spectrum H)
    {f : ℝ → ℝ} (hf : IsBoundedBorel (fun e => (f e : ℂ))) (hpos : ∀ e, 0 ≤ f e) :
    0 ≤ A.bounded (fun e => (f e : ℂ)) := by
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro v
  rw [← inner_conj_symm, boundedDiag A hf, integral_complex_ofReal]
  simp only [Complex.conj_ofReal, RCLike.re_to_complex, Complex.ofReal_re, true_and]
  exact integral_nonneg hpos

/-- The part of a reached Born reading outside the literal physical
frequency window costs at most the full clipping ceiling times its mass. -/
private theorem clip_born_deviation {H K : Hilbert} (A : Spectrum H) (C : Channel K H) (v : K.E)
    {cap p w : ℝ} (hp : p ∈ Icc 0 cap) (hw : 0 ≤ w) :
    |born C v (A.bounded (fun e => (clip c cap e : ℂ))) - p * ‖v‖ ^ 2| ≤
      w * ‖v‖ ^ 2 + cap * born C v (1 - A.P (priceWindow c p w)) := by
  let f : ℝ → ℂ := fun e => (clip c cap e : ℂ)
  let S := priceWindow c p w
  let b : ℝ → ℂ := (w : ℂ) • (1 : ℝ → ℂ) + (cap : ℂ) • (1 - ind S)
  let g : ℝ → ℂ := f - (p : ℂ) • (1 : ℝ → ℂ)
  let T : Op H := (w : ℂ) • 1 + (cap : ℂ) • (1 - A.P S)
  let D : Op H := A.bounded f - (p : ℂ) • 1
  have hcap : 0 ≤ cap := hp.1.trans hp.2
  have hS : MeasurableSet S := priceWindow_measurable c p w
  have hf : IsBoundedBorel f := clip_borel hcap
  have hb : IsBoundedBorel b :=
    bbAdd (bbSmul _ bbOne) (bbSmul _ (bbSub bbOne (indBB hS)))
  have hg : IsBoundedBorel g := bbSub hf (bbSmul _ bbOne)
  have hb_eq (v : H.E) : A.bounded b v = T v := by
    simp only [b, T, boundedAdd A (bbSmul _ bbOne) (bbSmul _ (bbSub bbOne (indBB hS))),
      boundedSmul A _ bbOne, boundedSmul A _ (bbSub bbOne (indBB hS)), boundedSub A bbOne (indBB hS),
      boundedOne, boundedInd A hS, add_apply, smul_apply, sub_apply, one_apply_eq_self]
  have hg_eq (v : H.E) : A.bounded g v = D v := by
    simp only [g, D, boundedSub A hf (bbSmul _ bbOne), boundedSmul A _ bbOne,
      boundedOne, sub_apply, smul_apply, one_apply_eq_self]
  have habs (e : ℝ) : |clip c cap e - p| ≤ w + cap * (if e ∈ S then 0 else 1) := by
    by_cases he : e ∈ S
    · simpa only [ite_eq_left he, mul_zero, add_zero] using clip_deviation hp he
    · have hc := clip_bounds (c := c) hcap e
      rw [ite_eq_right he, mul_one]
      apply abs_le.mpr
      constructor <;> linarith [hp.1, hp.2, hc.1, hc.2]
  let lower : ℝ → ℝ := fun e => w + cap * (if e ∈ S then 0 else 1) + (clip c cap e - p)
  let upper : ℝ → ℝ := fun e => w + cap * (if e ∈ S then 0 else 1) - (clip c cap e - p)
  have hlo : (fun e => (lower e : ℂ)) = b + g := by
    funext e
    by_cases he : e ∈ S <;>
      simp [lower, b, g, f, ind, he, Complex.ofReal_add, Complex.ofReal_sub]
  have hhi : (fun e => (upper e : ℂ)) = b - g := by
    funext e
    by_cases he : e ∈ S <;>
      simp [upper, b, g, f, ind, he, Complex.ofReal_add, Complex.ofReal_sub]
  have hlo_eq : A.bounded (fun e => (lower e : ℂ)) = T + D := by
    ext v
    rw [hlo, boundedAdd A hb hg, hb_eq, hg_eq]
    rfl
  have hhi_eq : A.bounded (fun e => (upper e : ℂ)) = T - D := by
    ext v
    rw [hhi, boundedSub A hb hg, hb_eq, hg_eq]
    rfl
  have hlo_pos : 0 ≤ T + D := hlo_eq ▸ bounded_nonnegative A
    (by rw [hlo]; exact bbAdd hb hg) (fun e => by
      have h := (abs_le.mp (habs e)).1
      dsimp only [lower]
      linarith)
  have hhi_pos : 0 ≤ T - D := hhi_eq ▸ bounded_nonnegative A
    (by rw [hhi]; exact bbSub hb hg) (fun e => by
      have h := (abs_le.mp (habs e)).2
      dsimp only [upper]
      linarith)
  have h₁ : 0 ≤ born C v (T + D) := channelBorn_nonneg C _ hlo_pos v
  have h₂ : 0 ≤ born C v (T - D) := channelBorn_nonneg C _ hhi_pos v
  have hmain : |born C v D| ≤ born C v T := by
    simp only [born_add, born_sub] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  simpa only [D, T, born_add, born_sub, born_smul, born_one] using hmain

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {T : Table B}

private theorem spectral_project {H : Hilbert} (A : Spectrum H) {S : Set ℝ} (hS : MeasurableSet S) :
    IsStarProjection (A.P S) := by
  refine ⟨?_, A.symm S hS⟩
  change A.P S * A.P S = A.P S
  rw [← A.inter S S hS hS, Set.inter_self]

/-- The range of every count at a setting is in the same physical
price window if the window fixes each generating history row. -/
def CountPriceRows (counts : SortedCountCoverage.CountFamily T) (s : Live B) (width : ℝ) : Prop :=
  ∀ l : Fin (counts s).n,
    let M := T.atKey s
    let u := (counts s).result l
    ∀ b < M.noSlots, PartnerWalk.crossing s.val (u.m b) (u.m (b + 1)) →
      ∀ j, x.F.energy.P (priceWindow c (entryPrice s T) width)
        (M.history.vector M.noSlots u.emitted b j) = M.history.vector M.noSlots u.emitted b j

theorem priceWindow_covers_counts (counts : SortedCountCoverage.CountFamily T) (s : Live B) {width : ℝ}
    (hrows : CountPriceRows counts s width) :
    x.F.energy.P (priceWindow c (entryPrice s T) width) * SortedCountCoverage.countSum counts s =
      SortedCountCoverage.countSum counts s := by
  let A := x.F.energy.P (priceWindow c (entryPrice s T) width)
  have hfix (l : Fin (counts s).n) : A * (counts s).take l = (counts s).take l := by
    let M := T.atKey s
    let u := (counts s).result l
    let Q := (counts s).take l
    obtain ⟨_, b, hb, hc, hQ⟩ := (counts s).packet l
    have hincl : M.history.countSpan M.noSlots u.emitted b ≤ LinearMap.ker (A.toLinearMap - 1) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      apply LinearMap.mem_ker.mpr
      change A (M.history.vector M.noSlots u.emitted b j) - M.history.vector M.noSlots u.emitted b j = 0
      rw [hrows l b hb hc j, sub_self]
    ext v
    have hmem : Q v ∈ M.history.countSpan M.noSlots u.emitted b :=
      (hQ.2 (Q v)).mp (DFunLike.congr_fun hQ.1.2 v)
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (hincl hmem))
  change A * SortedCountCoverage.countSum counts s = _
  rw [SortedCountCoverage.countSum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => hfix l

section BandAssignments

variable (s : Live B)

private abbrev RecordAt := QG.Canonical.BH.IdleLaw.Record (s := s) (T.atKey s)

/-- A band label records the bin and its ordinary slot, with a separate
tag for the partner particles. -/
abbrev BandLabel := Option ℕ × Bin

/-- Every occupied bin appears with its exact multiplicity, including
the terminal ordinary word and one of the physical partner words. -/
def historyBands (u : RecordAt (T := T) s) (partner : IdleLaw.Word) : Multiset BandLabel :=
  (∑ k ∈ Finset.range (T.atKey s).noSlots,
    (u.emitted k).toMultiset.map (fun i => (some k, i))) +
    partner.toMultiset.map (fun i => (none, i))

/-- The needed support statement on the actual physical wave. Each
nonzero spin component admits a band assignment with the full ordinary
histogram and a partner word from the physical packet. -/
def RowBandAssignments (u : RecordAt (T := T) s) (v : x.H.E) : Prop :=
  ∀ n, ∀ᵐ k ∂volume, ∀ σ, x.F.wave n v k σ ≠ 0 →
    ∃ ν ∈ (T.atKey s).ports.usedWords, ∃ labels : Fin n → BandLabel,
      ((List.ofFn labels : List BandLabel) : Multiset BandLabel) = historyBands s u ν ∧
      ∀ j, frequency c (k j) ∈ PartnerPorts.portBand (T.atKey s).d (labels j).2.2

/-- The sum of the half widths over the occupied bands, with ordinary
slots and the partner packet allowed their own bounds. -/
def historyWidth (u : RecordAt (T := T) s) (ν : IdleLaw.Word) (widths : Option ℕ → ℝ) : ℝ :=
  ((historyBands s u ν).map (fun q => widths q.1)).sum

private def sumBands {α : Type*} (g : α → ℝ) : Multiset α →+ ℝ :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom g)

private theorem sumBands_ofFn {α : Type*} {n : ℕ} (labels : Fin n → α) (g : α → ℝ) :
    sumBands g ((List.ofFn labels : List α) : Multiset α) = ∑ j, g (labels j) := by
  change ((List.ofFn labels).map g).sum = _
  rw [List.map_ofFn, List.sum_ofFn]
  rfl

private theorem sumBands_word (g : BandLabel → ℝ) (tag : Option ℕ) (ν : IdleLaw.Word) :
    sumBands g (ν.toMultiset.map (fun i => (tag, i))) =
      ν.sum (fun i n => (n : ℝ) * g (tag, i)) := by
  change (sumBands g).comp (Multiset.mapAddMonoidHom (fun i => (tag, i))) ν.toMultiset = _
  rw [Finsupp.toMultiset_apply, Finsupp.sum, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_nsmul]
  simp [sumBands, nsmul_eq_mul]

private theorem sumBands_history (u : RecordAt (T := T) s) (ν : IdleLaw.Word) (g : BandLabel → ℝ) :
    sumBands g (historyBands s u ν) =
      (∑ k ∈ Finset.range (T.atKey s).noSlots, (u.emitted k).sum
        (fun i n => (n : ℝ) * g (some k, i))) +
      ν.sum (fun i n => (n : ℝ) * g (none, i)) := by
  rw [historyBands, map_add, map_sum, sumBands_word]
  simp only [sumBands_word]

private theorem word_price (ν : IdleLaw.Word) :
    ν.sum (fun i n => (n : ℝ) * mass s.val i.2) = mass s.val (index ν) := by
  unfold IdleLaw.mass IdleLaw.index Finsupp.sum
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

/-- The exact band-centre total is the opening price, including the
actual partner word. -/
theorem historyBands_price (u : RecordAt (T := T) s) {ν : IdleLaw.Word}
    (hν : ν ∈ (T.atKey s).ports.usedWords) :
    ((historyBands s u ν).map (fun q => mass s.val q.2.2)).sum = entryPrice s T := by
  change sumBands (fun (q : BandLabel) => mass s.val q.2.2) (historyBands s u ν) = _
  rw [sumBands_history, word_price, (T.atKey s).ports.price ν hν]
  simp only [word_price]
  change PartnerHistory.price (T.atKey s).d (T.atKey s).noSlots u.emitted = _
  rw [PartnerHistory.price_eq_initial _ (fun k _ => u.down k) u.finish, u.initial]
  rfl

/-- Each slot's half width is counted once per occupied particle.
The terminal slot may use a different width from preceding slots. -/
theorem historyWidth_eq (u : RecordAt (T := T) s) (ν : IdleLaw.Word) (widths : Option ℕ → ℝ) :
    historyWidth s u ν widths =
      (∑ k ∈ Finset.range (T.atKey s).noSlots, ((u.emitted k).toMultiset.card : ℝ) * widths (some k)) +
      (ν.toMultiset.card : ℝ) * widths none := by
  change sumBands (fun (q : BandLabel) => widths q.1) (historyBands s u ν) = _
  rw [sumBands_history]
  simp only [Finsupp.card_toMultiset, Finsupp.sum, id_eq, Nat.cast_sum, Finset.sum_mul]

/-- Band assignment support transfers to the original Fock energy
spectrum. The width charges the ordinary and partner bands before the
energy is clipped. -/
theorem row_fixed_of_band_assignments (u : RecordAt (T := T) s) (v : x.H.E)
    (hassign : RowBandAssignments s u v) (widths : Option ℕ → ℝ) (width : ℝ)
    (hport : ∀ ν ∈ (T.atKey s).ports.usedWords, ∀ q ∈ historyBands s u ν,
      ∀ e ∈ PartnerPorts.portBand (T.atKey s).d q.2.2,
        |e - mass s.val q.2.2| ≤ widths q.1)
    (hwidth : ∀ ν ∈ (T.atKey s).ports.usedWords, historyWidth s u ν widths ≤ width) :
    x.F.energy.P (priceWindow c (entryPrice s T) width) v = v := by
  let S := priceWindow c (entryPrice s T) width
  have hS : MeasurableSet S := priceWindow_measurable _ _ _
  change x.F.energy.P S v = v
  rw [x.F.totalEnergy S hS]
  apply (clockFockSectors x).ext
  intro n
  filter_upwards [x.F.particles _ (measurable_fst hS) n v, hassign n] with k hk hv
  change x.F.wave n ((x.F.charge.P (Prod.fst ⁻¹' S)) v) k = x.F.wave n v k
  rw [hk]
  by_cases he : freeTotal c.hbar k ∈ Prod.fst ⁻¹' S
  · exact ite_eq_left he
  · rw [ite_eq_right he]
    funext σ
    by_contra hne
    obtain ⟨ν, hν, labels, hlabels, hfreq⟩ := hv σ (Ne.symm hne)
    have hcen : (∑ j, mass s.val (labels j).2.2) = entryPrice s T := by
      rw [← sumBands_ofFn labels (fun q => mass s.val q.2.2), hlabels]
      exact historyBands_price s u hν
    have hW : (∑ j, widths (labels j).1) ≤ width := by
      rw [← sumBands_ofFn labels (fun q => widths q.1), hlabels]
      exact hwidth ν hν
    have hB (j : Fin n) : |frequency c (k j) - mass s.val (labels j).2.2| ≤ widths (labels j).1 :=
      hport ν hν (labels j) (hlabels ▸ Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩)) _ (hfreq j)
    have henergy : |(freeTotal c.hbar k).1 / c.mass - entryPrice s T| ≤ width := by
      rw [total_div_mass, Body.energy, ← hcen, ← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hB j).trans hW)
    apply he
    change entryPrice s T - width ≤ (freeTotal c.hbar k).1 / c.mass ∧
      (freeTotal c.hbar k).1 / c.mass ≤ entryPrice s T + width
    rcases abs_le.mp henergy with ⟨hlo, hhi⟩
    exact ⟨by linarith, by linarith⟩

/-- Band assignments on all physical count rows, with the same history
and first-crossing packet as the original count projections. -/
def CountBandAssignments (counts : SortedCountCoverage.CountFamily T) : Prop :=
  ∀ l : Fin (counts s).n,
    let M := T.atKey s
    let u := (counts s).result l
    ∀ b < M.noSlots, PartnerWalk.crossing s.val (u.m b) (u.m (b + 1)) →
      ∀ j, RowBandAssignments s u (M.history.vector M.noSlots u.emitted b j)

/-- Compute the count-window support from the assigned physical bands
and the exact centre sum, uniformly over the physical partner words. -/
theorem countPriceRows_of_bands (counts : SortedCountCoverage.CountFamily T)
    (hassign : CountBandAssignments s counts) (widths : Option ℕ → ℝ) (width : ℝ)
    (hport : ∀ (l : Fin (counts s).n) ν, ν ∈ (T.atKey s).ports.usedWords →
      ∀ q ∈ historyBands s ((counts s).result l) ν,
        ∀ e ∈ PartnerPorts.portBand (T.atKey s).d q.2.2,
          |e - mass s.val q.2.2| ≤ widths q.1)
    (hwidth : ∀ (l : Fin (counts s).n) ν, ν ∈ (T.atKey s).ports.usedWords →
      historyWidth s ((counts s).result l) ν widths ≤ width) :
    CountPriceRows counts s width := by
  intro l
  dsimp only
  intro b hb hc j
  exact row_fixed_of_band_assignments s ((counts s).result l) _
    (hassign l b hb hc j) widths width (hport l) (hwidth l)

/-- The installed ports give a width of half a grid spacing per particle. -/
theorem countPriceRows_of_port_spacing (counts : SortedCountCoverage.CountFamily T)
    (hassign : CountBandAssignments s counts) (width : ℝ)
    (hwidth : ∀ (l : Fin (counts s).n) ν, ν ∈ (T.atKey s).ports.usedWords →
      ((historyBands s ((counts s).result l) ν).card : ℝ) * (spacing s.val / 2) ≤ width) :
    CountPriceRows counts s width := by
  refine countPriceRows_of_bands s counts hassign (fun _ => spacing s.val / 2) width ?_ ?_
  · intro l ν hν q hq e he
    rw [idlePortBand_eq_Ioo _ (T.atKey s).ports.spacingPositive] at he
    exact abs_le.mpr ⟨by linarith [he.1], by linarith [he.2]⟩
  · intro l ν hν
    simpa only [historyWidth, Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
      using hwidth l ν hν

end BandAssignments

section Reached

variable {R : ℝ} {A : QG.Canonical.BH.Occupation B} {i : Bool} {h : A.first ≤ R}
  {b : Radius} {p : Body.Calibration b} {Y : Body.Assignment f p}
  {D : Placement Y T} {C : Chart D} {N : Link D C}
  {Z : Sorted N A i h} {G : Smoother}

/-- A calibrated physical band and the count deficit bound the local
frequency price on the same reached right-leg read. -/
theorem reached_price_error (photo : Photo G Z) (s : Live B) (v : Letters.E) {width : ℝ}
    (hw : 0 ≤ width) (hp : entryPrice s T ∈ Icc 0 (R^5))
    (hrows : CountPriceRows photo.counts s width) :
    |Z.mean s v true (x.F.energy.bounded (fun e => (min (R^5) (max 0 (e / c.mass)) : ℝ))) -
        entryPrice s T * Z.weight s v| ≤
      width * Z.weight s v + R^5 * (Z.weight s v - ∑ l, freqWeight photo v s l) := by
  let C := Z.leg s true
  let u := Z.branch s v
  let P := x.F.energy.P (priceWindow c (entryPrice s T) width)
  let Q := SortedCountCoverage.countSum photo.counts s
  have hpq : P * Q = Q := priceWindow_covers_counts photo.counts s hrows
  have hP : IsStarProjection P := spectral_project _ (priceWindow_measurable _ _ _)
  have hQ : IsStarProjection Q := SortedCountCoverage.countSum_projection photo.counts s
  have hdiff : 0 ≤ P - Q := (hQ.sub_of_mul_eq_right hP hpq).nonneg
  have hnon : 0 ≤ born C u P - born C u Q :=
    born_sub C u P Q ▸ (show 0 ≤ born C u (P - Q) from channelBorn_nonneg C _ hdiff u)
  have hmass : born C u Q = ∑ l, freqWeight photo v s l := by
    simp only [born, C, u, Q, SortedCountCoverage.countSum, map_sum, ev, sum_apply, inner_sum,
      Complex.re_sum, freqWeight, Sorted.mean]
  have hbound := clip_born_deviation (c := c) x.F.energy C u hp hw
  have hh : born C u (1 - P) ≤ Z.weight s v - ∑ l, freqWeight photo v s l := by
    rw [born_sub, born_one, ← hmass]
    exact sub_le_sub_left (sub_nonneg.mp hnon) _
  change |born C u (x.F.energy.bounded (fun e => (clip c (R^5) e : ℂ))) -
    entryPrice s T * ‖u‖ ^ 2| ≤ _
  exact hbound.trans (add_le_add_right (mul_le_mul_of_nonneg_left hh (hp.1.trans hp.2)) _)

/-- A single setting-wise frequency window controls all coherent
superpositions of the physical counted histories. -/
theorem newActual_error_le (photo : Photo G Z) (width : Live B → ℝ) (v : Letters.E)
    (hw : ∀ s ∈ Z.settings, 0 ≤ width s)
    (hp : ∀ s ∈ Z.settings, entryPrice s T ∈ Icc 0 (R^5))
    (hrows : ∀ s ∈ Z.settings, CountPriceRows photo.counts s (width s)) :
    |newActual Z v - ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T| ≤
      (∑ s ∈ Z.settings, width s * Z.weight s v) +
      R^5 * (∑ s ∈ Z.settings, (Z.weight s v - ∑ l, freqWeight photo v s l)) := by
  rw [newActual, ← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun s hs => ?_))
  simpa only [clip, mul_comm (entryPrice s T)] using
    reached_price_error photo s v (hw s hs) (hp s hs) (hrows s hs)

/-- A uniform width and an actual count deficit give the error budget
for `lastSum_of_terminal_calibration`. -/
theorem newActual_error_of_count_budget (photo : Photo G Z) (width δ : ℝ)
    (hw : 0 ≤ width) (hR : 0 ≤ R)
    (hp : ∀ s ∈ Z.settings, entryPrice s T ∈ Icc 0 (R^5))
    (hrows : ∀ s ∈ Z.settings, CountPriceRows photo.counts s width)
    (budget : ∀ v : Letters.E, ‖v‖ = 1 →
      (∑ s ∈ Z.settings, (Z.weight s v - ∑ l, freqWeight photo v s l)) ≤ δ ^ 2)
    (v : Letters.E) (hv : ‖v‖ = 1) :
    |newActual Z v - ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T| ≤ width + R^5 * δ ^ 2 := by
  have hsetting := collection_setting_complement Z v hv
  have hweight : (∑ s ∈ Z.settings, Z.weight s v) ≤ 1 := by
    linarith [sq_nonneg ‖(1 - ∑ s ∈ Z.settings, Z.seen s) (Z.state v)‖]
  refine (newActual_error_le photo (fun _ => width) v (fun _ _ => hw) hp hrows).trans ?_
  rw [← Finset.mul_sum]
  exact add_le_add (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hweight hw)
    (mul_le_mul_of_nonneg_left (budget v hv) (pow_nonneg hR _))

/-- The accepted-section comparison supplies the count deficit on the
same reached run and photo as the clipped frequency reading. -/
theorem newActual_error_of_reached_budget (photo : Photo G Z) (width δ : ℝ)
    (hw : 0 ≤ width) (hR : 100 ≤ R)
    (hrows : ∀ s ∈ Z.settings, CountPriceRows photo.counts s width)
    (layout : PaddedSort.Layout T R Z.tape Z.settings Z.lastOld Z.release)
    (hcount : SortedCountCoverage.Enumerates layout photo.counts)
    (gram : SortedTapeOrder.SectionGram layout) (fail : Hilbert)
    (idealInput : Letters.E → (Register (SortedTapeOrder.Accepted layout)).E)
    (budget : ∀ v : Letters.E, ‖v‖ = 1 →
      (∑ s ∈ Z.settings, ‖Z.view s (Z.state v) - SortedSectionClock.view T Z.settings fail s
        (SortedTapeOrder.acceptedIso layout gram fail (idealInput v))‖ ^ 2) ≤ δ ^ 2)
    (v : Letters.E) (hv : ‖v‖ = 1) :
    |newActual Z v - ∑ s ∈ Z.settings, Z.weight s v * entryPrice s T| ≤ width + R^5 * δ ^ 2 := by
  have hp (s : Live B) (hs : s ∈ Z.settings) : entryPrice s T ∈ Icc 0 (R^5) := by
    refine ⟨?_, entryPrice_le_cap Z hR hs⟩
    obtain ⟨ν, hν⟩ := (T.atKey s).ports.usedNonempty
    rw [entryPrice, ← (T.atKey s).ports.price ν hν]
    unfold IdleLaw.mass
    exact add_nonneg (mul_nonneg (by positivity) (liveSpacing_nonneg s))
      (mul_nonneg (by positivity) (liveSpacing_nonneg s))
  exact newActual_error_of_count_budget photo width δ hw (by linarith) hp hrows
    (SortedCountCoverage.retained_count_deficit_le photo layout hcount gram fail idealInput δ budget)
    v hv

end Reached

end QG.Scalar.Evaporation.SortedNewPrice
