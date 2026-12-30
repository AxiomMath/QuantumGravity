import QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonOccupationScreen
import QG.Scalar.BlackHoles.Binding.MovingFibres.NearestScale
import Mathlib.MeasureTheory.Function.SimpleFuncDenseLp
import Mathlib.MeasureTheory.Function.AEEqOfIntegral

/-! Absence of clock particles in the original residual Fock coordinates. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.ScalarModel.Null QG.Canonical QG.Boson QG.Recognition
open QG.Canonical.BH.IdleLaw
  (Opening Feed RecoilTransform RecoilSpace)
open scoped Classical ComplexConjugate InnerProductSpace Topology

namespace QG.Scalar.Microscopic.PhysicalPolygonResidualSupport

open PhysicalPolygonRead (carrierCharge jointCut jointCut_wave)
open private measurable_clockGroup sectors from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonRead

variable {c : Constants} {x : Realized c} {s : QG.ScalarModel.BH.IdleLaw.Setting}

private theorem radius_pos (s : QG.ScalarModel.BH.IdleLaw.Setting) : 0 < r s.1 := by
  unfold r
  positivity

private theorem radius_one_le (s : QG.ScalarModel.BH.IdleLaw.Setting) : 1 ≤ r s.1 := by
  unfold r
  exact one_le_pow₀ (by norm_num)

private theorem no_clock_iff {N : ℕ} {k : Shell N} {σ : Spins N} :
    clockParticles c (r s.1) k σ = ∅ ↔
      ∀ i, ¬ clockGroup (r s.1) (σ i) (frequency c (k i)) := by
  simp [Finset.eq_empty_iff_forall_notMem, clockParticles]

private theorem clock_frequency_pos {a : Component} {h : ℝ} (hh : clockGroup (r s.1) a h) :
    0 < h := by
  rcases hh with hTT | hsc
  · exact (Real.rpow_pos_of_pos (radius_pos s) _).trans hTT.2
  · exact (Real.rpow_pos_of_pos (radius_pos s) _).trans_le hsc.2.1

private theorem carrierE_zero_iff {N : ℕ} (k : Shell N) (σ : Spins N) :
    carrierE c (r s.1) k σ = 0 ↔ clockParticles c (r s.1) k σ = ∅ := by
  unfold carrierE
  constructor
  · intro hz
    by_contra hne
    have hpos : 0 < ∑ i ∈ clockParticles c (r s.1) k σ, frequency c (k i) :=
      Finset.sum_pos (fun i hi => clock_frequency_pos (s := s)
        (by simpa [clockParticles] using hi)) (Finset.nonempty_iff_ne_empty.mpr hne)
    rw [hz] at hpos
    exact (lt_irrefl _ hpos)
  · intro h
    simp [h]

private theorem measurable_zero_energy :
    MeasurableSet (Prod.fst ⁻¹' ({0} : Set ℝ) : Set Four) :=
  measurable_fst (measurableSet_singleton _)

/-- Projection onto the residual sectors with zero selected carrier energy. -/
def clockFreeCut (x : Realized c) (s : QG.ScalarModel.BH.IdleLaw.Setting) : Op x.H :=
  jointCut (s := s) measurable_zero_energy

/-- Every nonzero coefficient is free of both kinds of clock particles. -/
def ClockFree (x : Realized c) (s : QG.ScalarModel.BH.IdleLaw.Setting) (v : x.H.E) : Prop :=
  BodyPlacement.Supported x v (fun _ k σ => clockParticles c (r s.1) k σ = ∅)

theorem clockFreeCut_wave (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, ∀ σ, x.F.wave n (clockFreeCut x s v) k σ =
      if clockParticles c (r s.1) k σ = ∅ then x.F.wave n v k σ else 0 := by
  filter_upwards [jointCut_wave (s := s) measurable_zero_energy n v] with k hk σ
  simpa only [clockFreeCut, carrierCharge, Set.mem_preimage, Set.mem_singleton_iff,
    carrierE_zero_iff] using hk σ

theorem clockFree_of_cut (v : x.H.E) : ClockFree x s (clockFreeCut x s v) := by
  intro n
  filter_upwards [clockFreeCut_wave (s := s) n v] with k hk σ hv
  by_contra h
  rw [hk, ite_eq_right h] at hv
  exact hv rfl

theorem clockFree_iff_fixed (v : x.H.E) : ClockFree x s v ↔ clockFreeCut x s v = v := by
  constructor
  · intro hv
    apply (sectors x).ext
    intro n
    filter_upwards [hv n, clockFreeCut_wave (s := s) n v] with k hkv hk
    funext σ
    change x.F.wave n (clockFreeCut x s v) k σ = x.F.wave n v k σ
    rw [hk]
    by_cases h : x.F.wave n v k σ = 0
    · simp [h]
    · rw [ite_eq_left (hkv σ h)]
  · intro h
    exact h ▸ clockFree_of_cut v

/-- The original ordered insertion screen uses the same empty-clock test. -/
theorem residualClear_of_clockFree (v : x.H.E) (hv : ClockFree x s v)
    (odd : Bool) (p : PolygonView.CarrierMomenta) (n : ℕ) :
    ∀ᵐ k : Shell n ∂volume, ∀ j (τ : Fin 16 → Axis × Axis),
      x.F.wave n v k j ≠ 0 →
        PhysicalPolygonOccupationScreen.ResidualClear c (r s.1) odd n
          (PolygonView.insertMomenta c odd p k) (PolygonView.insertSpins odd τ j) := by
  filter_upwards [hv n] with k hk j τ h
  exact (PhysicalPolygonOccupationScreen.residualClear_insert_iff c (r s.1) odd p k j τ).2
    (hk j h)

private def restrictAmplitude (c : Constants) (s : QG.ScalarModel.BH.IdleLaw.Setting) (f : Amp) : Amp :=
  fun k a => if clockGroup (r s.1) a (frequency c k) then 0 else f k a

private theorem restrictAmplitude_valid {f : Amp} (hf : Amplitude f) :
    Amplitude (restrictAmplitude c s f) := by
  refine ⟨fun a => ?_, ?_⟩
  · have he : (fun k => restrictAmplitude c s f k a) =
        {k | clockGroup (r s.1) a (frequency c k)}ᶜ.indicator (fun k => f k a) := by
      funext k
      by_cases h : clockGroup (r s.1) a (frequency c k) <;>
        simp [restrictAmplitude, Set.indicator, h]
    rw [he]
    exact (hf.1 a).indicator (measurable_clockGroup (c := c) (s := s) a).compl.nullMeasurableSet
  · filter_upwards [hf.2] with k hk
    have hTT (i j : Axis) : clockGroup (r s.1) (tt i j) (frequency c k) ↔
        r s.1 ^ (4 / 5 : ℝ) < frequency c k := by simp [clockGroup, sc, tt]
    by_cases h : r s.1 ^ (4 / 5 : ℝ) < frequency c k
    · simp only [Screen, restrictAmplitude, hTT, h, ite_true, mul_zero, Finset.sum_const_zero,
        and_self, forall_const]
    · simpa only [Screen, restrictAmplitude, hTT, h, ite_false] using hk

private theorem restricted_exponential (f : Amp) (n : ℕ) (k : Shell n) (σ : Spins n) :
    exponentialSector (restrictAmplitude c s f) n k σ =
      if clockParticles c (r s.1) k σ = ∅ then exponentialSector f n k σ else 0 := by
  unfold exponentialSector
  by_cases h : clockParticles c (r s.1) k σ = ∅
  · rw [ite_eq_left h]
    congr 1
    exact Finset.prod_congr rfl fun j _ => ite_eq_right ((no_clock_iff (s := s)).1 h j)
  · rw [ite_eq_right h]
    obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have hj' : clockGroup (r s.1) (σ j) (frequency c (k j)) := by
      simpa [clockParticles] using hj
    have hp : (∏ i, restrictAmplitude c s f (k i) (σ i)) = 0 :=
      Finset.prod_eq_zero (f := fun i => restrictAmplitude c s f (k i) (σ i))
        (Finset.mem_univ j) (ite_eq_left hj')
    rw [hp, zero_div]

private theorem inner_restricted_exponential {f : Amp} (hf : Amplitude f) (v : x.H.E) :
    ⟪x.F.expVec f, clockFreeCut x s v⟫_ℂ = ⟪x.F.expVec (restrictAmplitude c s f), v⟫_ℂ := by
  apply (x.F.inner _ _).unique
  refine (x.F.inner _ _).congr_fun fun n => ?_
  unfold sectorInner
  apply integral_congr_ae
  filter_upwards [x.F.exponential f hf n,
    x.F.exponential _ (restrictAmplitude_valid (c := c) (s := s) hf) n,
    clockFreeCut_wave (s := s) n v] with k hf' hcut' hv
  rw [hf', hcut']
  apply Finset.sum_congr rfl
  intro σ _
  rw [hv, restricted_exponential]
  split_ifs <;> simp

/-- The canonical exponential-vector product of clock-free factors is clock-free. -/
theorem clockFree_product {u v y : x.H.E} (hu : ClockFree x s u) (hv : ClockFree x s v)
    (hprod : ∀ f, Amplitude f → ⟪x.F.expVec f,y⟫_ℂ =
      ⟪x.F.expVec f,u⟫_ℂ * ⟪x.F.expVec f,v⟫_ℂ) : ClockFree x s y := by
  apply (clockFree_iff_fixed y).2
  have htotal : Total (fun f : {f : Amp // Amplitude f} => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  apply eqByTotal htotal
  rintro ⟨f, hf⟩
  change ⟪x.F.expVec f, clockFreeCut x s y⟫_ℂ = ⟪x.F.expVec f,y⟫_ℂ
  rw [inner_restricted_exponential hf, hprod _ (restrictAmplitude_valid hf), hprod f hf,
    ← inner_restricted_exponential hf, ← inner_restricted_exponential hf,
    (clockFree_iff_fixed u).1 hu, (clockFree_iff_fixed v).1 hv]

private theorem below_scalar_clock {h : ℝ} (hh : h < r s.1 ^ (54 / 100 : ℝ))
    (a : Component) : ¬ clockGroup (r s.1) a h := by
  rintro (htt | hsc)
  · have hle := Real.rpow_le_rpow_of_exponent_le (radius_one_le s)
      (show (54 / 100 : ℝ) ≤ 4 / 5 by norm_num)
    exact (htt.2.trans (hh.trans_le hle)).false
  · exact (hh.trans_le hsc.2.1).false

theorem lowRest_clockFree (hR : 1 < r s.1) {v : x.H.E}
    (h : BodyPlacement.LowRest x s v) : ClockFree x s v := by
  intro n
  filter_upwards [h n] with k hk σ hv
  apply no_clock_iff.2
  intro j
  have hlt := Real.rpow_lt_rpow_of_exponent_lt hR
    (show (9 / 20 : ℝ) < 54 / 100 by norm_num)
  exact below_scalar_clock (((hk σ hv).2.2.2 j).trans_lt hlt) (σ j)

/-- Fixed dyad inequalities for the low, travelling and installed
large-body branches. -/
structure Windows (s : QG.ScalarModel.BH.IdleLaw.Setting) (C : ℝ) : Prop where
  scalarFloor : 2 < r s.1 ^ (54 / 100 : ℝ)
  hardFloor : (25 : ℝ) ≤ r s.1 ^ (17 / 50 : ℝ)
  bodyBound : C ≤ r s.1 ^ (1 / 10 : ℝ)

theorem Windows.mono {C D : ℝ} (h : Windows s C) (hDC : D ≤ C) : Windows s D :=
  ⟨h.scalarFloor, h.hardFloor, hDC.trans h.bodyBound⟩

private theorem Windows.radius_lt {C : ℝ} (h : Windows s C) : 1 < r s.1 := by
  by_contra! hR
  have he : r s.1 = 1 := hR.antisymm (radius_one_le s)
  simpa [he] using h.scalarFloor

theorem eventually_windows {C : ℕ → ℝ} (hC : subpower atTop r C 0) :
    ∀ᶠ j : ℕ in atTop, ∀ s : QG.ScalarModel.BH.IdleLaw.Setting, s.1 = j → Windows s (C j) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hscalar := (tendsto_rpow_atTop (show 0 < (54 / 100 : ℝ) by norm_num)).comp hr
  have hhard := (tendsto_rpow_atTop (show 0 < (17 / 50 : ℝ) by norm_num)).comp hr
  filter_upwards [hscalar.eventually_gt_atTop 2, hhard.eventually_ge_atTop 25,
    hC (1 / 10) (by norm_num)] with j hs hh hC s hj
  rw [← hj] at hs hh
  change |C j| ≤ r j ^ (0 + 1 / 10 : ℝ) at hC
  rw [← hj] at hC ⊢
  exact ⟨hs, hh, (le_abs_self _).trans (by simpa only [zero_add] using hC)⟩

private theorem mul_rpow_le {C a : ℝ} (h : Windows s C) :
    C * r s.1 ^ a ≤ r s.1 ^ (1 / 10 + a : ℝ) := by
  rw [Real.rpow_add (radius_pos s)]
  exact mul_le_mul_of_nonneg_right h.bodyBound (Real.rpow_nonneg (radius_pos s).le _)

theorem highTravel_clockFree {C : ℝ} (hw : Windows s C) {v : x.H.E}
    (h : BodyPlacement.HighTravel x s C v) : ClockFree x s v := by
  intro n
  filter_upwards [h n] with k hk σ hv
  apply no_clock_iff.2
  intro j
  have hlt := Real.rpow_lt_rpow_of_exponent_lt hw.radius_lt
    (show (1 / 10 + -9 / 10 : ℝ) < 54 / 100 by norm_num)
  exact below_scalar_clock (((hk σ hv).2.2 j).trans_lt ((mul_rpow_le hw).trans_lt hlt)) (σ j)

private theorem nearestScale_one_le {m : ℝ} (hm : 1 ≤ m) : 1 ≤ BodyPlacement.nearestScale m := by
  have hfloor : (1 : ℕ) ≤ ⌊Real.sqrt (Real.sqrt m)⌋₊ :=
    Nat.le_floor (by simpa only [Nat.cast_one] using Real.one_le_sqrt.mpr (Real.one_le_sqrt.mpr hm))
  rw [QG.Scalar.Binding.nearestScale_eq (zero_le_one.trans hm)]
  split_ifs
  · exact one_le_pow₀ (by exact_mod_cast hfloor)
  · apply one_le_pow₀
    exact_mod_cast (hfloor.trans (Nat.le_succ _))

private theorem markerBand_le_two {a f : ℝ} (ha : 1 ≤ a)
    (h : f ∈ BodyPlacement.markerBand a) : f ≤ 2 := by
  change (∃ copy : Bool, Body.marker a copy f ≠ 0) ∨ Body.secondMarker a f at h
  rcases h with ⟨copy, h⟩ | h
  · have hlo := Real.one_le_rpow ha (show (0 : ℝ) ≤ 3 / 4 by norm_num)
    have hbase := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-1 / 2 : ℝ) ≤ 0 by norm_num)
    have hshift := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-3 / 4 : ℝ) ≤ 0 by norm_num)
    have hδ : (if copy then a ^ (-3 / 4 : ℝ) / 2 else 0) ≤ 1 / 2 := by
      cases copy
      · norm_num
      · simp only [ite_true]
        linarith
    unfold Body.marker baseBump at h
    have habs := lt_of_not_ge fun hn => h (ite_eq_right (not_lt_of_ge hn))
    have hupper := (abs_lt.mp habs).2
    by_contra! hbad
    have hdiff : (1 / 2 : ℝ) ≤ f - a ^ (-1 / 2 : ℝ) -
        (if copy then a ^ (-3 / 4 : ℝ) / 2 else 0) := by linarith
    have hLower := mul_le_mul (show (20 : ℝ) ≤ 20 * a ^ (3 / 4 : ℝ) by linarith)
      hdiff (by norm_num) (by positivity)
    linarith only [hupper, hLower]
  · have hbase := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-3 / 5 : ℝ) ≤ 0 by norm_num)
    unfold Body.secondMarker at h
    linarith only [(abs_le.mp h).2, hbase]

private theorem hardBand_clockFree {C m e : ℝ} (hw : Windows s C)
    (hm : threshold s < m) (he : e ∈ Body.hardBand m) :
    ¬ clockGroup (r s.1) sc e := by
  have h₁ : r s.1 ^ (56 / 100 : ℝ) * 25 ≤ threshold s := by
    unfold threshold
    calc
      _ ≤ r s.1 ^ (56 / 100 : ℝ) * r s.1 ^ (17 / 50 : ℝ) :=
        mul_le_mul_of_nonneg_left hw.hardFloor (Real.rpow_nonneg (radius_pos s).le _)
      _ = r s.1 ^ (9 / 10 : ℝ) := by rw [← Real.rpow_add (radius_pos s)]; congr 1; norm_num
  have h₂ : r s.1 ^ (56 / 100 : ℝ) < e := by
    change m / 25 < e ∧ e < m / 3 at he
    linarith only [h₁, hm, he.1]
  intro h
  exact (h₂.trans_le (by simpa [clockGroup] using h :
    e ∈ Icc (r s.1 ^ (54 / 100 : ℝ)) (r s.1 ^ (56 / 100 : ℝ))).2).false

/-- The filling and both scalar markers lie below the scalar clock band.
The stored partner does too, while the scalar hard shell lies above it. -/
theorem whole_clockFree {C e m τ : ℝ} (hw : Windows s C) (hm : threshold s < m)
    {v : x.H.E} (h : BodyPlacement.Whole x s e m τ C v) : ClockFree x s v := by
  have hm1 : 1 ≤ m :=
    (Real.one_le_rpow (radius_one_le s) (by norm_num : (0 : ℝ) ≤ 9 / 10)).trans hm.le
  have ha := nearestScale_one_le hm1
  intro n
  filter_upwards [h n] with k hk σ hv
  apply no_clock_iff.2
  intro j
  rcases (hk σ hv).1 j with hf | ⟨hsc, hb⟩
  · have hle := Real.rpow_le_one_of_one_le_of_nonpos ha (show (-1 / 4 : ℝ) ≤ 0 by norm_num)
    exact below_scalar_clock (hf.2.trans_lt (hle.trans_lt (by linarith only [hw.scalarFloor]))) (σ j)
  · rw [hsc]
    rcases hb with (hmark | hhard) | hpartner
    · exact below_scalar_clock ((markerBand_le_two ha hmark).trans_lt hw.scalarFloor) sc
    · exact hardBand_clockFree hw hm hhard
    · have hlt := Real.rpow_lt_rpow_of_exponent_lt hw.radius_lt
        (show (1 / 10 + 2 / 5 : ℝ) < 54 / 100 by norm_num)
      exact below_scalar_clock (hpartner.2.trans_lt ((mul_rpow_le hw).trans_lt hlt)) sc

private theorem clockFree_zero : ClockFree x s (0 : x.H.E) :=
  (clockFree_iff_fixed 0).2 (map_zero _)

private theorem clockFree_sum {α : Type*} [Fintype α] {v : α → x.H.E}
    (hv : ∀ a, ClockFree x s (v a)) : ClockFree x s (∑ a, v a) := by
  apply (clockFree_iff_fixed _).2
  rw [map_sum]
  exact Finset.sum_congr rfl fun a _ => (clockFree_iff_fixed _).1 (hv a)

private theorem restoreMultiplier_borel (t : ℝ) (X : Space3) :
    IsBoundedBorel (fun p : Four => forward 1 t (p.1 / c.mass) * cis (-⟪X,p.2⟫_ℝ / c.mass)) := by
  have hcis : Measurable cis := by
    unfold cis
    fun_prop
  refine ⟨((forwardBB 1 t).1.comp (measurable_fst.div_const _)).mul (hcis.comp (by fun_prop)),
    1, fun p => ?_⟩
  simp only [norm_mul, forwardNorm, cis, Complex.norm_exp_I_mul_ofReal, mul_one, le_rfl]

/-- Laboratory restoration acts by a joint-charge phase, so each
Cartesian momentum-spin support is preserved. -/
theorem restore_clockFree (t : ℝ) (X : Space3) {v : x.H.E} (h : ClockFree x s v) :
    ClockFree x s (restore x t X v) := by
  let S := sectors x
  let F := x.F
  let q (i : WaveIndex) (k : Shell i.1) := freeTotal c.hbar k
  let f (p : Four) := forward 1 t (p.1 / c.mass) * cis (-⟪X,p.2⟫_ℝ / c.mass)
  have hq (i : WaveIndex) : Measurable (q i) :=
    (ShellObservable.charge c.hbar).measurable i.1
  have hP (B : Set Four) (hB : MeasurableSet B) (w : x.H.E) (i : WaveIndex) :
      ∀ᵐ k ∂waveMeasure i,
        S.coordinate i (F.charge.P B w) k = if q i k ∈ B then S.coordinate i w k else 0 := by
    filter_upwards [F.particles B hB i.1 w, S.coordinate_ae i (F.charge.P B w),
      S.coordinate_ae i w] with k hk hc hw
    rw [hc]
    by_cases hB : q i k ∈ B
    · rw [ite_eq_left hB, hw]
      rw [ite_eq_left (show freeTotal c.hbar k ∈ B from hB)] at hk
      exact congrFun hk i.2
    · rw [ite_eq_right hB]
      rw [ite_eq_right (show freeTotal c.hbar k ∉ B from hB)] at hk
      exact congrFun hk i.2
  intro n
  have hW (σ : Spins n) :
      ∀ᵐ k : Shell n ∂volume, x.F.wave n (restore x t X v) k σ =
        f (freeTotal c.hbar k) * x.F.wave n v k σ := by
    filter_upwards [QG.Spectral.sectorBounded S.coordinate_sum hq hP
        (restoreMultiplier_borel (c := c) t X) v ⟨n, σ⟩,
      S.coordinate_ae ⟨n, σ⟩ (restore x t X v), S.coordinate_ae ⟨n, σ⟩ v] with k hk hc hv
    exact hc.symm.trans (hk.trans (congrArg (f (freeTotal c.hbar k) * ·) hv))
  filter_upwards [h n, ae_all_iff.mpr hW] with k hk hphase σ hv
  exact hk σ fun hz => hv (by rw [hphase, hz, mul_zero])

section Feed

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
variable {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
variable {b : Radius} {p : Body.Calibration b}
variable (G : Feed p P)

/-- The large resident branch of `joinBody` preserves the clock-free
support of the permitted travelling column. -/
theorem joinBody_high_clockFree (hw : Windows s G.bodies.C)
    (a : Fin 2) {m k : ℕ} (hm : 0 < m) (hhigh : threshold s < mass s m)
    {v y : x.H.E}
    (hy : Canonical.BH.IdleLaw.joinBody P G.bodies (.resident a m k) (G.permitted (.resident a m k) v) y) :
    ClockFree x s y := by
  let z := QG.ScalarModel.BH.IdleLaw.Slot.resident a m k
  have hv := G.cuts z v
  change (if threshold s < mass s m then _ else _) at hv
  rw [ite_eq_left hhigh] at hv
  by_cases hlabel : k < dimension P.d m
  · apply clockFree_product (whole_clockFree hw hhigh ((G.bodies.large m hm hhigh).whole ⟨k, hlabel⟩))
      (highTravel_clockFree hw hv)
    simpa only [Canonical.BH.IdleLaw.joinBody, dite_eq_left hlabel] using hy
  · simp only [Canonical.BH.IdleLaw.joinBody, dite_eq_right hlabel] at hy
    exact hy.symm ▸ clockFree_zero

/-- Coherent stored-partner multiplicities use the literal product law
from `Feed.high`. -/
theorem stored_clockFree (hw : Windows s G.bodies.C)
    (a : Fin 2) {m : ℕ} (j : Fin (dimension P.d m)) (hm : 0 < m)
    (hhigh : threshold s < mass s m) (l : P.partnerFrame.Index) (v : x.H.E) :
    ClockFree x s (G.stored (.resident a m j.val) l v) := by
  let z := QG.ScalarModel.BH.IdleLaw.Slot.resident a m j.val
  have hv := G.cuts z v
  change (if threshold s < mass s m then _ else _) at hv
  rw [ite_eq_left hhigh] at hv
  exact clockFree_product (whole_clockFree hw hhigh (G.partner.whole m hm hhigh j l))
    (highTravel_clockFree hw hv) (((G.high a m j hm hhigh).2 l).2 v)

/-- The exact placed output is clock-free. An invalid resident label
requires a zero input since the `Feed.high` laws apply to valid labels. -/
theorem place_clockFree (hw : Windows s G.bodies.C)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (l : Option P.partnerFrame.Index) (v : x.H.E)
    (hvalid : ∀ a m k, z = .resident a m k → k < dimension P.d m ∨ v = 0) :
    ClockFree x s (G.place z l v) := by
  unfold Feed.place
  split
  · rename_i hl
    cases l with
    | none =>
      exact lowRest_clockFree hw.radius_lt (by
        have h := G.cuts z v
        rw [ite_eq_right (not_lt_of_ge hl)] at h
        exact h)
    | some l =>
      change threshold s < mass s z.amount at hl
      cases z with
      | departed a date =>
        exact False.elim ((not_lt_of_ge (show mass s 0 ≤ threshold s by
          simp only [QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold]
          exact Real.rpow_nonneg (radius_pos s).le _)) hl)
      | resident a m k =>
        have hm : 0 < m := by
          by_contra! h
          have hz : m = 0 := Nat.eq_zero_of_le_zero h
          subst m
          simp only [Slot.amount, QG.ScalarModel.BH.IdleLaw.mass, Nat.cast_zero, zero_mul, threshold] at hl
          exact (not_lt_of_ge (Real.rpow_nonneg (radius_pos s).le _)) hl
        change threshold s < mass s m at hl
        by_cases hk : k < dimension P.d m
        · exact stored_clockFree G hw a ⟨k,hk⟩ hm hl l v
        · have hz := (hvalid a m k rfl).resolve_left hk
          rw [hz, map_zero]
          exact clockFree_zero
  · exact (show (0 : Op x.H) v = 0 from rfl).symm ▸ clockFree_zero

private theorem travelling_eq_zero_of_label (v : x.H.E) (g : Mat3)
    (e : PartnerFrame.Signs) (a : Fin 2) (m k : ℕ) (h : ¬ k < dimension P.d m)
    (l : Option P.partnerFrame.Index) (q : Four) :
    Canonical.BH.IdleLaw.travelling G v g e (.resident a m k) l q = 0 := by
  unfold Canonical.BH.IdleLaw.travelling
  apply Finset.sum_eq_zero
  intro j _
  have hm : ¬ (0 < m ∧ k < dimension P.d m) := fun hvalid => h hvalid.2
  simp only [Canonical.BH.IdleLaw.moving, dite_eq_right hm, map_zero]
  have hpair (u : x.H.E) : P.join.joint.pair u 0 = 0 := by
    rw [← inner_self_eq_zero (𝕜 := ℂ), P.join.joint.inner]
    simp
  rw [hpair, map_zero]

/-- The actual travelling columns vanish at invalid labels before
placement. The continued field is clock-free pointwise in the
laboratory coordinates for every incident vector and every frame. -/
theorem fieldContinued_clockFree (hw : Windows s G.bodies.C)
    (v : x.H.E) (g : Mat3) (e : PartnerFrame.Signs)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) (q : Four) :
    ClockFree x s (Canonical.BH.IdleLaw.fieldContinued G v g e z q) := by
  unfold Canonical.BH.IdleLaw.fieldContinued
  apply restore_clockFree
  apply clockFree_sum
  intro l
  apply place_clockFree G hw
  rintro a m k rfl
  by_cases h : k < dimension P.d m
  · exact Or.inl h
  · exact Or.inr (travelling_eq_zero_of_label G v g e a m k h l q)

end Feed

section Recoil

variable {H : Hilbert}

private theorem recoil_kernel_map (A : Op H) {u : Four → H.E} (hu : Integrable u)
    (p : Four) :
    recoilFourier (H := H) (fun q => A (u q)) p.1 p.2 =
      A (recoilFourier (H := H) u p.1 p.2) := by
  let phase (q : Four) := recoilPhase q.1 p.1 q.2 p.2
  have hc : Continuous phase := by
    unfold phase recoilPhase cis
    fun_prop
  have hnorm (q : Four) : ‖phase q‖ ≤ ‖((2 : ℂ) * (Real.pi : ℂ)) ^ 2‖⁻¹ := by
    simp only [phase, recoilPhase, norm_div, cis, Complex.norm_exp_I_mul_ofReal, one_div, le_rfl]
  have hi : Integrable (fun q => phase q • u q) :=
    hu.bdd_smul _ hc.aestronglyMeasurable (ae_of_all _ hnorm)
  change (∫ q : Four, phase q • A (u q)) = A (∫ q : Four, phase q • u q)
  simpa only [map_smul] using A.integral_comp_comm hi

/-- Every recoil transform with the stated signed kernel commutes on
all of `L²` with constant bounded operators on its Hilbert fibre. -/
theorem recoil_commute_compLp (T : RecoilTransform H) (A : Op H)
    (u : RecoilSpace H) :
    T.fourier (A.compLp u) = A.compLp (T.fourier u) := by
  let L : RecoilSpace H →L[ℂ] RecoilSpace H := A.compLpL 2 volume
  let E : Set (RecoilSpace H) := {u | T.fourier (L u) = L (T.fourier u)}
  have hclosed : IsClosed E := isClosed_eq
    (T.fourier.continuous.comp L.continuous) (L.continuous.comp T.fourier.continuous)
  let simple := (Lp.simpleFunc H.E 2 (volume : Measure Four) : Set (RecoilSpace H))
  have hsimple : simple ⊆ E := by
    intro u hu
    let v : Lp.simpleFunc H.E 2 (volume : Measure Four) := ⟨u, hu⟩
    have hi : Integrable (⇑u) :=
      ((SimpleFunc.memLp_iff_integrable (by norm_num) (by norm_num)).mp
        (Lp.simpleFunc.memLp v)).congr (Lp.simpleFunc.toSimpleFunc_eq_toFun v)
    have hL : Integrable (⇑(A.compLp u)) := (A.integrable_comp hi).congr (Filter.EventuallyEq.symm (A.coeFn_compLp u))
    change T.fourier (A.compLp u) = A.compLp (T.fourier u)
    apply Lp.ext
    filter_upwards [T.kernel u hi, T.kernel (A.compLp u) hL, A.coeFn_compLp (T.fourier u)]
      with p hp hAp hA
    rw [hAp, hA, hp, ← recoil_kernel_map A hi]
    apply integral_congr_ae
    filter_upwards [A.coeFn_compLp u] with q hq
    rw [hq]
  have hdense : Dense simple := Lp.simpleFunc.dense (by norm_num)
  exact closure_minimal hsimple hclosed (hdense u)

end Recoil

/-- Residual support holds almost everywhere after the full
Hilbert-valued recoil Fourier transform. -/
theorem recoil_clockFree (T : RecoilTransform x.H) (u : RecoilSpace x.H)
    (h : ∀ᵐ q ∂volume, ClockFree x s (u q)) :
    ∀ᵐ p ∂volume, ClockFree x s (T.fourier u p) := by
  let A := clockFreeCut x s
  have hu : A.compLp u = u := Lp.ext (by
    filter_upwards [A.coeFn_compLp u, h] with q hq hv
    rw [hq, (clockFree_iff_fixed _).1 hv])
  have hT := recoil_commute_compLp T A u
  rw [hu] at hT
  filter_upwards [A.coeFn_compLp (T.fourier u)] with p hp
  apply (clockFree_iff_fixed _).2
  exact hp.symm.trans (congrArg (fun z : RecoilSpace x.H => z p) hT.symm)

/-- The same support is preserved by a Bochner integral of integrable
clock-free vectors, including weighted recoil and radial columns. -/
theorem integral_clockFree {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} {v : Y → x.H.E}
    (hi : Integrable v μ) (hv : ∀ᵐ q ∂μ, ClockFree x s (v q)) :
    ClockFree x s (∫ q, v q ∂μ) := by
  apply (clockFree_iff_fixed _).2
  rw [← (clockFreeCut x s).integral_comp_comm hi]
  exact integral_congr_ae (hv.mono fun _ hq => (clockFree_iff_fixed _).1 hq)

/-- Any supplied `L²` representative of the literal placed field has
clock-free recoil coefficients. -/
theorem fieldContinued_recoil_clockFree
    {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
    {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
    {b : Radius} {p : Body.Calibration b}
    (G : Feed p P) (hw : Windows s G.bodies.C) (v : x.H.E) (g : Mat3)
    (e : PartnerFrame.Signs) (z : QG.ScalarModel.BH.IdleLaw.Slot) (u : RecoilSpace x.H)
    (hu : ⇑u =ᵐ[volume] Canonical.BH.IdleLaw.fieldContinued G v g e z) :
    ∀ᵐ q ∂volume, ClockFree x s (G.recoil.fourier u q) := by
  apply recoil_clockFree
  exact hu.mono fun q hq => hq ▸ fieldContinued_clockFree G hw v g e z q

section Packed

open QG.Canonical.BH.IdleLaw (PolygonRead polygonMeasure)

variable {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
variable {B : QG.Canonical.BH.System w f J F} {P : Opening B s}
variable {b : Radius} {p : Body.Calibration b}

private theorem packed_wave_congr (z : QG.ScalarModel.BH.IdleLaw.Slot) (e : PartnerFrame.Signs)
    {a b : Wave} (h : a =ᵐ[volume] b) (ζ : ℝ) (y : Shape41) :
    Canonical.BH.IdleLaw.clockRadial P z e a ζ y =
      Canonical.BH.IdleLaw.clockRadial P z e b ζ y := by
  have hGram (j : Fin P.packed.n) : waveGram (P.packed.key j) a = waveGram (P.packed.key j) b := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae h] with t ht
    rw [ht]
  simp only [Canonical.BH.IdleLaw.clockRadial, hGram]

private theorem waveCoefficient_adjoint (G : Feed p P) (A : Op x.H) (u : RecoilSpace x.H)
    (hu : ∀ᵐ q ∂volume, A (G.recoil.fourier u q) = G.recoil.fourier u q) :
    ∀ᵐ k : Space3 ∂volume, ∀ w : x.H.E,
      Canonical.BH.IdleLaw.waveCoefficient G (A.adjoint w) u k =ᵐ[volume]
        Canonical.BH.IdleLaw.waveCoefficient G w u k := by
  have h : ∀ᵐ q ∂(volume.prod volume), A (G.recoil.fourier u q) = G.recoil.fourier u q := hu
  have hSwap := (Measure.measurePreserving_swap (μ := (volume : Measure Space3))
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae h
  filter_upwards [Measure.ae_ae_of_ae_prod hSwap] with k hk w
  filter_upwards [hk] with η hη
  change A (G.recoil.fourier u (η,k)) = G.recoil.fourier u (η,k) at hη
  simp only [Canonical.BH.IdleLaw.waveCoefficient, A.adjoint_inner_left, hη]

private theorem polygon_nested_of_ae {μ : Measure Mat3} {E : PhysicalPolygonRead.Base → Prop}
    (h : ∀ᵐ q ∂polygonMeasure μ, E q) :
    ∀ᵐ g ∂μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume, E (g,k,ζ,y) := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with g hg
  filter_upwards [Measure.ae_ae_of_ae_prod hg] with k hk
  exact Measure.ae_ae_of_ae_prod hk

private theorem polygon_ae_of_nested {μ : Measure Mat3} {E : PhysicalPolygonRead.Base → Prop}
    (hM : MeasurableSet {q | E q})
    (h : ∀ᵐ g ∂μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume, E (g,k,ζ,y)) :
    ∀ᵐ q ∂polygonMeasure μ, E q := by
  apply (Measure.ae_prod_iff_ae_ae hM).2
  filter_upwards [h] with g hg
  apply (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left hM)).2
  filter_upwards [hg] with k hk
  exact (Measure.ae_prod_iff_ae_ae (measurable_prodMk_left (measurable_prodMk_left hM))).2 hk

/-- If the literal `places` comparison holds, its installed packed read
has clock-free residual Fock support under the original product measure.
The proof uses the coefficient identity and the essentially separable
range of the `L²` read. -/
theorem places_clockFree (G : Feed p P) (hw : Windows s G.bodies.C)
    (K : PolygonRead P) {v out : x.H.E} (hPlace : Canonical.BH.IdleLaw.places G K v out)
    (z : QG.ScalarModel.BH.IdleLaw.Slot) :
    ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (K.view z out q) := by
  let A := clockFreeCut x s
  let d (q : PhysicalPolygonRead.Base) := A (K.view z out q) - K.view z out q
  have hd : AEStronglyMeasurable d (polygonMeasure P.frame.μ) :=
    (A.continuous.comp_aestronglyMeasurable (Lp.aestronglyMeasurable (K.view z out))).sub
      (Lp.aestronglyMeasurable (K.view z out))
  have hin (probe : x.H.E) :
      ∀ᵐ g ∂P.frame.μ, ∀ᵐ k ∂volume, ∀ᵐ ζ ∂volume, ∀ᵐ y ∂volume,
        ⟪probe,d (g,k,ζ,y)⟫_ℂ = 0 := by
    filter_upwards [hPlace.2 z] with g hg
    obtain ⟨u, hRep, hRead⟩ := hg
    have hWave : ∀ᵐ k : Space3 ∂volume, ∀ a : PartnerFrame.Signs, ∀ w : x.H.E,
        Canonical.BH.IdleLaw.waveCoefficient G (A.adjoint w) (u a) k =ᵐ[volume]
          Canonical.BH.IdleLaw.waveCoefficient G w (u a) k := by
      apply ae_all_iff.mpr
      intro a
      apply waveCoefficient_adjoint G A (u a)
      exact (fieldContinued_recoil_clockFree G hw v g a z (u a) (hRep a)).mono
        fun _ hp => (clockFree_iff_fixed _).1 hp
    filter_upwards [hRead probe, hRead (A.adjoint probe), hWave] with k hk hkA hkk
    filter_upwards [hk, hkA] with ζ hζ hζA
    filter_upwards [hζ, hζA] with y hy hyA
    change ⟪probe,A (K.view z out (g,k,ζ,y)) - K.view z out (g,k,ζ,y)⟫_ℂ = 0
    rw [inner_sub_right, ← A.adjoint_inner_left, hyA, hy]
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro e _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun a => PartnerEntry.scalarFourier e b * a)
      (packed_wave_congr z e (hkk (e.1,b) probe) ζ y)
  have hm (probe : x.H.E) : (fun q => ⟪probe,d q⟫_ℂ) =ᵐ[polygonMeasure P.frame.μ] 0 := by
    have hsurrogate : ∀ᵐ q ∂polygonMeasure P.frame.μ, ⟪probe,hd.mk d q⟫_ℂ = 0 := by
      apply polygon_ae_of_nested
      · exact measurableSet_eq_fun
          ((innerSL ℂ probe).continuous.comp_stronglyMeasurable hd.stronglyMeasurable_mk).measurable
          measurable_const
      · filter_upwards [polygon_nested_of_ae hd.ae_eq_mk, hin probe] with g hg hp
        filter_upwards [hg, hp] with k hk hp
        filter_upwards [hk, hp] with ζ hζ hp
        filter_upwards [hζ, hp] with y hy hp
        rw [← hy, hp]
    filter_upwards [hd.ae_eq_mk, hsurrogate] with q hq hz
    exact (congrArg (fun t => ⟪probe,t⟫_ℂ) hq).trans hz
  obtain ⟨S, hS, hmem⟩ := hd.isSeparable_ae_range
  have hz : d =ᵐ[polygonMeasure P.frame.μ] 0 := by
    apply ae_eq_zero_of_forall_dual_of_isSeparable ℂ hS _ hmem
    intro l
    obtain ⟨probe, rfl⟩ := (InnerProductSpace.toDual ℂ x.H.E).surjective l
    simpa only [InnerProductSpace.toDual_apply_apply] using hm probe
  filter_upwards [hz] with q hq
  exact (clockFree_iff_fixed _).2 (sub_eq_zero.mp hq)

end Packed

end QG.Scalar.Microscopic.PhysicalPolygonResidualSupport
