import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitPacked
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison
import QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularMarginal

/-! The original smooth ramp and the later terminal tail on the same
admitted seed pay a real-age window once its earliest visit is late enough. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Recognition
open QG.Canonical.BH.IdleLaw (Opening Feed Live stepAt)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictExitWindow

open PhysicalStrictExitContinuation (lastSector_of_residual_window nativeOld windowCost)
open PhysicalStationaryOpening (Family)
open private partnerWindow from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerComparisonBounds
open private period_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private energy_eq from QG.Scalar.BlackHoles.Evaporation.Clock.ClockPrecutAge
open private initial_slot extracted_free from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison

set_option autoImplicit false
set_option maxHeartbeats 750000

/-- The first sampled visit is at or beyond the terminal cutoff exactly
when the real age covers the cutoff plus the radius of the window. -/
theorem terminal_window_iff (T age : ℝ) (hT : 0 < T) (N Q : ℕ) :
    (∀ q ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ), (N : ℤ) ≤ ⌊age / T⌋ + q) ↔
      ((N : ℝ) + Q) * T ≤ age := by
  have hfloor : ((N : ℤ) + (Q : ℤ) : ℤ) ≤ ⌊age / T⌋ ↔
      ((N : ℝ) + Q) * T ≤ age := by
    rw [Int.le_floor, Int.cast_add, Int.cast_natCast, Int.cast_natCast, le_div_iff₀ hT]
  rw [← hfloor]
  constructor
  · intro h
    have hh := h (-(Q : ℤ)) (Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩)
    omega
  · intro h q hq
    have hq' := (Finset.mem_Icc.mp hq).1
    omega

/-- The absolute kept Fourier mass and the omitted Fourier mass of the
original two turn columns give a common cost bound at every real age. -/
theorem exists_uniform_windowCost {χ : ℝ → ℝ}
    (hχ : QG.ScalarModel.BH.step χ (Real.pi / 2) (3 * Real.pi / 2)) (order : ℕ) :
    ∃ A ≥ 0, ∃ C ≥ 0, ∀ {s : IdleLaw.Setting} (d : Mesh s)
      (age : ℝ) (Q : ℕ) {δ mass : ℝ}, 0 ≤ δ → 0 ≤ mass →
      windowCost χ d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) δ mass ≤
        2 * (A * δ + (C / (1 + (Q : ℝ)) ^ order) * mass) := by
  obtain ⟨A, hA, C, hC, hFourier⟩ := partnerFourier_constants hχ order
  refine ⟨A, hA, C, hC, ?_⟩
  intro s d age Q δ mass hδ hm
  let l := Int.fract (age / period d)
  have hl : l ∈ Set.Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
  change (∑ i : Fin 2,
    ((∑ q ∈ partnerWindow Q, ‖visitFourierCoeff (fun u => fractional χ l u i 0) q‖) * δ +
      (∑' q : {q : ℤ // q ∉ partnerWindow Q},
        ‖visitFourierCoeff (fun u => fractional χ l u i 0) q.val‖) * mass)) ≤ _
  calc
    _ ≤ ∑ _ : Fin 2, (A * δ + (C / (1 + (Q : ℝ)) ^ order) * mass) := by
      refine Finset.sum_le_sum fun i _ => ?_
      obtain ⟨hmass, htail⟩ := hFourier i l hl Q
      exact add_le_add (mul_le_mul_of_nonneg_right hmass hδ) (mul_le_mul_of_nonneg_right htail hm)
    _ = _ := by simp [mul_add]

/-- Uniformly on active opening keys, the original period is at most
the squared apparatus radius eventually. This uses the actual mass
range and the mesh bound on the fractional period dilation. -/
theorem eventually_active_period_le_sq {c : Constants} {x : Realized c} {w : Field x}
    {f : Factors x} {L : ℝ} {F : Barrier} {B : Canonical.BH.System w f L F} :
    ∀ᶠ R : ℝ in atTop, ∀ key : QG.Canonical.BH.IdleLaw.Live B, active R key.val.1 →
      ∀ d : Mesh key.val, period d ≤ R ^ 2 := by
  have hscale : Tendsto (fun R : ℝ => 9 * R) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 9)
  have hsmall := hscale.eventually ((isLittleO_log_rpow_rpow_atTop 2 (by norm_num : (0 : ℝ) < 1)).bound
    (show (0 : ℝ) < 1 / 108 by norm_num))
  filter_upwards [eventually_ge_atTop (10 : ℝ), hsmall] with R hR hlog key hkey d
  let mass := key.val.2.1
  have hmass₁ : 1 ≤ mass := by
    have hl : 0.45 * r key.val.1 ≤ mass := key.property.2.1.1
    have ha : R / 4 ≤ r key.val.1 := hkey.1
    linarith
  have hmass₂ : mass ≤ 9 * R := by
    have hu : mass ≤ 2.1 * r key.val.1 := key.property.2.1.2
    have ha : r key.val.1 ≤ 4 * R := hkey.2
    linarith
  have h9 : 0 ≤ 9 * R := by linarith
  have hlog₁ : 0 ≤ Real.log mass := Real.log_nonneg hmass₁
  have hlog₂ : Real.log mass ≤ Real.log (9 * R) :=
    Real.log_le_log (zero_lt_one.trans_le hmass₁) hmass₂
  have hlogsq : Real.log (9 * R) ^ 2 ≤ R / 12 := by
    change ‖Real.log (9 * R) ^ (2 : ℝ)‖ ≤ (1 / 108 : ℝ) * ‖(9 * R) ^ (1 : ℝ)‖ at hlog
    rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, Real.rpow_one,
      Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg h9] at hlog
    linarith
  have hs : Real.log mass ^ 2 ≤ R / 12 :=
    (pow_le_pow_left₀ hlog₁ hlog₂ 2).trans hlogsq
  have hε : 1 + d.ε ≤ 5 / 4 := by
    linarith only [d.allowed.2.2.2.2.2.1.2]
  have hε₀ : 0 ≤ 1 + d.ε := by
    linarith only [d.allowed.2.2.2.2.2.1.1]
  change (1 + d.ε) * mass * Real.log mass ^ 2 ≤ R ^ 2
  have hm : (1 + d.ε) * mass ≤ (5 / 4) * (9 * R) :=
    mul_le_mul hε hmass₂ (zero_le_one.trans hmass₁) (by norm_num)
  refine (mul_le_mul hm hs (sq_nonneg _) (by positivity)).trans ?_
  nlinarith only [sq_nonneg R]

section Admitted

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {L : ℝ} {F : Barrier} {B : Canonical.BH.System w f L F}
  (A : Family B) (key : QG.Canonical.BH.IdleLaw.Live B) {b : Radius} {p : Body.Calibration b}

local notation "P" => A.table.atKey key

private theorem seed_initial (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) : QG.Canonical.BH.IdleLaw.seed G g e j ∈ PartnerComparison.initial (P).transport (P).initial := by
  unfold QG.Canonical.BH.IdleLaw.seed PartnerEntry.seed
  dsimp only
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.sum_mem _ fun a _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, a⟩, rfl⟩)

private theorem noSlots_pos : 0 < (P).noSlots := by
  let E := A.atKey key
  change 0 < E.terminal.cutoff + terminalExtraSlots (r key.val.1)
  have h := Nat.ceil_pos.mpr (mul_pos (by norm_num : (0 : ℝ) < 8)
    (zero_lt_one.trans_le E.terminal.logRadius))
  unfold terminalExtraSlots
  omega

/-- The clamped count used by the installed observation agrees with
the real-age margin as soon as the tested window starts after visit zero. -/
theorem stepAt_terminal_window_iff (R u y : ℝ) (Q : ℕ) :
    (P).noSlots + Q ≤ stepAt P R u y ↔
      opens key.val + (((P).noSlots : ℝ) + Q) * period (P).d ≤ R ^ 3 * y - u := by
  let E := A.atKey key
  let T := period (P).d
  let age := R ^ 3 * y - u - opens key.val
  have hT : 0 < T := period_pos E.d E.contact.spacing_pos
  have hN := noSlots_pos A key
  have hK : 0 < (((P).noSlots : ℝ) + Q) * T := by
    have hR : 0 < ((P).noSlots : ℝ) := Nat.cast_pos.mpr hN
    positivity
  change (P).noSlots + Q ≤ ⌊max age 0 / T⌋₊ ↔ _
  rw [Nat.le_floor_iff (div_nonneg (le_max_right _ _) hT.le), Nat.cast_add, le_div_iff₀ hT,
    le_max_iff, or_iff_left (not_le.mpr hK)]
  change (((P).noSlots : ℝ) + Q) * T ≤ R ^ 3 * y - u - opens key.val ↔ _
  rw [le_sub_iff_add_le, add_comm _ (opens key.val)]

/-- Convert the actual flight margin after the terminal cutoff into
the largest symmetric window it covers. -/
theorem terminal_window_of_flight (age margin : ℝ) (hm : 0 ≤ margin)
    (hflight : ((P).noSlots : ℝ) * period (P).d + margin ≤ age) :
    let Q := ⌊margin / period (P).d⌋₊
    (((P).noSlots : ℝ) + Q) * period (P).d ≤ age ∧ margin / period (P).d < 1 + (Q : ℝ) := by
  let E := A.atKey key
  let T := period (P).d
  let Q := ⌊margin / T⌋₊
  have hT : 0 < T := period_pos E.d E.contact.spacing_pos
  have hQ : (Q : ℝ) * T ≤ margin :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hm hT.le))
  change (((P).noSlots : ℝ) + Q) * T ≤ age ∧ margin / T < 1 + (Q : ℝ)
  refine ⟨?_, ?_⟩
  · rw [add_mul]
    exact (add_le_add le_rfl hQ).trans hflight
  · rw [add_comm 1]
    exact Nat.lt_floor_add_one (margin / T)

/-- On the original opening, the later terminal tail and propagation supply
every visit in the symmetric window. The age is in the untranslated old
time coordinate, measured from the exact opening. -/
theorem admitted_window_samples (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) (age : ℝ) (Q : ℕ) {δ : ℝ}
    (hdate : (((P).noSlots : ℝ) + Q) * period (P).d ≤ age)
    (htail : PartnerComparison.Finished (P).transport (P).noSlots δ (QG.Canonical.BH.IdleLaw.seed G g e j)) :
    ∀ l ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
      let n := ⌊age / period (P).d⌋ + l
      let v := QG.Canonical.BH.IdleLaw.seed G g e j
      0 ≤ n ∧
      ‖liveResidual (P).transport.empty ((P).transport.U^[n.toNat] v)‖ ≤ δ ∧
      ∀ m : ℕ, (P).transport.U^[m]
        ((P).transport.empty ((P).transport.empty.toContinuousLinearMap.adjoint ((P).transport.U^[n.toNat] v))) =
          (P).transport.empty ((P).walk.S^[m]
            ((P).transport.empty.toContinuousLinearMap.adjoint ((P).transport.U^[n.toNat] v))) := by
  let E := A.atKey key
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have hT : 0 < period (P).d := period_pos E.d E.contact.spacing_pos
  have hpos := noSlots_pos A key
  have hi := seed_initial A key G g e j
  have hslot := initial_slot E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay
    (P).initial hi
  intro l hl
  let n := ⌊age / period (P).d⌋ + l
  have hn : ((P).noSlots : ℤ) ≤ n := (terminal_window_iff _ _ hT _ _).mpr hdate l hl
  have hn0 : 0 ≤ n := (Int.natCast_nonneg _).trans hn
  have hvisit : (P).noSlots ≤ n.toNat := by
    have hcast : Int.ofNat n.toNat = n := Int.toNat_of_nonneg hn0
    omega
  refine ⟨hn0, ?_, ?_⟩
  · exact (htail.2 n.toNat hvisit).1
  · intro m
    exact extracted_free E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hslot (hpos.trans_le hvisit) m

/-- The same admitted column, at a date with the full terminal window,
compares to its original strong exit at real age. -/
theorem admitted_lastSector_error (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) (axis : Fin 3) (age : ℝ) (Q : ℕ) {δ : ℝ}
    (hdate : (((P).noSlots : ℝ) + Q) * period (P).d ≤ age)
    (htail : PartnerComparison.Finished (P).transport (P).noSlots δ (QG.Canonical.BH.IdleLaw.seed G g e j)) :
    let v := QG.Canonical.BH.IdleLaw.seed G g e j
    ‖(P).transport.lastSector (P).turn age axis v - (if axis = 0 then (P).transport.out v else 0)‖ ≤
      windowCost (P).turn (P).d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) δ (2 * ‖v‖) := by
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have hs := admitted_window_samples A key G g e j age Q hdate htail
  have h := lastSector_of_residual_window (P).transport (P).shape age axis
    (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) v δ
    (fun l hl => (hs l hl).1) (fun l hl => (hs l hl).2.2) (fun l hl => (hs l hl).2.1)
  rw [(P).transport.out.norm_map, ← two_mul] at h
  exact h

/-- The original ideal terminal column fixes the half-norm of the
literal seed on each physical spin frame. -/
theorem admitted_seed_norm (G : Feed p P) {g : Mat3} (hg : spinFrame g)
    (e : PartnerFrame.Signs) (j : Fin (P).orient) :
    ‖QG.Canonical.BH.IdleLaw.seed G g e j‖ = 1 / 2 := by
  have h := QG.Scalar.Evaporation.terminalSeed_inner P G hg e (ket j) (ket j)
  change ⟪(P).transport.out (QG.Canonical.BH.IdleLaw.seed G g e j),
    (P).transport.out (QG.Canonical.BH.IdleLaw.seed G g e j)⟫_ℂ = _ at h
  have hk : ‖(ket j : (Dits (P).orient).E)‖ = 1 :=
    (EuclideanSpace.basisFun _ ℂ).norm_eq_one _
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, (P).transport.out.norm_map, hk] at h
  have h' := congrArg Complex.re h
  have hn : ‖QG.Canonical.BH.IdleLaw.seed G g e j‖ ^ 2 = (1 / 2 : ℝ) ^ 2 := by
    norm_num [Complex.div_re, pow_two, Complex.mul_re] at h' ⊢
    exact h'
  exact (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp hn

/-- The original smooth ramp gives one real-age error bound for all opening keys, admitted
frames, signs and incident orientations. Assume the exact later terminal tail on the seed.
-/
theorem exists_admitted_lastSector_uniform_error (order : ℕ) :
    ∃ B₀ ≥ 0, ∃ B₁ ≥ 0, ∀ (k₀ : QG.Canonical.BH.IdleLaw.Live B),
      let P₀ := A.table.atKey k₀
      ∀ (G : Feed p P₀) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P₀.orient) (axis : Fin 3) (age : ℝ) (Q : ℕ) {δ : ℝ},
        (P₀.noSlots + (Q : ℝ)) * period P₀.d ≤ age →
        PartnerComparison.Finished P₀.transport P₀.noSlots δ (QG.Canonical.BH.IdleLaw.seed G g e j) →
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        let bound := 2 * (B₀ * δ + B₁ / (1 + (Q : ℝ)) ^ order)
        windowCost P₀.turn P₀.d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) δ
          (‖v‖ + ‖P₀.transport.out v‖) ≤ bound ∧
        ‖P₀.transport.lastSector P₀.turn age axis v - (if axis = 0 then P₀.transport.out v else 0)‖ ≤ bound := by
  obtain ⟨B₀, hB₀, B₁, hB₁, hcost⟩ := exists_uniform_windowCost openingTurn_shape order
  refine ⟨B₀, hB₀, B₁, hB₁, ?_⟩
  intro k₀ P₀ G g hg e j axis age Q δ hdate htail
  have hδ := (norm_nonneg _).trans htail.1
  have hnorm : 2 * ‖QG.Canonical.BH.IdleLaw.seed G g e j‖ = 1 := by
    rw [admitted_seed_norm A k₀ G hg]
    norm_num
  have hprice := admitted_lastSector_error A k₀ G g e j axis age Q hdate htail
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have h := hcost P₀.d age Q hδ (zero_le_one : (0 : ℝ) ≤ 1)
  have hbound : windowCost P₀.turn P₀.d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) δ (2 * ‖v‖) ≤
      2 * (B₀ * δ + B₁ / (1 + (Q : ℝ)) ^ order) := by
    change 2 * ‖v‖ = 1 at hnorm
    have hturn : P₀.turn = openingTurn := rfl
    rw [hnorm, hturn]
    simpa only [mul_one] using h
  exact ⟨by simpa only [P₀.transport.out.norm_map, ← two_mul] using hbound,
    hprice.trans hbound⟩

/-- At a supplied flight margin after the installed terminal date, the
actual real-age error has the original finite-visit tail and an inverse
power of the margin in units of the visit period. -/
theorem exists_admitted_flight_uniform_error (order : ℕ) :
    ∃ B₀ ≥ 0, ∃ B₁ ≥ 0, ∀ (k₀ : QG.Canonical.BH.IdleLaw.Live B),
      let P₀ := A.table.atKey k₀
      ∀ (G : Feed p P₀) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P₀.orient) (axis : Fin 3) (age margin : ℝ) {δ : ℝ},
        0 < margin → (P₀.noSlots : ℝ) * period P₀.d + margin ≤ age →
        PartnerComparison.Finished P₀.transport P₀.noSlots δ (QG.Canonical.BH.IdleLaw.seed G g e j) →
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        ‖P₀.transport.lastSector P₀.turn age axis v - (if axis = 0 then P₀.transport.out v else 0)‖ ≤
          2 * (B₀ * δ + B₁ / (margin / period P₀.d) ^ order) := by
  obtain ⟨B₀, hB₀, B₁, hB₁, hcost⟩ := exists_admitted_lastSector_uniform_error (p := p) A order
  refine ⟨B₀, hB₀, B₁, hB₁, ?_⟩
  intro k₀ P₀ G g hg e j axis age margin δ hm hflight htail
  let T := period P₀.d
  let Q := ⌊margin / T⌋₊
  have hT : 0 < T := period_pos (A.atKey k₀).d (A.atKey k₀).contact.spacing_pos
  have h := terminal_window_of_flight A k₀ age margin hm.le hflight
  have hprice := (hcost k₀ G hg e j axis age Q h.1 htail).2
  refine hprice.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
  exact div_le_div_of_nonneg_left hB₁ (pow_pos (div_pos hm hT) _)
    (pow_le_pow_left₀ (div_nonneg hm.le hT.le) h.2.le _)

/-- The specified flight allowance gives every inverse power on active
keys, conditional on the actual later tail and the flight allowance
measured from the selected cutoff of the installed opening. -/
theorem eventually_admitted_flight_error (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (k₀ : QG.Canonical.BH.IdleLaw.Live B),
      active R k₀.val.1 →
      let P₀ := A.table.atKey k₀
      ∀ (G : Feed p P₀) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P₀.orient) (axis : Fin 3) (age : ℝ),
        (P₀.noSlots : ℝ) * period P₀.d + 2 * R ^ (5 / 2 : ℝ) ≤ age →
        PartnerComparison.Finished P₀.transport P₀.noSlots (r k₀.val.1 ^ (-((n : ℝ) + 1)))
          (QG.Canonical.BH.IdleLaw.seed G g e j) →
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        ‖P₀.transport.lastSector P₀.turn age axis v - (if axis = 0 then P₀.transport.out v else 0)‖ ≤
          R ^ (-(n : ℝ)) := by
  let m : ℕ := 2 * (n + 1)
  let β : ℝ := (n : ℝ) + 1
  obtain ⟨B₀, hB₀, B₁, hB₁, hcost⟩ := exists_admitted_flight_uniform_error (p := p) A m
  let C := 2 * (B₀ * (4 : ℝ) ^ β + B₁)
  filter_upwards [eventually_active_period_le_sq (B := B), eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with R hperiod hRC hR k₀ hkey P₀ G g hg e j axis age hflight htail
  let T := period P₀.d
  let margin := 2 * R ^ (5 / 2 : ℝ)
  have hR₀ : 0 < R := zero_lt_one.trans_le hR
  have hT : 0 < T := period_pos (A.atKey k₀).d (A.atKey k₀).contact.spacing_pos
  have hm : 0 < margin := by dsimp [margin]; positivity
  have hratio : R ^ (1 / 2 : ℝ) ≤ margin / T := by
    apply (le_div_iff₀ hT).mpr
    calc
      _ ≤ R ^ (1 / 2 : ℝ) * R ^ (2 : ℕ) :=
        mul_le_mul_of_nonneg_left (hperiod k₀ hkey P₀.d) (by positivity)
      _ = R ^ (5 / 2 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hR₀]
        norm_num
      _ ≤ margin := by
        dsimp [margin]
        linarith [Real.rpow_nonneg hR₀.le (5 / 2 : ℝ)]
  have hpow : (R ^ (1 / 2 : ℝ)) ^ m = R ^ β := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hR₀.le]
    congr 1
    dsimp [m, β]
    push_cast
    ring
  have hmarginBound : B₁ / (margin / T) ^ m ≤ B₁ * R ^ (-β) := by
    rw [Real.rpow_neg hR₀.le, ← div_eq_mul_inv, ← hpow]
    exact div_le_div_of_nonneg_left hB₁ (pow_pos (by positivity) _)
      (pow_le_pow_left₀ (by positivity) hratio _)
  have hseedBound : r k₀.val.1 ^ (-β) ≤ (4 : ℝ) ^ β * R ^ (-β) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R / 4)
      hkey.1 (neg_nonpos.mpr (by dsimp [β]; positivity))).trans_eq ?_
    rw [Real.div_rpow hR₀.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), div_inv_eq_mul, mul_comm]
  have h := hcost k₀ G hg e j axis age margin hm hflight htail
  refine h.trans ?_
  calc
    _ ≤ 2 * (B₀ * ((4 : ℝ) ^ β * R ^ (-β)) + B₁ * R ^ (-β)) :=
      mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hseedBound hB₀) hmarginBound) (by norm_num)
    _ = C * R ^ (-β) := by dsimp only [C]; ring
    _ ≤ R * R ^ (-β) := mul_le_mul_of_nonneg_right hRC (by positivity)
    _ = R ^ (1 : ℝ) * R ^ (-β) := by rw [Real.rpow_one]
    _ = R ^ (-(n : ℝ)) := by
      rw [← Real.rpow_add hR₀]
      congr 1
      dsimp [β]
      ring

/-- If the left edge of the guard already lies beyond the complete
terminal window, the early squared old-field mass is bounded by the
original discarded translating spectrum. The actual precut remains
in place. -/
theorem precut_early_error (G : Feed p P) (v : x.H.E) (j : Fin (P).orient) (Q : ℕ)
    (hguard : opens key.val + (((P).noSlots : ℝ) + Q) * period (P).d ≤
      4 * r key.val.1 * B.clock.s.h key.val.1) :
    let cutoff := opens key.val + (((P).noSlots : ℝ) + Q) * period (P).d
    ∫ q : Four in {q | q.1 < cutoff}, ‖G.precut.apply (G.old j v) q‖ ^ 2 ≤
      ∫ q in (QG.Canonical.Precut.translatingWindow key.val)ᶜ,
        ‖G.precut.fourier (G.precut.guarded (G.old j v)) q‖ ^ 2 := by
  let cutoff := opens key.val + (((P).noSlots : ℝ) + Q) * period (P).d
  let S : Set Four := {q | q.1 < cutoff}
  let u := G.old j v
  let old := G.precut.apply u
  let ref := QG.Scalar.Evaporation.ClockPrecutAge.ageOnly G.precut u
  let d := old - ref
  have hS : MeasurableSet S := measurableSet_lt continuous_fst.measurable measurable_const
  have hsubset : tsupport (P).radial ⊆ Set.Ici cutoff := by
    intro t ht
    exact hguard.trans ((P).guard.2.2.2 ht).1
  have href := QG.Scalar.Evaporation.ClockPrecutAge.ageOnly_support G.precut u hsubset
  calc
    (∫ q in S, ‖old q‖ ^ 2) = ∫ q in S, ‖d q‖ ^ 2 := by
      apply integral_congr_ae
      change ∀ᵐ q ∂volume.restrict S, ‖old q‖ ^ 2 = ‖d q‖ ^ 2
      rw [ae_restrict_iff' hS]
      filter_upwards [href, Lp.coeFn_sub old ref] with q hq hd hmem
      have hnot : q.1 ∉ Set.Ici cutoff := by
        change ¬ cutoff ≤ q.1
        exact not_le.mpr (show q.1 < cutoff from hmem)
      rw [hd, Pi.sub_apply, hq hnot, sub_zero]
    _ ≤ ∫ q, ‖d q‖ ^ 2 :=
      setIntegral_le_integral ((Lp.memLp d).integrable_norm_pow (by decide))
        (ae_of_all _ fun _ => sq_nonneg _)
    _ = ‖d‖ ^ 2 := (energy_eq d).symm
    _ ≤ _ := QG.Scalar.Evaporation.ClockPrecutAge.apply_ageOnly_error G.precut u

end Admitted

end QG.Scalar.Microscopic.PhysicalStrictExitWindow
