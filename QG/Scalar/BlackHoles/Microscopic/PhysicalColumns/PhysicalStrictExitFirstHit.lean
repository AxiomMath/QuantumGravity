import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitWindow

/-! The real-age window at any visit certified on the same admitted seed. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Canonical QG.Recognition
open QG.Canonical.BH.IdleLaw (Feed)
open scoped Classical InnerProductSpace

namespace QG.Scalar.Microscopic.PhysicalStrictExitFirstHit

open PhysicalStationaryOpening (Family)
open PhysicalStrictExitContinuation (lastSector_of_native_window native_extraction_error windowCost)
open PhysicalStrictExitWindow
open private seed_initial from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictExitWindow
open private initial_slot extracted_free from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorExitComparison
open private period_pos from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private iterate_unitary_isometry from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

set_option autoImplicit false
set_option maxHeartbeats 900000

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x}
  {L : ℝ} {F : Barrier} {B : Canonical.BH.System w f L F}
  (A : Family B) (key : QG.Canonical.BH.IdleLaw.Live B) {b : Radius} {p : Body.Calibration b}

local notation "P" => A.table.atKey key

private theorem seed_empty_zero (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) :
    (P).transport.empty.toContinuousLinearMap.adjoint (QG.Canonical.BH.IdleLaw.seed G g e j) = 0 := by
  have h : PartnerComparison.initial (P).transport (P).initial ≤
      LinearMap.ker ((P).transport.empty.toContinuousLinearMap.adjoint.toLinearMap) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨⟨i, a⟩, rfl⟩
    change (P).transport.empty.toContinuousLinearMap.adjoint
      ((P).transport.body (P).initial i (some a) x.o) = 0
    apply ext_inner_left ℂ
    intro y
    rw [inner_zero_right, ContinuousLinearMap.adjoint_inner_right]
    let i₀ : Fin (dimension (P).d 0) := ⟨0, by simp [visit_dimension_zero]⟩
    change ⟪(partnerEmpty x (P).d (P).partnerFrame).toContinuousLinearMap y,
      partnerBody x (P).d (P).partnerFrame (P).initial i (some a) x.o⟫_ℂ = 0
    rw [← partnerBody_ground x (P).d (P).partnerFrame i₀]
    apply partnerBody_separate
    intro he
    have hnone : (none : Option (P).partnerFrame.Index) = some a :=
      congrArg (fun k : ℕ × ℕ × Option (P).partnerFrame.Index => k.2.2) he
    cases hnone
  exact h (seed_initial A key G g e j)

/-- Every sample in the window sees the later tail on the original seed.
The visit-zero empty leg vanishes, and positive visits use exterior propagation. -/
theorem admitted_window_samples_at (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) (N : ℕ) (age : ℝ) (Q : ℕ) {δ : ℝ}
    (hdate : ((N : ℝ) + Q) * period (P).d ≤ age)
    (htail : PartnerComparison.Finished (P).transport N δ (QG.Canonical.BH.IdleLaw.seed G g e j)) :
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
  have hi := seed_initial A key G g e j
  have hslot := initial_slot E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay
    (P).initial hi
  intro l hl
  let n := ⌊age / period (P).d⌋ + l
  have hn : (N : ℤ) ≤ n := (terminal_window_iff _ _ hT _ _).mpr hdate l hl
  have hn0 : 0 ≤ n := (Int.natCast_nonneg _).trans hn
  have hvisit : N ≤ n.toNat := by
    have hcast : (n.toNat : ℤ) = n := Int.toNat_of_nonneg hn0
    omega
  refine ⟨hn0, (htail.2 n.toNat hvisit).1, ?_⟩
  intro m
  change (P).transport.U^[m]
    ((P).transport.empty ((P).transport.empty.toContinuousLinearMap.adjoint ((P).transport.U^[n.toNat] v))) =
      (P).transport.empty ((P).walk.S^[m]
        ((P).transport.empty.toContinuousLinearMap.adjoint ((P).transport.U^[n.toNat] v)))
  by_cases hzero : n.toNat = 0
  · simp only [hzero, Function.iterate_zero_apply, v, seed_empty_zero, map_zero,
      Function.iterate_fixed (map_zero (P).transport.U),
      Function.iterate_fixed (map_zero (P).walk.S)]
  · exact extracted_free E.contact E.allocation E.partnerDesign E.exterior E.partnerClearance E.decay
      (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩) hslot (Nat.pos_of_ne_zero hzero) m

/-- The supplied margin in real time pays the indicated symmetric window. -/
theorem terminal_window_of_flight_at (N : ℕ) (age margin : ℝ) (hm : 0 ≤ margin)
    (hflight : (N : ℝ) * period (P).d + margin ≤ age) :
    let Q := ⌊margin / period (P).d⌋₊
    ((N : ℝ) + Q) * period (P).d ≤ age ∧ margin / period (P).d < 1 + (Q : ℝ) := by
  let T := period (P).d
  let Q := ⌊margin / T⌋₊
  have hT : 0 < T := period_pos (A.atKey key).d (A.atKey key).contact.spacing_pos
  have hQ : (Q : ℝ) * T ≤ margin :=
    (le_div_iff₀ hT).mp (Nat.floor_le (div_nonneg hm hT.le))
  change ((N : ℝ) + Q) * T ≤ age ∧ margin / T < 1 + (Q : ℝ)
  rw [add_mul, add_comm 1]
  exact ⟨(add_le_add le_rfl hQ).trans hflight, Nat.lt_floor_add_one (margin / T)⟩

/-- The same samples compare to the physical strong exit by adding the
exit discrepancy in `Finished` to the residual price. -/
theorem admitted_native_window_phys_at (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) (N : ℕ) (age : ℝ) (Q : ℕ) {δ : ℝ}
    (hdate : ((N : ℝ) + Q) * period (P).d ≤ age)
    (htail : PartnerComparison.Finished (P).transport N δ (QG.Canonical.BH.IdleLaw.seed G g e j)) :
    ∀ l ∈ Finset.Icc (-(Q : ℤ)) (Q : ℤ),
      let n := ⌊age / period (P).d⌋ + l
      let v := QG.Canonical.BH.IdleLaw.seed G g e j
      ‖(P).transport.empty.toContinuousLinearMap.adjoint (partnerSignedIterate (P).transport.U n v) -
          partnerSignedIterate (P).walk.S n ((P).transport.outPhys v)‖ ≤ 2 * δ := by
  intro l hl
  let n := ⌊age / period (P).d⌋ + l
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have h := admitted_window_samples_at A key G g e j N age Q hdate htail l hl
  change ‖(P).transport.empty.toContinuousLinearMap.adjoint (partnerSignedIterate (P).transport.U n v) -
      partnerSignedIterate (P).walk.S n ((P).transport.outPhys v)‖ ≤ 2 * δ
  rw [← (Int.toNat_of_nonneg h.1 : (n.toNat : ℤ) = n)]
  let u := (P).transport.empty.toContinuousLinearMap.adjoint ((P).transport.U^[n.toNat] v)
  let y := (P).walk.S^[n.toNat] ((P).transport.out v)
  let z := (P).walk.S^[n.toNat] ((P).transport.outPhys v)
  change ‖u - z‖ ≤ 2 * δ
  have huv : ‖u - y‖ ≤ δ :=
    (native_extraction_error (P).transport v n.toNat h.2.2).trans h.2.1
  have hyz : ‖y - z‖ ≤ δ := by
    dsimp only [y, z]
    rw [← dist_eq_norm, (iterate_unitary_isometry (P).walk.S n.toNat).dist_eq, dist_eq_norm, norm_sub_rev]
    exact htail.1
  rw [two_mul]
  exact (norm_sub_le_norm_sub_add_norm_sub u y z).trans (add_le_add huv hyz)

/-- The real-age sector and the native window price share one cap at any
cutoff certified by the original later tail and physical exit comparison. -/
theorem exists_admitted_flight_window_at (order : ℕ) :
    ∃ B₀ ≥ 0, ∃ B₁ ≥ 0, ∀ (k₀ : QG.Canonical.BH.IdleLaw.Live B),
      let P₀ := A.table.atKey k₀
      ∀ (G : Feed p P₀) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P₀.orient) (axis : Fin 3) (N : ℕ) (age margin : ℝ) {δ : ℝ},
        0 < margin → (N : ℝ) * period P₀.d + margin ≤ age →
        PartnerComparison.Finished P₀.transport N δ (QG.Canonical.BH.IdleLaw.seed G g e j) →
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        let Q := ⌊margin / period P₀.d⌋₊
        let cap := 2 * (B₀ * δ + B₁ / (margin / period P₀.d) ^ order)
        windowCost P₀.turn P₀.d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) (2 * δ)
          (‖v‖ + ‖P₀.transport.outPhys v‖) ≤ cap ∧
        ‖P₀.transport.lastSector P₀.turn age axis v -
          (if axis = 0 then P₀.transport.outPhys v else 0)‖ ≤ cap := by
  obtain ⟨B₀, hB₀, B₁, hB₁, hcost⟩ := exists_uniform_windowCost openingTurn_shape order
  refine ⟨2 * B₀, by positivity, B₁, hB₁, ?_⟩
  intro k₀ P₀ G g hg e j axis N age margin δ hm hflight htail
  let T := period P₀.d
  let Q := ⌊margin / T⌋₊
  let v := QG.Canonical.BH.IdleLaw.seed G g e j
  have hT : 0 < T := period_pos (A.atKey k₀).d (A.atKey k₀).contact.spacing_pos
  have h := terminal_window_of_flight_at A k₀ N age margin hm.le hflight
  have hδ := (norm_nonneg _).trans htail.1
  have hnorm : ‖v‖ + ‖P₀.transport.outPhys v‖ = 1 := by
    rw [P₀.transport.outPhys.norm_map, show ‖v‖ = 1 / 2 from admitted_seed_norm A k₀ G hg e j]
    norm_num
  have hturn : P₀.turn = openingTurn := rfl
  have hbound : windowCost P₀.turn P₀.d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) (2 * δ)
      (‖v‖ + ‖P₀.transport.outPhys v‖) ≤ 2 * (2 * B₀ * δ + B₁ / (margin / T) ^ order) := by
    rw [hnorm, hturn]
    have hkeep := hcost P₀.d age Q (show 0 ≤ 2 * δ by positivity) zero_le_one
    rw [mul_one, show B₀ * (2 * δ) = 2 * B₀ * δ by ring] at hkeep
    refine hkeep.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) (by norm_num))
    exact div_le_div_of_nonneg_left hB₁ (pow_pos (div_pos hm hT) _)
      (pow_le_pow_left₀ (div_nonneg hm.le hT.le) h.2.le _)
  have herror := lastSector_of_native_window P₀.transport P₀.shape age axis _
    v (P₀.transport.outPhys v) (2 * δ)
    (admitted_native_window_phys_at A k₀ G g e j N age Q h.1 htail)
  exact ⟨hbound, herror.trans hbound⟩

/-- A first-hit supplier can give its estimates at a single positive visit.
The original transport's two later tails and strong-exit comparison follow. -/
theorem admitted_finished_at_of_prefix (G : Feed p P) (g : Mat3) (e : PartnerFrame.Signs)
    (j : Fin (P).orient) (N : ℕ) (hN : 0 < N) {ε δ : ℝ}
    (hprefix : let v := QG.Canonical.BH.IdleLaw.seed G g e j
      ‖(P).transport.Uphys^[N] v - (P).transport.U^[N] v‖ ≤ ε)
    (hresidual : let v := QG.Canonical.BH.IdleLaw.seed G g e j
      ‖liveResidual (P).transport.empty ((P).transport.U^[N] v)‖ ≤ δ) :
    PartnerComparison.Finished (P).transport N (2 * (ε + δ)) (QG.Canonical.BH.IdleLaw.seed G g e j) := by
  let E := A.atKey key
  exact StationaryExterior.finished_of_prefix E.contact E.allocation E.partnerDesign E.exterior
    E.partnerClearance E.decay (P).initial N hN _ (seed_initial A key G g e j) hprefix hresidual

/-- On active keys the window price and the error to the physical strong
exit are rapid after the supplied visit and the real-time flight allowance. -/
theorem eventually_admitted_flight_window_at (n : ℕ) :
    ∀ᶠ R : ℝ in atTop, ∀ (k₀ : QG.Canonical.BH.IdleLaw.Live B),
      active R k₀.val.1 →
      let P₀ := A.table.atKey k₀
      ∀ (G : Feed p P₀) {g : Mat3}, spinFrame g → ∀ (e : PartnerFrame.Signs)
        (j : Fin P₀.orient) (axis : Fin 3) (N : ℕ) (age : ℝ),
        (N : ℝ) * period P₀.d + 2 * R ^ (5 / 2 : ℝ) ≤ age →
        let δ := r k₀.val.1 ^ (-((n : ℝ) + 1))
        let v := QG.Canonical.BH.IdleLaw.seed G g e j
        PartnerComparison.Finished P₀.transport N δ v →
        let Q := ⌊(2 * R ^ (5 / 2 : ℝ)) / period P₀.d⌋₊
        windowCost P₀.turn P₀.d age (Finset.Icc (-(Q : ℤ)) (Q : ℤ)) (2 * δ)
          (‖v‖ + ‖P₀.transport.outPhys v‖) ≤ R ^ (-(n : ℝ)) ∧
        ‖P₀.transport.lastSector P₀.turn age axis v -
          (if axis = 0 then P₀.transport.outPhys v else 0)‖ ≤ R ^ (-(n : ℝ)) := by
  let m : ℕ := 2 * (n + 1)
  let β : ℝ := (n : ℝ) + 1
  obtain ⟨B₀, hB₀, B₁, hB₁, hcost⟩ := exists_admitted_flight_window_at (p := p) A m
  let C := 2 * (B₀ * (4 : ℝ) ^ β + B₁)
  filter_upwards [eventually_active_period_le_sq (B := B), eventually_ge_atTop C,
    eventually_ge_atTop (1 : ℝ)] with R hperiod hRC hR k₀ hkey P₀ G g hg e j axis N age hflight δ v htail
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
  have hmargin : B₁ / (margin / T) ^ m ≤ B₁ * R ^ (-β) := by
    rw [Real.rpow_neg hR₀.le, ← div_eq_mul_inv, ← hpow]
    exact div_le_div_of_nonneg_left hB₁ (pow_pos (by positivity) _)
      (pow_le_pow_left₀ (by positivity) hratio _)
  have hseed : δ ≤ (4 : ℝ) ^ β * R ^ (-β) := by
    change r k₀.val.1 ^ (-β) ≤ _
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < R / 4)
      hkey.1 (neg_nonpos.mpr (by dsimp [β]; positivity))).trans_eq ?_
    rw [Real.div_rpow hR₀.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4),
      div_inv_eq_mul, mul_comm]
  have hbound : 2 * (B₀ * δ + B₁ / (margin / T) ^ m) ≤ R ^ (-(n : ℝ)) := by
    calc
      _ ≤ 2 * (B₀ * ((4 : ℝ) ^ β * R ^ (-β)) + B₁ * R ^ (-β)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (mul_le_mul_of_nonneg_left hseed hB₀) hmargin) (by norm_num)
      _ = C * R ^ (-β) := by dsimp only [C]; ring
      _ ≤ R * R ^ (-β) := mul_le_mul_of_nonneg_right hRC (by positivity)
      _ = R ^ (1 : ℝ) * R ^ (-β) := by rw [Real.rpow_one]
      _ = R ^ (-(n : ℝ)) := by
        rw [← Real.rpow_add hR₀]
        congr 1
        dsimp [β]
        ring
  have h := hcost k₀ G hg e j axis N age margin hm hflight htail
  exact ⟨h.1.trans hbound, h.2.trans hbound⟩

end QG.Scalar.Microscopic.PhysicalStrictExitFirstHit
