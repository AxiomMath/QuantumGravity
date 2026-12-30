import QG.Scalar.BlackHoles.Records.OpticalTransport.GuardedRelay
import QG.Scalar.BlackHoles.Records.Histories.PoweredTerminalCrossing
import QG.Scalar.BlackHoles.Records.Histories.ThermalScheduleBounds
import QG.Scalar.BlackHoles.Records.Histories.Timing

/-! Calendar and exact body-bank chronology for the guarded relays. -/

noncomputable section
open Filter Set
open scoped Classical Topology
namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}

private theorem relayWidth_pos (hR : 0 < R) : 0 < Lw d R :=
  Real.rpow_pos_of_pos hR _

private def relaySlotWidth (t : Schedule F d R s₀) : ℝ :=
  τ₀ d * R / (t.slots : ℝ)

private theorem relaySlotWidth_pos (t : Schedule F d R s₀) (hR : 0 < R) :
    0 < relaySlotWidth t :=
  div_pos (mul_pos (thermalTau_pos _) hR) (Nat.cast_pos.mpr t.nonempty)

/-- Allocate up to half a tick to launch, keeping at least two guide
lengths between the contact and the start of launch. -/
def relayLaunchFirst (t : Schedule F d R s₀) (u : t.Port) : ℝ :=
  portTime t u - min (2 * Lw d R) (relaySlotWidth t / 2)

theorem relayLaunch_margin (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    t.date u < relayLaunchFirst t u ∧ relayLaunchFirst t u < portTime t u := by
  have hL := relayWidth_pos (d := d) hR
  have hm := min_le_left (2 * Lw d R) (relaySlotWidth t / 2)
  refine ⟨?_, sub_lt_self _ (lt_min (by positivity) (half_pos (relaySlotWidth_pos t hR)))⟩
  unfold relayLaunchFirst portTime
  linarith

theorem relayLaunch_separated (t : Schedule F d R s₀) (hR : 0 < R)
    {u v : t.Port} (huv : u < v) :
    portTime t u ≤ relayLaunchFirst t v := by
  have hw := relaySlotWidth_pos t hR
  have hn : (u.val : ℝ) + 1 ≤ (v.val : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt huv
  have hgap : portTime t u + relaySlotWidth t ≤ portTime t v := by
    unfold portTime Schedule.date
    change loadTime R + 3 + (u.val + 1 : ℝ) * τ₀ d * R / t.slots + 4 * Lw d R +
      relaySlotWidth t ≤ loadTime R + 3 + (v.val + 1 : ℝ) * τ₀ d * R / t.slots + 4 * Lw d R
    have hu (k : ℝ) : k * τ₀ d * R / t.slots = k * relaySlotWidth t := by
      unfold relaySlotWidth
      ring
    rw [hu, hu]
    nlinarith only [mul_le_mul_of_nonneg_right hn hw.le]
  unfold relayLaunchFirst
  linarith only [hgap, hw, min_le_right (2 * Lw d R) (relaySlotWidth t / 2)]

theorem relayReceive_margin (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (u : t.Port) : portTime t u < L.recv u := by
  have hL := relayWidth_pos (d := d) hR
  have hg := aperture_flow_monotone_nonneg L.slit hR (self_mem_Ici (a := (0 : ℝ)))
    (mem_Ici.mpr (hm (L.recv u))) (hm (L.recv u))
  have hmin : 4 * Lw d R ≤ L.slit.G (L.m (L.recv u)) (4 * Lw d R) := by
    simpa only [(L.slit.flow _).1] using hg
  linarith only [hmin, hL, L.delivered.2 u]

private def relayReadFloor (L : Route t) (u : t.Port) : ℝ :=
  if h : 0 < u.val then max (portTime t u) (L.recv ⟨u.val - 1, by omega⟩)
  else portTime t u

/-- Use the latter half of the available receive gap, capped at a
quarter tick to keep the packet inside the aperture at the first port. -/
def relayReadFirst (L : Route t) (u : t.Port) : ℝ :=
  max ((relayReadFloor L u + L.recv u) / 2) (L.recv u - relaySlotWidth t / 4)

theorem relayRead_margin (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (u : t.Port) : portTime t u ≤ relayReadFirst L u ∧ relayReadFirst L u < L.recv u := by
  have hrecv := relayReceive_margin L hR hm u
  have hfloor : portTime t u ≤ relayReadFloor L u ∧ relayReadFloor L u < L.recv u := by
    unfold relayReadFloor
    split
    · rename_i h
      exact ⟨le_max_left _ _, max_lt hrecv (L.delivered.1 (show
        (⟨u.val - 1, by omega⟩ : t.Port) < u from Nat.sub_lt h zero_lt_one))⟩
    · exact ⟨le_rfl, hrecv⟩
  unfold relayReadFirst
  refine ⟨le_trans (by linarith only [hfloor.1, hfloor.2]) (le_max_left _ _), max_lt ?_ ?_⟩
  · linarith only [hfloor.2]
  · linarith only [relaySlotWidth_pos t hR]

theorem relayRead_width_upper (L : Route t) (u : t.Port) :
    L.recv u - relayReadFirst L u ≤ relaySlotWidth t / 4 := by
  unfold relayReadFirst
  linarith only [le_max_right ((relayReadFloor L u + L.recv u) / 2) (L.recv u - relaySlotWidth t / 4)]

theorem relayRead_separated (L : Route t) {u v : t.Port} (huv : u < v) :
    L.recv u ≤ relayReadFirst L v := by
  have hv : 0 < v.val := Nat.zero_lt_of_lt huv
  let prev : t.Port := ⟨v.val - 1, by omega⟩
  have hp : u ≤ prev := by
    change u.val < v.val at huv
    change u.val ≤ v.val - 1
    omega
  have hprev : L.recv u ≤ L.recv prev := L.delivered.1.monotone hp
  have hv' : L.recv u ≤ L.recv v := (L.delivered.1 huv).le
  unfold relayReadFirst relayReadFloor
  rw [dite_eq_left hv]
  refine le_trans ?_ (le_max_left _ _)
  linarith only [hv', hprev, le_max_right (portTime t v) (L.recv prev)]

/-- Terminal body tick, retaining the arming endpoint even for an empty
calendar. -/
def relayBodyEnd (t : Schedule F d R s₀) : ℝ :=
  loadTime R + 3 + t.rounds * (τ₀ d * R)

theorem relayBodyEnd_ge_date (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    t.date u ≤ relayBodyEnd t := by
  have hn : (u.val + 1 : ℝ) ≤ (t.slots : ℝ) * t.rounds := by
    exact_mod_cast Nat.succ_le_of_lt u.isLt
  have hs : 0 < (t.slots : ℝ) := Nat.cast_pos.mpr t.nonempty
  have hw := (mul_pos (thermalTau_pos d) hR).le
  unfold Schedule.date relayBodyEnd
  apply add_le_add_right
  apply (div_le_iff₀ hs).mpr
  nlinarith only [mul_le_mul_of_nonneg_right hn hw]

def relayReturnFirst (t : Schedule F d R s₀) : ℝ :=
  relayBodyEnd t + 9 * Lw d R

def relayReturnLast (t : Schedule F d R s₀) : ℝ :=
  relayBodyEnd t + 10 * Lw d R

def relayTestTime (t : Schedule F d R s₀) : ℝ :=
  max (loadTime R + R ^ 2) (relayBodyEnd t + 11 * Lw d R)

theorem relayReturn_order (t : Schedule F d R s₀) (hR : 0 < R) :
    loadTime R + 3 ≤ relayReturnFirst t ∧
      relayReturnFirst t < relayReturnLast t ∧ relayReturnLast t < relayTestTime t := by
  have hL := relayWidth_pos (d := d) hR
  have hw := mul_nonneg (Nat.cast_nonneg t.rounds) (mul_pos (thermalTau_pos d) hR).le
  have htest : relayBodyEnd t + 11 * Lw d R ≤ relayTestTime t := le_max_right _ _
  unfold relayReturnFirst relayReturnLast relayBodyEnd at *
  exact ⟨by linarith only [hL, hw], by linarith only [hL], by linarith only [hL, htest]⟩

theorem relayReceive_le_returnFirst (L : Route t) (hR : 0 < R) (hm : ∀ q, 0 ≤ L.m q)
    (u : t.Port) : L.recv u ≤ relayReturnFirst t := by
  have hdelay := le_trans (le_abs_self _) (route_receive_bound L hR hm u).2
  unfold relayReturnFirst
  linarith only [hdelay, relayBodyEnd_ge_date t hR u]

theorem relayTest_support_budget (t : Schedule F d R s₀) (hR : 0 < R) :
    poweredLastSupportDate t ≤ relayTestTime t ∧
      relayTestTime t ≤ poweredLastSupportDate t + 7 * Lw d R := by
  have hL := relayWidth_pos (d := d) hR
  have ht : relayBodyEnd t = (t.endDate + t.duration) * R ^ 3 + 3 := by
    unfold relayBodyEnd Schedule.duration loadTime
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · unfold poweredLastSupportDate relayTestTime
    rw [ht]
    exact max_le_max le_rfl (by linarith only [hL])
  · apply max_le
    · have h := le_max_left (loadTime R + R ^ 2)
        ((t.endDate + t.duration) * R ^ 3 + 3 + 4 * Lw d R)
      unfold poweredLastSupportDate
      linarith only [h, hL]
    · have h := le_max_right (loadTime R + R ^ 2)
        ((t.endDate + t.duration) * R ^ 3 + 3 + 4 * Lw d R)
      unfold poweredLastSupportDate
      rw [ht]
      linarith only [h]

theorem relayTest_padding_tendsto (d : Mesh) :
    Tendsto (fun R : ℝ => 7 * Lw d R / R ^ 3) atTop (𝓝 0) := by
  have hζ : 0 < 2 - d.ζ := by linarith [d.positive.2.2.1.2]
  have h := (tendsto_rpow_neg_atTop hζ).const_mul (7 : ℝ)
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
  rw [mul_div_assoc, Lw, ← Real.rpow_natCast, ← Real.rpow_sub hR]
  congr 2
  push_cast
  ring

/-- The launch guard fits the relay guard at the radii used by the pilot. -/
theorem relay_launchGuard_le_cap (d : Mesh) {R : ℝ} (hR : 2 ≤ R) :
    guard d R ≤ ⌊R^6⌋₊ := by
  have hR₁ : 1 ≤ R := by linarith
  have hR₀ : 0 ≤ R := by linarith
  have hloan : loan d.ζ R ≤ R := by
    calc
      loan d.ζ R = R ^ (2 * d.ζ) := rfl
      _ ≤ R ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hR₁ (by
        linarith [d.positive.2.2.1.2])
      _ = R := Real.rpow_one _
  have hceil : (⌈loan d.ζ R⌉₊ : ℝ) ≤ loan d.ζ R + 1 := by
    exact (Nat.ceil_lt_add_one (Real.rpow_nonneg hR₀ _)).le
  apply Nat.le_floor
  change (⌈loan d.ζ R⌉₊ : ℝ) ≤ R^6
  have hpow : R^2 ≤ R^6 := pow_le_pow_right₀ hR₁ (by norm_num)
  have hquad := mul_nonneg (sub_nonneg.mpr hR) hR₀
  linarith only [hceil, hloan, hpow, hquad, hR]

theorem relayStartCap_of_mass (d : Mesh) {R M : ℝ} {s₀ : ℕ}
    (hR : 0 < R) (hM : M ≤ d.δ * R ^ 4) (hmass : massLevel d R s₀ ≤ M * R) :
    s₀ ≤ ⌊R^6⌋₊ := by
  apply Nat.le_floor
  apply (le_of_mul_le_mul_right (a := d.δ) · d.positive.2.1)
  calc
    (s₀ : ℝ) * d.δ = massLevel d R s₀ * R := by
      unfold massLevel gap
      field_simp
    _ ≤ (M * R) * R := mul_le_mul_of_nonneg_right hmass hR.le
    _ = M * R^2 := by ring
    _ ≤ (d.δ * R^4) * R^2 := mul_le_mul_of_nonneg_right hM (sq_nonneg R)
    _ = R^6 * d.δ := by ring

theorem relayHop_preserves_cap {r : PortOccupations t}
    (hr : ∀ u j, r u j ≤ ⌊R^6⌋₊) (u : t.Port) (j : Fin (relays d R)) :
    ∀ v k, hop r u j v k ≤ ⌊R^6⌋₊ := by
  intro v k
  rw [relayHop_apply_live _ u j ⟨hr u j.castSucc, hr u j.succ⟩]
  split
  · exact hr _ _
  · exact hr _ _

/-- Every capped rail column on a single port advances along the selected
relay, at every reference time, including the endpoints of its window. -/
theorem relayChain_push (P : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R))
    (q : ℝ) (n : ℕ) (hn : n ≤ ⌊R^6⌋₊) :
    (relayChain P cutoff hcut u j).applied q
        (embed E x.o (P.sector true true (onePort t u j.castSucc n) P.blank)) =
      embed E x.o (P.sector true true (onePort t u j.succ n) P.blank) := by
  change (relayChain P cutoff hcut u j).applied q
      (placed E x.o (P.sector true true (onePort t u j.castSucc n) P.blank) E.frame.initial) =
    placed E x.o (P.sector true true (onePort t u j.succ n) P.blank) E.frame.initial
  rw [relayChain_exchange, relayHop_onePort u j n hn]

/-- Chronology of the literal selected bank, before any local word is drawn.
The exchange is stated at every reference time, so it holds in the
closed window required by the joint contract. -/
structure RelayBankChronology (L : Route t) (B : Bank E t) (test : ℝ) : Prop where
  timing : ∀ u w, (B.mix u w).window (contactStart t u) (B.emit u w).first ∧
    (B.emit u w).last = t.date u ∧
    (∀ j, (B.chain u j).window (t.date u) (portTime t u)) ∧
    (B.launch u).last = portTime t u ∧ (B.read u).last = L.recv u ∧ L.recv u ≤ B.reset.first
  ordered : ∀ u j k, j < k → (B.chain u j).last ≤ (B.chain u k).first
  beforeLaunch : ∀ u j, (B.chain u j).last ≤ (B.launch u).first
  afterLaunch : ∀ u, (B.launch u).last ≤ (B.read u).first
  separated : ∀ u v, u < v → (B.launch u).last ≤ (B.launch v).first ∧
    (B.read u).last ≤ (B.read v).first
  returnAfterArm : B.arm.last ≤ B.reset.first
  returnBeforeTest : B.reset.last < test
  chainGenerator : ∀ u j, positiveSwap (B.chain u j)
  exchange : ∀ u j q a b r z y v, (B.chain u j).applied q
      (placed E v (B.portBank.sector a b r z) y) =
    placed E v (B.portBank.sector a b (hop r u j) z) y

variable {f : Factors x} {b : Radius} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {C δ : ℝ} {G : Housing M d R s₀ C δ}

def cappedRelaySpan (H : HousingTensor G) (P : PortBank T) :
    Submodule ℂ E.kit.H.E :=
  Submodule.span ℂ {v | ∃ a : JointColumn H P, (∀ u j, a.number u j ≤ ⌊R^6⌋₊) ∧ a.vector = v}

/-- On the capped input sector, the literal emitter only produces capped
relay occupations when its contact digits fit the relay cutoff. -/
theorem relayEmitter_preserves_cap {H : HousingTensor G} {P : PortBank T}
    (u : t.Port) (z : Draw t) (a : JointColumn H P)
    (ha : ∀ v j, a.number v j ≤ ⌊R^6⌋₊) (hstart : s₀ ≤ ⌊R^6⌋₊) :
    a.emitted u z ∈ cappedRelaySpan H P := by
  have hself : a.vector ∈ cappedRelaySpan H P := Submodule.subset_span ⟨a, ha, rfl⟩
  unfold JointColumn.emitted
  split
  · exact hself
  · dsimp only
    split
    · apply Submodule.sum_mem
      intro k hk
      have hcap : k ≤ ⌊R^6⌋₊ :=
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)).trans hstart
      split
      · split
        · apply Submodule.smul_mem
          apply Submodule.subset_span
          refine ⟨_, ?_, rfl⟩
          intro v j
          change a.number.write u 0 k v j ≤ ⌊R^6⌋₊
          unfold PortOccupations.write
          split
          · exact hcap
          · exact ha v j
        · exact Submodule.zero_mem _
      · exact Submodule.zero_mem _
    · exact hself

theorem relayChain_preserves_cap {H : HousingTensor G} {P : PortBank T}
    (cutoff : t.Port → ℝ) (hcut : ∀ u, t.date u < cutoff u)
    (u : t.Port) (j : Fin (relays d R)) (q : ℝ) {v : E.kit.H.E}
    (hv : v ∈ cappedRelaySpan H P) :
    (relayChain P cutoff hcut u j).applied q v ∈ cappedRelaySpan H P := by
  have hmap : cappedRelaySpan H P ≤
      (cappedRelaySpan H P).comap ((relayChain P cutoff hcut u j).applied q).toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨a, ha, rfl⟩
    change (relayChain P cutoff hcut u j).applied q
      (placed E a.field (P.sector a.armed (loanUp d R a.level) a.number a.rest) a.rotor) ∈ cappedRelaySpan H P
    rw [relayChain_exchange]
    exact Submodule.subset_span
      ⟨{a with number := hop a.number u j}, relayHop_preserves_cap ha u j, rfl⟩
  exact hmap hv

/-- The body arm, contact and return pulses are the existing exact bank
with calendar-selected reset and relay windows. The optical hardware
supplies the launch and read gates on their respective windows. -/
def chronologicalRelayBank (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) (on : ℝ) (move guides : Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H) : Bank E t :=
  exactBodyBank pose H P hR (relayReturn_order t hR).2.1 on (relayTestTime t) move guides
    (relayChain P (relayLaunchFirst t) (fun u => (relayLaunch_margin t hR u).1))
    launch read optical

theorem chronologicalRelayBank_certificate (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) (on : ℝ) (move guides : Pulse E.kit.H)
    (L : Route t) (hm : ∀ q, 0 ≤ L.m q)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H)
    (hlaunch : ∀ u, (launch u).first = relayLaunchFirst t u ∧ (launch u).last = portTime t u)
    (hread : ∀ u, (read u).first = relayReadFirst L u ∧ (read u).last = L.recv u) :
    RelayBankChronology L (chronologicalRelayBank pose H P hR on move guides launch read optical)
      (relayTestTime t) := by
  let cutoff := relayLaunchFirst t
  have hcut (u : t.Port) : t.date u < cutoff u := (relayLaunch_margin t hR u).1
  have hport (u : t.Port) : cutoff u ≤ portTime t u := (relayLaunch_margin t hR u).2.le
  have hbefore (u : t.Port) : cutoff u ≤ (launch u).first := (hlaunch u).1.ge
  let chain := relayChain P cutoff hcut
  have hbody := exactBodyBank_windows pose H P hR (relayReturn_order t hR).2.1 on
    (relayTestTime t) move guides chain launch read optical
  refine ⟨?_, relayChain_ordered P cutoff hcut, relayChain_beforeLaunch P cutoff hcut launch hbefore,
    ?_, ?_, (relayReturn_order t hR).1, (relayReturn_order t hR).2.2,
    relayChain_positiveSwap P cutoff hcut, relayChain_exchange P cutoff hcut⟩
  · intro u w
    exact ⟨(hbody.2.2 u w).1, (hbody.2.2 u w).2,
      relayChain_port_window P cutoff hcut hport u, (hlaunch u).2, (hread u).2,
      relayReceive_le_returnFirst L hR hm u⟩
  · intro u
    change (launch u).last ≤ (read u).first
    rw [(hlaunch u).2, (hread u).1]
    exact (relayRead_margin L hR hm u).1
  · intro u v huv
    change (launch u).last ≤ (launch v).first ∧ (read u).last ≤ (read v).first
    rw [(hlaunch u).2, (hlaunch v).1, (hread u).2, (hread v).1]
    exact ⟨relayLaunch_separated t hR huv, relayRead_separated L huv⟩

theorem RelayBankChronology.receive_before_test {L : Route t} {B : Bank E t} {test : ℝ}
    (h : RelayBankChronology L B test) (u : t.Port) : L.recv u < test := by
  obtain ⟨k, hk, _⟩ := t.layers
  have hmod : 0 < t.modulus := hk ▸ pow_pos (by decide : 0 < (2 : ℕ)) k
  let w : QG.Canonical.AppliedControls.Word t := (fun _ _ => ⟨0, hmod⟩, 0)
  exact ((h.timing u w).2.2.2.2.2.trans_lt B.reset.inside).trans h.returnBeforeTest

theorem RelayBankChronology.completed {L : Route t} {B : Bank E t} {test : ℝ}
    (h : RelayBankChronology L B test) {P : Tape} (D : Receiver t L P) :
    (Finset.univ : P.Part) ⊆ QG.Canonical.GuideOffset.completed D test ∪ D.old := by
  intro j _
  by_cases hj : j ∈ D.old
  · exact Finset.mem_union_right _ hj
  have hfresh : j ∈ Set.range (Function.uncurry D.fresh) := by
    by_contra hn
    exact hj ((Set.ext_iff.mp D.split j).mpr hn)
  obtain ⟨⟨u, m⟩, hm⟩ := hfresh
  exact Finset.mem_union_left _ (Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, u, (h.receive_before_test u).le, m, hm⟩)

end QG.Scalar.Records
