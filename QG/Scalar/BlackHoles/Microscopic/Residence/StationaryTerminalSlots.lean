import QG.Scalar.BlackHoles.Microscopic.Partners.VisitTerminalTail
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled

/-! The literal opening residual at every slot after a supplied physical
cutoff plus a logarithmic terminal tail. -/

noncomputable section

open Filter Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

set_option maxHeartbeats 400000

open private unitaryOp_pow_apply iterate_unitary_norm from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private R R_norm_le terminalStep_support terminalStep_past
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitTerminalTail
open private slotColumns_total from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain
open private visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

/-- Extra visits reserved for the canonical terminal contact at radius `R`. -/
def terminalExtraSlots (R : ℝ) : ℕ := ⌈8 * Real.log R⌉₊

private theorem terminal_arrival_budget {R p ρ : ℝ} {k : ℕ}
    (hR : 2 ≤ R) (hlog : 1 ≤ Real.log R)
    (hp : p + 1 ≤ Real.log (Real.log R))
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (Real.log R) ^ (-1/4 : ℝ))
    (hk : terminalExtraSlots R ≤ k) :
    ρ ^ k * R ^ p ≤ R ^ (-Real.log (Real.log R)) / 2 := by
  have hR₀ : 0 < R := by linarith
  have hL : 0 < Real.log R := by linarith
  have hll : 0 ≤ Real.log (Real.log R) := Real.log_nonneg hlog
  have hslots : 8 * Real.log R ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr hk)
  have hpow : ρ ^ k ≤ R ^ (-2 * Real.log (Real.log R)) := calc
    _ ≤ ((Real.log R) ^ (-1/4 : ℝ)) ^ k := pow_le_pow_left₀ hρ hsmall _
    _ = Real.exp (Real.log (Real.log R) * ((-1/4 : ℝ) * k)) := by
      rw [← Real.rpow_mul_natCast hL.le, Real.rpow_def_of_pos hL]
    _ ≤ Real.exp (Real.log R * (-2 * Real.log (Real.log R))) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_left hslots hll]
    _ = _ := (Real.rpow_def_of_pos hR₀ _).symm
  calc
    _ ≤ R ^ (-2 * Real.log (Real.log R)) * R ^ p :=
      mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = R ^ (-2 * Real.log (Real.log R) + p) := (Real.rpow_add hR₀ _ _).symm
    _ ≤ R ^ (-Real.log (Real.log R) - 1) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    _ = R ^ (-Real.log (Real.log R)) / R := by rw [Real.rpow_sub hR₀, Real.rpow_one]
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by norm_num) hR

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s} (G : StationaryContactData d) (A : Allocation d) (F : Barrier)

private abbrev V := visitStep x H d G.spacing_pos (stationaryGates G A F)

private abbrev Vext (B : ExteriorFallbackMargins d) :=
  visitStep x H d G.spacing_pos (stationaryGatesWithExterior (F := F) G A B)

private abbrev E := visitEmpty d x.H

private theorem terminalResidual_apply (v : (visitHilbert d x.H).E) :
    R x v = liveResidual (E (d := d) x) v := rfl

private theorem canonical_terminal_retention {K R : ℝ}
    (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K) (hK₀ : 0 ≤ K)
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log R / 2 ≤ Real.log s.2.1)
    (hlog : 1 ≤ Real.log R) (hlarge : ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log R)
    {m : ℕ} (hm : boundary d m) (j : Fin (dimension d m)) :
    terminalRetention G F hm j ≤ (Real.log R) ^ (-1/4 : ℝ) := by
  have hL : 0 < Real.log R := by linarith
  have ha : 0 ≤ (25 : ℝ) * K ^ 3 := by positivity
  have hroot : (25 : ℝ) * K ^ 3 ≤ Real.sqrt (Real.log R) := by
    exact (Real.le_sqrt ha hL.le).mpr hlarge
  have hsq :
      (terminalRetention G F hm j) ^ 2 ≤ (Real.log R) ^ (-1/2 : ℝ) := calc
    _ ≤ ((25 / 2 : ℝ) * K ^ 3) / Real.log s.2.1 :=
      terminalRetention_canonical_sq_le G F hK ht hm j
    _ ≤ ((25 / 2 : ℝ) * K ^ 3) / (Real.log R / 2) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hcompare
    _ = (25 : ℝ) * K ^ 3 / Real.log R := by ring
    _ ≤ Real.sqrt (Real.log R) / Real.log R := div_le_div_of_nonneg_right hroot hL.le
    _ = _ := by
      rw [Real.sqrt_eq_rpow, show (-1 / 2 : ℝ) = 1 / 2 - 1 by norm_num,
        Real.rpow_sub hL, Real.rpow_one]
  calc
    _ ≤ Real.sqrt ((Real.log R) ^ (-1/2 : ℝ)) := Real.le_sqrt_of_sq_le hsq
    _ = _ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL.le]
      norm_num

private theorem exterior_terminal_step_basis (B : ExteriorFallbackMargins d)
    {m : ℕ} (hm : m = 0 ∨ boundary d m) (j : Fin (dimension d m))
    {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (1 ≤ ·)) :
    Vext x H G A F B (visitBody d x.H m j w) =
      V x H G A F (visitBody d x.H m j w) := by
  have hregime : ¬ exteriorFallback d m := by
    intro he
    rcases hm with rfl | hm
    · exact (Nat.lt_irrefl 0) he.1
    · exact he.2.2.1 hm
  have hw' : w ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) hw
  rw [← visitSlotSpace_vacuum x H d G.spacing_pos] at hw'
  obtain ⟨u, rfl⟩ := hw'
  let slot := visitPhysicalSlot x H d G.spacing_pos
  let b := visitBody d x.H m j (slot.V visitVacuumWord u)
  let C₁ := visitContact (stationaryGatesWithExterior (F := F) G A B) slot
  let C₀ := visitContact (stationaryGates G A F) slot
  change visitFreeLift d (visitFree d x) (C₁ b) = visitFreeLift d (visitFree d x) (C₀ b)
  apply congrArg (fun v : (visitHilbert d x.H).E => visitFreeLift d (visitFree d x) v)
  apply lp.ext
  funext a
  rcases a with ⟨l, i⟩
  apply eqByTotal (slotColumns_total x H d G.spacing_pos)
  rintro ⟨ν, v⟩
  have h₁ := visitContact_matrix (stationaryGatesWithExterior (F := F) G A B) slot
    l m i j ν visitVacuumWord v u
  have h₀ := visitContact_matrix (stationaryGates G A F) slot l m i j ν visitVacuumWord v u
  rw [visitBody_apply, lp.inner_single_left] at h₁ h₀
  change ⟪slot.V ν v, C₁ b ⟨l, i⟩⟫_ℂ = ⟪slot.V ν v, C₀ b ⟨l, i⟩⟫_ℂ
  rw [h₁, h₀]
  exact congrArg (fun a : ℂ => a * ⟪v, u⟫_ℂ)
    (stationaryGatesWithExterior_vacuum_unchanged G A B hregime j _)

private theorem exterior_terminal_step (B : ExteriorFallbackMargins d)
    {v : (visitHilbert d x.H).E} (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : terminalBodySupport x v) :
    Vext x H G A F B v = V x H G A F v := by
  let T := unitaryOp (Vext x H G A F B)
  let U := unitaryOp (V x H G A F)
  have hs := lp.hasSum_single ENNReal.ofNat_ne_top v
  change T v = U v
  refine (T.hasSum hs).unique ((U.hasSum hs).congr_fun ?_)
  intro i
  change Vext x H G A F B (visitBody d x.H i.1 i.2 (v i)) =
    V x H G A F (visitBody d x.H i.1 i.2 (v i))
  by_cases hi : i.1 = 0 ∨ boundary d i.1
  · exact exterior_terminal_step_basis x H G A F B hi i.2 (hp i)
  · obtain ⟨h₀, hb⟩ := not_or.mp hi
    rw [ht i (Nat.pos_of_ne_zero h₀) hb, map_zero, map_zero, map_zero]

private theorem terminal_iterate_eqOn {α : Type*} {S : Set α} {U W : α → α}
    (hstep : Set.EqOn U W S) (hstable : Set.MapsTo W S S) (n : ℕ) :
    Set.EqOn (U^[n]) (W^[n]) S := by
  induction n with
  | zero => intro v _; rfl
  | succ n ih =>
      intro v hv
      rw [Function.iterate_succ_apply U, Function.iterate_succ_apply W, hstep hv,
        ih (hstable hv)]

/-- All physical ground and terminal packets past the contact follow the
same iterates under the installed and original stationary walks. -/
theorem stationaryExterior_terminal_iterate (B : ExteriorFallbackMargins d)
    {v : (visitHilbert d x.H).E} (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : terminalBodySupport x v) (n : ℕ) :
    (Vext x H G A F B)^[n] v = (V x H G A F)^[n] v := by
  let supported : Set (visitHilbert d x.H).E :=
    {w | w ∈ visitBodySpace x H d (1 ≤ ·) ∧ terminalBodySupport x w}
  have hstep : Set.EqOn (Vext x H G A F B) (V x H G A F) supported :=
    fun _ hw => exterior_terminal_step x H G A F B hw.1 hw.2
  have hstable : Set.MapsTo (V x H G A F) supported supported :=
    fun _ hw => ⟨terminalStep_past x H G A F hw.1, terminalStep_support x H G A F hw.1 hw.2⟩
  exact terminal_iterate_eqOn hstep hstable n (show v ∈ supported from ⟨hp, ht⟩)

/-- The installed exterior walk has the same coherent terminal-tail
bound. The upper remainder is evolved by its own physical unitary. -/
theorem stationaryExterior_terminalTail_arrivals (B : ExteriorFallbackMargins d)
    {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (cutoff extra : ℕ) {ground : x.H.E} (hg : ground ∈ visitSlotSpace x H d (1 ≤ ·))
    (upper : (visitHilbert d x.H).E) (arrive : Fin (cutoff + 1) → (visitHilbert d x.H).E)
    (hp : ∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : ∀ j, terminalBodySupport x (arrive j)) :
    ‖liveResidual (E (d := d) x) ((Vext x H G A F B)^[extra] (E x ground + upper +
      ∑ j, (Vext x H G A F B)^[cutoff - j.val] (arrive j)))‖ ≤
      ‖upper‖ + ρ ^ extra * ∑ j, ‖arrive j‖ := by
  let U := Vext x H G A F B
  let W := V x H G A F
  let T := unitaryOp U ^ extra
  let S := unitaryOp W ^ extra
  let z := E (d := d) x ground
  let arrivals := ∑ j, W^[cutoff - j.val] (arrive j)
  have hcut : ∀ j : Fin (cutoff + 1),
      U^[cutoff - j.val] (arrive j) = W^[cutoff - j.val] (arrive j) :=
    fun j => stationaryExterior_terminal_iterate x H G A F B (hp j) (ht j) _
  have hT (v : (visitHilbert d x.H).E) : T v = U^[extra] v :=
    unitaryOp_pow_apply U extra v
  have hS (v : (visitHilbert d x.H).E) : S v = W^[extra] v :=
    unitaryOp_pow_apply W extra v
  have hgood : T (z + arrivals) = S (z + arrivals) := by
    change T (z + ∑ j, W^[cutoff - j.val] (arrive j)) =
      S (z + ∑ j, W^[cutoff - j.val] (arrive j))
    rw [map_add, map_add, map_sum, map_sum]
    congr 1
    · rw [hT, hS]
      exact (visitStep_empty_iterate x H d G.spacing_pos
        (stationaryGatesWithExterior (F := F) G A B) hg extra).trans
        (visitStep_empty_iterate x H d G.spacing_pos (stationaryGates G A F) hg extra).symm
    · apply Finset.sum_congr rfl
      intro j _
      rw [hT, hS]
      have h := stationaryExterior_terminal_iterate x H G A F B (hp j) (ht j)
        (extra + (cutoff - j.val))
      rw [Function.iterate_add_apply, Function.iterate_add_apply, hcut j] at h
      exact h
  have htail : ‖R x (S (z + arrivals))‖ ≤ ρ ^ extra * ∑ j, ‖arrive j‖ := by
    rw [terminalResidual_apply, hS]
    simpa only [z, arrivals, W, add_zero, norm_zero, zero_add] using
      terminalTail_arrivals x H G A F hρ hret cutoff extra hg 0 arrive hp ht
  change ‖liveResidual (E x) (U^[extra] (z + upper +
      ∑ j, U^[cutoff - j.val] (arrive j)))‖ ≤ _
  simp only [hcut]
  rw [← hT, ← terminalResidual_apply]
  change ‖R x (T (z + upper + arrivals))‖ ≤ _
  rw [add_right_comm, map_add, map_add, hgood, add_comm ‖upper‖]
  refine (norm_add_le _ _).trans (add_le_add htail ?_)
  exact (R_norm_le x _).trans_eq (by rw [hT, iterate_unitary_norm])

/-- Physical first-arrival data at one cutoff shared by all initial
body columns. Each remainder and total arrival norm is in the
original physical Hilbert sum. -/
def StationaryTerminalCutoff (U : Unitary (visitHilbert d x.H) (visitHilbert d x.H))
    (initial cutoff : ℕ) (p : ℝ) : Prop :=
  ∀ i : Fin (dimension d initial),
    ∃ (ground : x.H.E) (upper : (visitHilbert d x.H).E)
      (arrive : Fin (cutoff + 1) → (visitHilbert d x.H).E),
      ground ∈ visitSlotSpace x H d (1 ≤ ·) ∧
      (∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·)) ∧
      (∀ j, terminalBodySupport x (arrive j)) ∧
      U^[cutoff] (visitBody d x.H initial i x.o) =
        E x ground + upper + ∑ j, U^[cutoff - j.val] (arrive j) ∧
      ‖upper‖ ≤ r s.1 ^ (-Real.log (Real.log (r s.1))) / 2 ∧
      (∑ j, ‖arrive j‖) ≤ r s.1 ^ p

private theorem terminal_slots_of_arrivals
    {U : Unitary (visitHilbert d x.H) (visitHilbert d x.H)}
    {initial cutoff : ℕ} {p ρ : ℝ}
    (hR : 2 ≤ r s.1) (hlog : 1 ≤ Real.log (r s.1))
    (hp : p + 1 ≤ Real.log (Real.log (r s.1)))
    (hρ : 0 ≤ ρ) (hsmall : ρ ≤ (Real.log (r s.1)) ^ (-1/4 : ℝ))
    (htail : ∀ k : ℕ, ∀ {ground : x.H.E}, ground ∈ visitSlotSpace x H d (1 ≤ ·) →
      ∀ (upper : (visitHilbert d x.H).E)
        (arrive : Fin (cutoff + 1) → (visitHilbert d x.H).E),
      (∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·)) →
      (∀ j, terminalBodySupport x (arrive j)) →
      ‖liveResidual (E x) (U^[k] (E x ground + upper +
        ∑ j, U^[cutoff - j.val] (arrive j)))‖ ≤ ‖upper‖ + ρ ^ k * ∑ j, ‖arrive j‖)
    (hdata : StationaryTerminalCutoff x H U initial cutoff p) :
    ∀ i : Fin (dimension d initial), ∀ n ≥ cutoff + terminalExtraSlots (r s.1),
      ‖(1 - projector (E (d := d) x)) (U^[n] (visitBody d x.H initial i x.o))‖ ≤
        r s.1 ^ (-Real.log (Real.log (r s.1))) := by
  intro i n hn
  obtain ⟨ground, upper, arrive, hg, ha, ht, hexact, hu, hbudget⟩ := hdata i
  have hcut : cutoff ≤ n := by omega
  have hslots : terminalExtraSlots (r s.1) ≤ n - cutoff := by omega
  rw [show n = n - cutoff + cutoff from (Nat.sub_add_cancel hcut).symm,
    Function.iterate_add_apply, hexact]
  change ‖liveResidual (E x) (U^[n - cutoff] (E x ground + upper +
    ∑ j, U^[cutoff - j.val] (arrive j)))‖ ≤ _
  calc
    _ ≤ ‖upper‖ + ρ ^ (n - cutoff) * ∑ j, ‖arrive j‖ := htail _ hg upper arrive ha ht
    _ ≤ _ := by
      have harrivals := (mul_le_mul_of_nonneg_left hbudget (pow_nonneg hρ (n - cutoff))).trans
        (terminal_arrival_budget hR hlog hp hρ hsmall hslots)
      linarith

/-- The literal opening bound for the original physical stationary walk,
persisting at every slot beyond the logarithmically extended cutoff. -/
theorem stationary_opening_terminal (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
    {initial cutoff : ℕ} {K p : ℝ}
    (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K)
    (hR : 2 ≤ r s.1) (hlog : 1 ≤ Real.log (r s.1))
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log (r s.1) / 2 ≤ Real.log s.2.1)
    (hlarge : ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r s.1))
    (hp : p + 1 ≤ Real.log (Real.log (r s.1)))
    (hdata : StationaryTerminalCutoff x H (V x H G A F) initial cutoff p) :
    let walk := physicalWalk x H d G.spacing_pos (stationaryGates G A F) decay
    ∀ i : Fin (dimension d initial), ∀ n ≥ cutoff + terminalExtraSlots (r s.1),
      ‖(1 - projector walk.empty) (walk.U^[n] (walk.body initial i x.o))‖ ≤
        r s.1 ^ (-Real.log (Real.log (r s.1))) := by
  let ρ := (Real.log (r s.1)) ^ (-1/4 : ℝ)
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [ρ]; positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)⟩
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hK₀ : 0 ≤ K := le_trans (by positivity) hK
  have hret m (hm : boundary d m) j : terminalRetention G F hm j ≤ ρ :=
    canonical_terminal_retention G F hK hK₀ ht hcompare hlog hlarge hm j
  exact terminal_slots_of_arrivals x H hR hlog hp hρ.1 le_rfl
    (fun k {ground} hg => terminalTail_arrivals x H G A F hρ hret cutoff k (ground := ground) hg)
    hdata

/-- The literal opening bound for the installed exterior walk. The
cutoff decomposition is for that walk, using one cutoff for every
initial body column with the physical field loaded in its vacuum. -/
theorem stationaryExterior_opening_terminal (B : ExteriorFallbackMargins d)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
      ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))
    {initial cutoff : ℕ} {K p : ℝ}
    (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K)
    (hR : 2 ≤ r s.1) (hlog : 1 ≤ Real.log (r s.1))
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log (r s.1) / 2 ≤ Real.log s.2.1)
    (hlarge : ((25 : ℝ) * K ^ 3) ^ 2 ≤ Real.log (r s.1))
    (hp : p + 1 ≤ Real.log (Real.log (r s.1)))
    (hdata : StationaryTerminalCutoff x H (Vext x H G A F B) initial cutoff p) :
    let walk := StationaryExterior.walk (x := x) (H := H) G A B decay
    ∀ i : Fin (dimension d initial), ∀ n ≥ cutoff + terminalExtraSlots (r s.1),
      ‖(1 - projector walk.empty) (walk.U^[n] (walk.body initial i x.o))‖ ≤
        r s.1 ^ (-Real.log (Real.log (r s.1))) := by
  let ρ := (Real.log (r s.1)) ^ (-1/4 : ℝ)
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨by dsimp [ρ]; positivity,
    Real.rpow_le_one_of_one_le_of_nonpos hlog (by norm_num)⟩
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hK₀ : 0 ≤ K := le_trans (by positivity) hK
  have hret m (hm : boundary d m) j : terminalRetention G F hm j ≤ ρ :=
    canonical_terminal_retention G F hK hK₀ ht hcompare hlog hlarge hm j
  exact terminal_slots_of_arrivals x H hR hlog hp hρ.1 le_rfl
    (fun k {ground} hg =>
      stationaryExterior_terminalTail_arrivals x H G A F B hρ hret cutoff k (ground := ground) hg)
    hdata

/-- The growth hypothesis on the upper cutoff suffices uniformly over
every key at scale `j`, with arbitrary positive slack in the exponent. -/
theorem terminalSlots_eventually_le {κ : Type*} (index : κ → ℕ) (cutoff : κ → ℕ)
    (hcutoff : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ k : κ, index k = j →
      (cutoff k : ℝ) ≤ r j ^ (2 + ε)) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ k : κ, index k = j →
      ((cutoff k + terminalExtraSlots (r (index k)) : ℕ) : ℝ) ≤ r j ^ (2 + ε) := by
  intro ε hε
  have hr : Tendsto r atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)
  have hs : Tendsto (fun j => r j ^ (ε/2)) atTop atTop :=
    (tendsto_rpow_atTop (by positivity : 0 < ε/2)).comp hr
  filter_upwards [hcutoff (ε/2) (by positivity), (tendsto_atTop.1 hr) 8,
    (tendsto_atTop.1 hs) 2] with j hcut hj hs
  intro k hk
  rw [hk, Nat.cast_add]
  have hR : 0 < r j := by linarith
  have hquad := mul_nonneg (sub_nonneg.mpr hj) hR.le
  have hslots : (terminalExtraSlots (r j) : ℝ) ≤ r j ^ (2 + ε/2) := calc
    _ ≤ 8 * Real.log (r j) + 1 := (Nat.ceil_lt_add_one (by
      have := Real.log_nonneg (show 1 ≤ r j by linarith)
      positivity)).le
    _ ≤ (r j) ^ 2 := by nlinarith [Real.log_le_sub_one_of_pos hR]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  calc
    _ ≤ 2 * r j ^ (2 + ε/2) := by linarith [hcut k hk]
    _ ≤ r j ^ (ε/2) * r j ^ (2 + ε/2) :=
      mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by
      rw [← Real.rpow_add hR]
      congr 1
      ring

end QG.Scalar.Microscopic
