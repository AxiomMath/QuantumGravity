import QG.Scalar.BlackHoles.Records.Outgoing.ClockWork
import QG.Scalar.BlackHoles.Records.Outgoing.ExactBodyBank
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountInvolution
import QG.Scalar.Integration.Operations.Admission

/-! Guarded resonant relay hops on every literal port-bank sector. -/

noncomputable section
open scoped Classical InnerProductSpace
namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Witness
open QG.Oscillator (waitUnitary)
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ}
variable {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R} {T : Ports E t}

private theorem relay_adjacent_ne (j : Fin (relays d R)) : j.castSucc ≠ j.succ := by
  intro h
  have hn := congrArg Fin.val h
  change j.val = j.val + 1 at hn
  omega

/-- The live hop is the adjacent transposition on just the named port. -/
theorem relayHop_apply_live (r : PortOccupations t) (u : t.Port) (j : Fin (relays d R))
    (h : r u j.castSucc ≤ ⌊R^6⌋₊ ∧ r u j.succ ≤ ⌊R^6⌋₊)
    (v : t.Port) (k : Fin (relays d R + 1)) :
    hop r u j v k = if v = u then r v (Equiv.swap j.castSucc j.succ k) else r v k := by
  rw [hop, ite_eq_left h]
  by_cases hv : v = u
  · subst v
    rw [ite_eq_left rfl]
    by_cases hleft : k = j.castSucc
    · subst k
      simp [PortOccupations.write, relay_adjacent_ne j]
    · by_cases hright : k = j.succ
      · subst k
        rw [PortOccupations.write_here, Equiv.swap_apply_right]
      · simp [PortOccupations.write, hleft, hright, Equiv.swap_apply_of_ne_of_ne hleft hright]
  · simp [PortOccupations.write, hv]

theorem relayHop_eq_self_of_overflow (r : PortOccupations t) (u : t.Port)
    (j : Fin (relays d R)) (h : ⌊R^6⌋₊ < r u j.castSucc ∨ ⌊R^6⌋₊ < r u j.succ) :
    hop r u j = r := by
  rw [hop, ite_eq_right]
  intro hguard
  exact h.elim (fun hleft => hleft.not_ge hguard.1) (fun hright => hright.not_ge hguard.2)

theorem relayHop_involutive (u : t.Port) (j : Fin (relays d R)) :
    Function.Involutive (fun r : PortOccupations t => hop r u j) := by
  intro r
  by_cases h : r u j.castSucc ≤ ⌊R^6⌋₊ ∧ r u j.succ ≤ ⌊R^6⌋₊
  · have hh : hop r u j u j.castSucc ≤ ⌊R^6⌋₊ ∧ hop r u j u j.succ ≤ ⌊R^6⌋₊ := by
      simpa only [relayHop_apply_live r u j h, ite_true, Equiv.swap_apply_left,
        Equiv.swap_apply_right] using And.intro h.2 h.1
    change hop (hop r u j) u j = r
    funext v k
    by_cases hv : v = u
    · simp only [relayHop_apply_live _ u j hh, relayHop_apply_live r u j h, ite_eq_left hv,
        Equiv.swap_apply_self]
    · simp only [relayHop_apply_live _ u j hh, relayHop_apply_live r u j h, ite_eq_right hv]
  · change hop (hop r u j) u j = r
    have hfix : hop r u j = r := by rw [hop, ite_eq_right h]
    rw [hfix, hfix]

theorem relayHop_stockPrice (b : Bool) (r : PortOccupations t) (u : t.Port)
    (j : Fin (relays d R)) :
    stockPrice t b (hop r u j) = stockPrice t b r := by
  by_cases h : r u j.castSucc ≤ ⌊R^6⌋₊ ∧ r u j.succ ≤ ⌊R^6⌋₊
  · unfold stockPrice
    congr 1
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : v = u
    · simp only [relayHop_apply_live r u j h, ite_eq_left hv]
      exact Equiv.sum_comp (Equiv.swap j.castSucc j.succ)
        (fun k => (r v k : ℝ) * price t v)
    · simp only [relayHop_apply_live r u j h, ite_eq_right hv]
  · rw [hop, ite_eq_right h]

theorem relayHop_onePort (u : t.Port) (j : Fin (relays d R)) (n : ℕ)
    (hn : n ≤ ⌊R^6⌋₊) :
    hop (onePort t u j.castSucc n) u j = onePort t u j.succ n := by
  have hguard : onePort t u j.castSucc n u j.castSucc ≤ ⌊R^6⌋₊ ∧
      onePort t u j.castSucc n u j.succ ≤ ⌊R^6⌋₊ := by
    simp [onePort, (relay_adjacent_ne j).symm, hn]
  funext v k
  rw [relayHop_apply_live _ u j hguard]
  by_cases hv : v = u
  · subst v
    have hk : Equiv.swap j.castSucc j.succ k = j.castSucc ↔ k = j.succ := by
      constructor
      · intro he
        exact (Equiv.swap j.castSucc j.succ).injective (he.trans (Equiv.swap_apply_right _ _).symm)
      · rintro rfl
        exact Equiv.swap_apply_right _ _
    simp [onePort, hk]
  · simp [onePort, hv]

private abbrev RelayColumn (Z : PortBank T) :=
  Bool × Bool × PortOccupations t × Z.spectators.E

private def relayColumn (Z : PortBank T) (p : RelayColumn Z) : E.internal.E :=
  Z.sector p.1 p.2.1 p.2.2.1 p.2.2.2

private def relayColumnHop (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    (p : RelayColumn Z) : RelayColumn Z :=
  (p.1, p.2.1, hop p.2.2.1 u j, p.2.2.2)

private theorem relayColumnHop_involutive (Z : PortBank T) (u : t.Port)
    (j : Fin (relays d R)) : Function.Involutive (relayColumnHop Z u j) := by
  rintro ⟨a, b, r, v⟩
  exact congrArg (fun p => (a, b, p, v)) (relayHop_involutive u j r)

private theorem relayColumnHop_inner (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    (p q : RelayColumn Z) :
    ⟪relayColumn Z (relayColumnHop Z u j p), relayColumn Z (relayColumnHop Z u j q)⟫_ℂ =
      ⟪relayColumn Z p, relayColumn Z q⟫_ℂ := by
  rcases p with ⟨a,b,r,v⟩
  rcases q with ⟨a',b',r',w⟩
  by_cases h : (a,b,r) = (a',b',r')
  · simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    exact ((Z.sector a b (hop r u j)).inner_map_map v w).trans
      ((Z.sector a b r).inner_map_map v w).symm
  · have hn : (a,b,hop r u j) ≠ (a',b',hop r' u j) := by
      intro he
      apply h
      simpa only [Prod.mk.injEq] using
        (show a = a' ∧ b = b' ∧ r = r' from
          ⟨congrArg Prod.fst he, congrArg (fun p => p.2.1) he,
            (relayHop_involutive u j).injective (congrArg (fun p => p.2.2) he)⟩)
    exact (Z.separated a b (hop r u j) a' b' (hop r' u j) v w hn).trans
      (Z.separated a b r a' b' r' v w h).symm

/-- The full internal unitary implementing the guarded occupation hop. -/
def relayStockGate (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :
    Unitary E.internal E.internal :=
  columnInvolutionUnitary (relayColumn Z) (relayColumnHop Z u j)

theorem relayStockGate_apply (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) :
    relayStockGate Z u j (Z.sector a b r z) = Z.sector a b (hop r u j) z :=
  columnInvolutionUnitary_apply _ _ (relayColumnHop_involutive Z u j)
    (relayColumnHop_inner Z u j) (a,b,r,z)

theorem relayStockGate_involutive (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :
    Function.Involutive (relayStockGate Z u j) :=
  Submodule.reflection_involutive _

/-- The internal charge flow commutes with the relay on each stock sector. -/
theorem relayStockGate_charge_sector (Z : PortBank T) (u : t.Port)
    (j : Fin (relays d R)) (q : ℝ) (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E) :
    relayStockGate Z u j (E.charges.bounded (forward 1 q) (Z.sector a b r z)) =
      E.charges.bounded (forward 1 q) (relayStockGate Z u j (Z.sector a b r z)) := by
  rw [Z.energy, relayStockGate_apply, Z.energy, map_smul, relayStockGate_apply,
    relayHop_stockPrice]

private def relayDifferences (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :
    Submodule ℂ E.internal.E :=
  Submodule.span ℂ (Set.range fun p => relayColumn Z p - relayColumn Z (relayColumnHop Z u j p))

private theorem relayDifferences_wait_le (Z : PortBank T) (u : t.Port)
    (j : Fin (relays d R)) (q : ℝ) :
    (relayDifferences Z u j).map (waitUnitary 1 E.charges q).toLinearEquiv.toLinearMap ≤
      relayDifferences Z u j := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a,b,r,z⟩, rfl⟩
  change E.charges.bounded (forward 1 q) (Z.sector a b r z - Z.sector a b (hop r u j) z) ∈
    relayDifferences Z u j
  rw [map_sub, Z.energy, Z.energy, relayHop_stockPrice, ← smul_sub]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Set.mem_range_self (a,b,r,Z.spectatorCharge.bounded (forward 1 q) z)))

/-- The entire internal charge flow commutes with the relay. The difference
space reduces the free wait because both positive and negative waits
preserve it. -/
theorem relayStockGate_charge (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) (q : ℝ) :
    Commute (unitaryOp (relayStockGate Z u j)) (E.charges.bounded (forward 1 q)) := by
  let W := waitUnitary 1 E.charges q
  let D := relayDifferences Z u j
  have hm : D.map W.toLinearEquiv.toLinearMap = D := by
    refine le_antisymm (relayDifferences_wait_le Z u j q) ?_
    intro z hz
    refine ⟨W.symm z, ?_, W.apply_symm_apply z⟩
    exact relayDifferences_wait_le Z u j (-q) ⟨z, hz, rfl⟩
  have horth : Dᗮ.map W.toLinearEquiv.toLinearMap = Dᗮ := by
    rw [Submodule.map_orthogonal_equiv, hm]
  ext z
  change Dᗮ.reflection (W z) = W (Dᗮ.reflection z)
  have hcongr (A B : Submodule ℂ E.internal.E) [A.HasOrthogonalProjection]
      [B.HasOrthogonalProjection] (h : A = B) : A.reflection = B.reflection := by
    subst B
    rfl
  have h := Submodule.reflection_map_apply W Dᗮ (W z)
  rw [hcongr _ _ horth, W.symm_apply_apply] at h
  exact h

theorem relayStockGate_charge_graph (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    {v w : E.internal.E} :
    Graph E.charges.operator (relayStockGate Z u j v) (relayStockGate Z u j w) ↔
      Graph E.charges.operator v w := by
  let U := relayStockGate Z u j
  have hcomm (q : ℝ) (z : E.internal.E) :
      U (E.charges.bounded (forward 1 q) z) = E.charges.bounded (forward 1 q) (U z) :=
    DFunLike.congr_fun (relayStockGate_charge Z u j q).eq z
  have hmap {a b : E.internal.E} (h : Graph E.charges.operator a b) :
      Graph E.charges.operator (U a) (U b) := by
    apply (spectral_forward_hasDerivAt_zero_iff E.charges _ _).mp
    have hd := (spectral_forward_hasDerivAt_zero_iff E.charges a b).mpr h
    have hc := ((unitaryOp U).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hd
    change HasDerivAt (fun q => U (E.charges.bounded (forward 1 q) a))
      (U (-Complex.I • b)) 0 at hc
    simpa only [hcomm, map_smul] using hc
  refine ⟨fun h => ?_, hmap⟩
  have hh := hmap h
  change Graph E.charges.operator (U (U v)) (U (U w)) at hh
  rwa [show U (U v) = v from relayStockGate_involutive Z u j v,
    show U (U w) = w from relayStockGate_involutive Z u j w] at hh

private theorem splitUnitary_involutive {H K L : Hilbert} (S : Split H K L)
    {U : Unitary H H} {V : Unitary K K} (hU : Function.Involutive U)
    (hV : Function.Involutive V) : Function.Involutive (QG.Scalar.Integration.splitUnitary S U V) := by
  let W := QG.Scalar.Integration.splitUnitary S U V
  have h : W.trans W = LinearIsometryEquiv.refl ℂ L.E := by
    apply unitaryOnTotal (pairTotal S)
    rintro ⟨v,w⟩
    simp only [W, LinearIsometryEquiv.trans_apply, QG.Scalar.Integration.splitUnitary_pair]
    rw [hU v, hV w]
    rfl
  exact fun z => DFunLike.congr_fun h z

private def relayExtrasGate (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :=
  QG.Scalar.Integration.splitUnitary E.extras (relayStockGate Z u j) (LinearIsometryEquiv.refl ℂ _)

private def relayUnplacedGate (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :=
  QG.Scalar.Integration.splitUnitary E.kit.split (LinearIsometryEquiv.refl ℂ _) (relayExtrasGate Z u j)

/-- Carry the stock relay through both installed tensor splits and placement. -/
def relayGate (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :
    Unitary E.kit.H E.kit.H :=
  (E.placed.symm.trans (relayUnplacedGate Z u j)).trans E.placed

theorem relayGate_apply (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    (v : x.H.E) (z : E.internal.E) (y : E.frame.body.E) :
    relayGate Z u j (placed E v z y) = placed E v (relayStockGate Z u j z) y := by
  simp only [relayGate, placed, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply, relayUnplacedGate, relayExtrasGate,
    QG.Scalar.Integration.splitUnitary_pair]
  rfl

theorem relayGate_involutive (Z : PortBank T) (u : t.Port) (j : Fin (relays d R)) :
    Function.Involutive (relayGate Z u j) := by
  have h : Function.Involutive (relayUnplacedGate Z u j) :=
    splitUnitary_involutive E.kit.split (fun _ => rfl)
      (splitUnitary_involutive E.extras (relayStockGate_involutive Z u j) (fun _ => rfl))
  intro z
  simp only [relayGate, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]
  rw [h (E.placed.symm z), E.placed.apply_symm_apply]

/-- The fixed positive logarithm of the actual guarded relay, with the
smooth normalized envelope on the prescribed interval. -/
def relayPulse (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    {a b : ℝ} (hab : a < b) : Pulse E.kit.H :=
  positivePulse (relayGate Z u j) hab (contactEnvelope hab) (contactEnvelope_smoothDensity hab)

theorem relayPulse_exchange (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    {a b : ℝ} (hab : a < b) (q : ℝ) (a' b' : Bool) (r : PortOccupations t)
    (z : Z.spectators.E) (y : E.frame.body.E) (v : x.H.E) :
    (relayPulse Z u j hab).applied q (placed E v (Z.sector a' b' r z) y) =
      placed E v (Z.sector a' b' (hop r u j) z) y := by
  rw [relayPulse, positivePulse_applied]
  change relayGate Z u j (placed E v (Z.sector a' b' r z) y) = _
  rw [relayGate_apply, relayStockGate_apply]

theorem relayPulse_positiveSwap (Z : PortBank T) (u : t.Port) (j : Fin (relays d R))
    {a b : ℝ} (hab : a < b) : positiveSwap (relayPulse Z u j hab) := by
  intro q
  let U := relayGate Z u j
  let S := positiveUnitaryLog U
  have hlog : QG.Canonical.AppliedControls.logValue S = (Real.pi / 2) • (1 - unitaryOp U) := by
    ext v
    have h := installed_log_of_two_cycle S (positiveUnitaryLog_branch U) v (by
      rw [positiveUnitaryLog_applied]
      exact relayGate_involutive Z u j v)
    rw [positiveUnitaryLog_applied] at h
    rw [show (Real.pi / 2 : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) by push_cast; rfl] at h
    simpa only [smul_apply, sub_apply, one_apply_eq_self, Complex.coe_smul] using h
  rw [show (relayPulse Z u j hab).applied q = unitaryOp U from positivePulse_applied _ _ _ _ _]
  change contactEnvelope hab q • QG.Canonical.AppliedControls.logValue S =
    (Real.pi / 2 * contactEnvelope hab q) • (1 - unitaryOp U)
  rw [hlog, smul_smul, mul_comm (contactEnvelope hab q)]

/-- The endpoint named by index `k` in the equal subdivision ending at
a prescribed cutoff. The empty relay chain has no windows. -/
def relayTick (t : Schedule F d R s₀) (u : t.Port) (cutoff : ℝ) (k : ℕ) : ℝ :=
  t.date u + (k : ℝ) * ((cutoff - t.date u) / (relays d R : ℝ))

private theorem relayTick_monotone (u : t.Port) {cutoff : ℝ} (hcut : t.date u ≤ cutoff) :
    Monotone (relayTick t u cutoff) := by
  intro m n hmn
  unfold relayTick
  gcongr

private theorem relayTick_inside (u : t.Port) {cutoff : ℝ} (hcut : t.date u < cutoff)
    (j : Fin (relays d R)) :
    relayTick t u cutoff j.val < relayTick t u cutoff (j.val + 1) := by
  have hn : 0 < (relays d R : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
  have hw : 0 < (cutoff - t.date u) / (relays d R : ℝ) :=
    div_pos (sub_pos.mpr hcut) hn
  unfold relayTick
  apply add_lt_add_right
  exact mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self j.val) hw

theorem relayTick_end (u : t.Port) (cutoff : ℝ) (hn : 0 < relays d R) :
    relayTick t u cutoff (relays d R) = cutoff := by
  have h : (relays d R : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold relayTick
  rw [mul_comm (relays d R : ℝ), div_mul_cancel₀ _ h]
  ring

/-- A word-independent chain chosen from the stock bank and timing data. -/
def relayChain (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R)) : Pulse E.kit.H :=
  relayPulse Z u j (relayTick_inside u (hcut u) j)

theorem relayChain_ordered (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j k : Fin (relays d R)) (hjk : j < k) :
    (relayChain Z cutoff hcut u j).last ≤ (relayChain Z cutoff hcut u k).first :=
  relayTick_monotone u (hcut u).le (Nat.succ_le_of_lt hjk)

theorem relayChain_window (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R)) :
    (relayChain Z cutoff hcut u j).window (t.date u) (cutoff u) := by
  have h := relayTick_monotone u (hcut u).le
  constructor
  · change t.date u ≤ relayTick t u (cutoff u) j.val
    simpa only [relayTick, Nat.cast_zero, zero_mul, add_zero] using h (Nat.zero_le j.val)
  · change relayTick t u (cutoff u) (j.val + 1) ≤ cutoff u
    exact (h (Nat.succ_le_of_lt j.isLt)).trans_eq
      (relayTick_end u (cutoff u) (Nat.zero_lt_of_lt j.isLt))

theorem relayChain_last_at_cutoff (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R))
    (hj : j.val + 1 = relays d R) : (relayChain Z cutoff hcut u j).last = cutoff u := by
  change relayTick t u (cutoff u) (j.val + 1) = cutoff u
  rw [hj, relayTick_end u (cutoff u) (Nat.zero_lt_of_lt j.isLt)]

theorem relayChain_port_window (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (hport : ∀ u, cutoff u ≤ portTime t u)
    (u : t.Port) (j : Fin (relays d R)) :
    (relayChain Z cutoff hcut u j).window (t.date u) (portTime t u) := by
  obtain ⟨hfirst, hlast⟩ := relayChain_window Z cutoff hcut u j
  exact ⟨hfirst, hlast.trans (hport u)⟩

theorem relayChain_beforeLaunch (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (launch : t.Port → Pulse E.kit.H)
    (hlaunch : ∀ u, cutoff u ≤ (launch u).first)
    (u : t.Port) (j : Fin (relays d R)) :
    (relayChain Z cutoff hcut u j).last ≤ (launch u).first :=
  (relayChain_window Z cutoff hcut u j).2.trans (hlaunch u)

theorem relayChain_positiveSwap (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R)) :
    positiveSwap (relayChain Z cutoff hcut u j) :=
  relayPulse_positiveSwap Z u j _

theorem relayChain_exchange (Z : PortBank T) (cutoff : t.Port → ℝ)
    (hcut : ∀ u, t.date u < cutoff u) (u : t.Port) (j : Fin (relays d R))
    (q : ℝ) (a b : Bool) (r : PortOccupations t) (z : Z.spectators.E)
    (y : E.frame.body.E) (v : x.H.E) :
    (relayChain Z cutoff hcut u j).applied q (placed E v (Z.sector a b r z) y) =
      placed E v (Z.sector a b (hop r u j) z) y :=
  relayPulse_exchange Z u j _ q a b r z y v

theorem relayDate_lt_portTime (t : Schedule F d R s₀) (hR : 0 < R) (u : t.Port) :
    t.date u < portTime t u := by
  have hL : 0 < Lw d R := Real.rpow_pos_of_pos hR _
  unfold portTime
  linarith

theorem relayDate_lt_launch_of_chain {u : t.Port} {chain launch : Pulse E.kit.H}
    (hwindow : chain.window (t.date u) (portTime t u)) (hbefore : chain.last ≤ launch.first) :
    t.date u < launch.first :=
  (hwindow.1.trans_lt chain.inside).trans_le hbefore

end QG.Scalar.Records
