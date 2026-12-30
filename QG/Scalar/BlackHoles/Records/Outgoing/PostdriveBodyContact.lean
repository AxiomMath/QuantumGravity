import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveReturnSeams
import QG.Scalar.BlackHoles.Records.OpticalTransport.MountedFlightClock

/-! The ordinary trajectory through the installed word contact, including
its collars and the exact outgoing phases on the occupied block. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition Spectral Witness
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven

open private contactEnvelope_inner_support flightPulseProgress_zero_of_support
  flightPulseProgress_one_of_support from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveReturnSeams

variable {K : Hilbert}

private theorem positivePulseOrbit_contDiff_one (U : Unitary K K) {l r : ℝ} (hlr : l < r)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ l r) (v : K.E) :
    ContDiff ℝ 1 (positivePulseOrbit U l φ v) := by
  have hd (q : ℝ) := positivePulseOrbit_hasDerivAt U hlr φ hφ v q
  have hc : Continuous (positivePulseOrbit U l φ v) :=
    continuous_iff_continuousAt.mpr (fun q => (hd q).continuousAt)
  refine contDiff_one_iff_deriv.mpr ⟨fun q => (hd q).differentiableAt, ?_⟩
  rw [show deriv (positivePulseOrbit U l φ v) = fun q =>
    (-Complex.I) • ((positivePulse U hlr φ hφ).op q (positivePulseOrbit U l φ v q)) from
      funext fun q => (hd q).deriv]
  exact (((positivePulse_op_smooth U hlr φ hφ 0).continuous).clm_apply hc).const_smul _

private theorem forward_one_hasDerivAt (e s : ℝ) :
    HasDerivAt (fun u : ℝ => forward 1 u e) ((-Complex.I) * (e : ℂ) * forward 1 s e) s := by
  have hd := (((hasDerivAt_id' s).mul_const e).ofReal_comp.const_mul (-Complex.I)).cexp
  simpa only [forward, div_one, id_eq, one_mul,
    mul_comm (Complex.exp (-Complex.I * ↑(s * e))) (-Complex.I * (e : ℂ))] using hd

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private theorem stockPrice_write_sub (n : PortOccupations t) (u : t.Port) (k : ℕ) :
    stockPrice t true (n.write u 0 k) - stockPrice t true n =
      ((k : ℝ) - (n u 0 : ℝ)) * price t u := by
  simp only [stockPrice, ite_true, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single u]
  · rw [Finset.sum_eq_single 0]
    · simp only [PortOccupations.write, and_self, ite_true]
      ring
    · intro i _ hi
      simp [PortOccupations.write, hi]
    · simp
  · intro v _ hv
    simp [PortOccupations.write, hv]
  · simp

/-- Every retained output row has the full incoming grid price, including
the changed occupation and the unchanged spectator slots. -/
theorem contactRow_gridPrice (u : t.Port) (j : JointColumn H P) (q : LevelIndex d R s₀)
    (hq : j.level = some q) (ha : q.1.val + t.freq u * j.number u 0 ≤ s₀)
    (k : Fin (stored d R (q.1.val + t.freq u * j.number u 0) (t.freq u) q.2.val + 1)) :
    let hr := (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) q.2.isLt).1
    columnGridPrice ({j with
      number := j.number.write u 0 k.val
      level := some (contactRowLevel u ha hr k)} : JointColumn H P) =
      columnGridPrice j := by
  dsimp only
  let n := q.1.val + t.freq u * j.number u 0
  have hr : q.2.val < D d R n :=
    (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) q.2.isLt).1
  have hk : k.val * t.freq u ≤ n :=
    ((contact_occupation_iff (contact_freq_pos t u) hr).mp (Nat.le_of_lt_succ k.isLt)).1
  have htotal : (contactRowLevel u ha hr k).1.val + t.freq u * k.val = n := by
    change n - t.freq u * k.val + t.freq u * k.val = n
    exact Nat.sub_add_cancel (by simpa only [Nat.mul_comm] using hk)
  have htotal' :
      ((contactRowLevel u ha hr k).1.val : ℝ) + (t.freq u : ℝ) * (k.val : ℝ) =
        (q.1.val : ℝ) + (t.freq u : ℝ) * (j.number u 0 : ℝ) := by
    exact_mod_cast htotal
  rw [columnGridPrice_eq, columnGridPrice_eq]
  simp only [hq, Option.elim]
  have hs := stockPrice_write_sub j.number u k.val
  unfold price at hs
  unfold massLevel at hs ⊢
  linear_combination hs + gap d R * htotal'

private def installedContactUnitary (hR : 0 < R) (u : t.Port) (z : Draw t) :
    Unitary E.kit.H E.kit.H :=
  (sampledContactGate_exists H P u (fun _ => z u) hR).choose

private theorem installedContactUnitary_apply (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) :
    installedContactUnitary (H := H) (P := P) hR u z j.vector = j.emitted u z :=
  ((sampledContactGate_exists H P u (fun _ => z u) hR).choose_spec.1 j).trans
    (congrFun (emitted_localWord u z) j)

/-- The emit pulse selected by the sampled word at its physical port. -/
def installedContactPulse (hR : 0 < R) (u : t.Port) (z : Draw t) : Pulse E.kit.H :=
  wordContactPulse H P u (z u) hR (contactMiddle_lt_date t hR u)
    (contactEnvelope (contactMiddle_lt_date t hR u))
    (contactEnvelope_smoothDensity (contactMiddle_lt_date t hR u))

theorem exactBodyBank_emit_eq_installedContactPulse
    (pose : Frame E) (H : HousingTensor G) (P : PortBank T)
    (hR : 0 < R) {returnStart returnEnd : ℝ} (hret : returnStart < returnEnd)
    (on stop : ℝ) (move guides : Pulse E.kit.H)
    (chain : t.Port → Fin (relays d R) → Pulse E.kit.H)
    (launch read : t.Port → Pulse E.kit.H) (optical : ℝ → Op E.kit.H)
    (u : t.Port) (z : Draw t) :
    (exactBodyBank pose H P hR hret on stop move guides chain launch read optical).emit u (z u) =
      installedContactPulse (H := H) (P := P) hR u z :=
  rfl

/-- Use the actual positive logarithm and literal contact calendar.
The clock control is evaluated at elapsed time plus offset. -/
def bodyContactOrdinary (hR : 0 < R) (u : t.Port) (z : Draw t) (j : JointColumn H P)
    (w : ℝ × ℝ) : E.kit.H.E :=
  forward 1 w.1 (columnGridPrice j) •
    positivePulseOrbit (installedContactUnitary (H := H) (P := P) hR u z) (contactMiddle t u)
      (contactEnvelope (contactMiddle_lt_date t hR u)) j.vector (w.1 + w.2)

/-- The pulse orbit is exactly the incoming and outgoing phased column
on the two strict calendar collars. The emitted column includes the
actual word-dependent contact phase. -/
theorem bodyContactOrdinary_plateaus (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (w : ℝ × ℝ) :
    let l := contactMiddle t u
    let r := t.date u
    (w.1 + w.2 ≤ l + (r - l) / 8 →
      bodyContactOrdinary hR u z j w = forward 1 w.1 (columnGridPrice j) • j.vector) ∧
    (r - (r - l) / 8 ≤ w.1 + w.2 →
      bodyContactOrdinary hR u z j w = forward 1 w.1 (columnGridPrice j) • j.emitted u z) := by
  dsimp only
  let g := installedContactPulse (H := H) (P := P) hR u z
  let l := contactMiddle t u
  let r := t.date u
  let φ := contactEnvelope (contactMiddle_lt_date t hR u)
  let U := installedContactUnitary (H := H) (P := P) hR u z
  have hshape : Function.support φ ⊆ Ioo (l + (r - l) / 8) (r - (r - l) / 8) :=
    contactEnvelope_inner_support (contactMiddle_lt_date t hR u)
  constructor
  · intro h
    have hθ := flightPulseProgress_zero_of_support g
      (show g.first ≤ l + (r - l) / 8 by change l ≤ _; dsimp [l, r]; linarith [contactMiddle_lt_date t hR u])
      (fun q hq => (hshape hq).1) h
    change (∫ q in l..w.1 + w.2, φ q) = 0 at hθ
    have hstart := positivePulseOrbit_start U l φ j.vector
    unfold positivePulseOrbit at hstart
    rw [intervalIntegral.integral_same] at hstart
    change forward 1 w.1 (columnGridPrice j) •
      (positiveUnitaryLog U).bounded (forward 1 (∫ q in l..w.1 + w.2, φ q)) j.vector = _
    rw [hθ, hstart]
  · intro h
    have hθ := flightPulseProgress_one_of_support g (fun q hq => (hshape hq).2) h
    change (∫ q in l..w.1 + w.2, φ q) = 1 at hθ
    change forward 1 w.1 (columnGridPrice j) •
      (positiveUnitaryLog U).bounded (forward 1 (∫ q in l..w.1 + w.2, φ q)) j.vector = _
    rw [hθ, positiveUnitaryLog_applied]
    change forward 1 w.1 (columnGridPrice j) • U j.vector = _
    exact congrArg (forward 1 w.1 (columnGridPrice j) • ·)
      (installedContactUnitary_apply hR u z j)

/-- On the outgoing collar, each active row carries its own literal
grid phase and the sampled contact coefficient. -/
theorem bodyContactOrdinary_outgoing (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (q : LevelIndex d R s₀)
    (hq : j.level = some q) (ha : j.armed = true)
    (hcap : q.1.val + t.freq u * j.number u 0 ≤ s₀) (w : ℝ × ℝ)
    (hw : t.date u - (t.date u - contactMiddle t u) / 8 ≤ w.1 + w.2) :
    let n := q.1.val + t.freq u * j.number u 0
    let h := contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) q.2.isLt
    let m : Fin (stored d R n (t.freq u) q.2.val + 1) := ⟨j.number u 0, Nat.lt_succ_of_le h.2⟩
    bodyContactOrdinary hR u z j w = ∑ k, drivenContactBlock t u z n q.2.val k m •
      (let a : JointColumn H P := {j with
        number := j.number.write u 0 k.val
        level := some (contactRowLevel u hcap h.1 k)}
       forward 1 w.1 (columnGridPrice a) • a.vector) := by
  dsimp only
  rw [(bodyContactOrdinary_plateaus hR u z j w).2 hw,
    jointColumn_emitted_eq_drivenContactBlock u z j q hq ha hcap, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [contactRow_gridPrice u j q hq hcap k, smul_comm]

/-- The full first derivative agrees with the phased incoming branch
and phased emitted branch throughout the respective open collars. -/
theorem bodyContactOrdinary_collar_fderiv (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (w : ℝ × ℝ) :
    let l := contactMiddle t u
    let r := t.date u
    (w.1 + w.2 < l + (r - l) / 8 →
      fderiv ℝ (bodyContactOrdinary hR u z j) w =
        fderiv ℝ (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.vector) w) ∧
    (r - (r - l) / 8 < w.1 + w.2 →
      fderiv ℝ (bodyContactOrdinary hR u z j) w =
        fderiv ℝ (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.emitted u z) w) := by
  dsimp only
  constructor
  · intro hw
    let O : Set (ℝ × ℝ) := {v | v.1 + v.2 < contactMiddle t u + (t.date u - contactMiddle t u) / 8}
    have ho : IsOpen O := isOpen_lt (continuous_fst.add continuous_snd) continuous_const
    have hnear : bodyContactOrdinary hR u z j =ᶠ[𝓝 w]
        (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.vector) :=
      Filter.mem_of_superset (ho.mem_nhds (show w ∈ O from hw)) (fun v hv =>
        (bodyContactOrdinary_plateaus hR u z j v).1 (show v.1 + v.2 < _ from hv).le)
    exact hnear.fderiv_eq
  · intro hw
    let O : Set (ℝ × ℝ) := {v | t.date u - (t.date u - contactMiddle t u) / 8 < v.1 + v.2}
    have ho : IsOpen O := isOpen_lt continuous_const (continuous_fst.add continuous_snd)
    have hnear : bodyContactOrdinary hR u z j =ᶠ[𝓝 w]
        (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.emitted u z) :=
      Filter.mem_of_superset (ho.mem_nhds (show w ∈ O from hw)) (fun v hv =>
        (bodyContactOrdinary_plateaus hR u z j v).2 (show _ < v.1 + v.2 from hv).le)
    exact hnear.fderiv_eq

theorem bodyContactOrdinary_seam_fderiv (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (w : ℝ × ℝ) :
    (w.1 + w.2 = contactMiddle t u →
      fderiv ℝ (bodyContactOrdinary hR u z j) w =
        fderiv ℝ (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.vector) w) ∧
    (w.1 + w.2 = t.date u →
      fderiv ℝ (bodyContactOrdinary hR u z j) w =
        fderiv ℝ (fun v : ℝ × ℝ => forward 1 v.1 (columnGridPrice j) • j.emitted u z) w) := by
  have hlr := contactMiddle_lt_date t hR u
  have h := bodyContactOrdinary_collar_fderiv hR u z j w
  exact ⟨fun hw => h.1 (by linarith), fun hw => h.2 (by linarith)⟩

/-- The installed contact generates a joint C¹ path without an extra
regularity assumption at calendar seams. -/
theorem bodyContactOrdinary_contDiff (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) : ContDiff ℝ 1 (bodyContactOrdinary hR u z j) := by
  let e := columnGridPrice j
  have hp : ContDiff ℝ 1 (fun w : ℝ × ℝ => forward 1 w.1 e) := by
    unfold forward
    have h : ContDiff ℝ 1 (fun w : ℝ × ℝ => w.1 * e / 1) :=
      (contDiff_fst.mul contDiff_const).div_const _
    exact (Complex.contDiff_exp (𝕜 := ℝ)).comp
      (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp h))
  have h := contactMiddle_lt_date t hR u
  have hv := positivePulseOrbit_contDiff_one (installedContactUnitary (H := H) (P := P) hR u z)
    h (contactEnvelope h) (contactEnvelope_smoothDensity h) j.vector
  exact hp.smul (hv.comp (contDiff_fst.add contDiff_snd))

/-- At fixed clock offset, the derivative uses the full incoming grid
price and the original positive emit operator at the physical clock position. -/
theorem bodyContactOrdinary_hasDerivAt (hR : 0 < R) (u : t.Port) (z : Draw t)
    (j : JointColumn H P) (s ρ : ℝ) :
    let g := installedContactPulse (H := H) (P := P) hR u z
    let w := bodyContactOrdinary hR u z j (s, ρ)
    HasDerivAt (fun v => bodyContactOrdinary hR u z j (v, ρ))
      ((-Complex.I) • (columnGridPrice j • w + g.op (s + ρ) w)) s := by
  let g := installedContactPulse (H := H) (P := P) hR u z
  let e := columnGridPrice j
  let v := positivePulseOrbit (installedContactUnitary (H := H) (P := P) hR u z)
    (contactMiddle t u) (contactEnvelope (contactMiddle_lt_date t hR u)) j.vector
  have hq : HasDerivAt (fun r : ℝ => v (r + ρ))
      ((-Complex.I) • (g.op (s + ρ) (v (s + ρ)))) s := by
    have h := contactMiddle_lt_date t hR u
    have h := positivePulseOrbit_hasDerivAt (installedContactUnitary (H := H) (P := P) hR u z)
      h (contactEnvelope h) (contactEnvelope_smoothDensity h)
      j.vector (s + ρ)
    simpa only [g, v, installedContactPulse, installedContactUnitary, wordContactPulse,
      sampledContactPulse, Function.comp_def, one_smul] using
      h.scomp s ((hasDerivAt_id' s).add_const ρ)
  have hd := (forward_one_hasDerivAt e s).smul hq
  change HasDerivAt (fun r => forward 1 r e • v (r + ρ)) _ s
  convert hd using 1
  change (-Complex.I) • (e • (forward 1 s e • v (s + ρ)) +
      g.op (s + ρ) (forward 1 s e • v (s + ρ))) =
    forward 1 s e • ((-Complex.I) • g.op (s + ρ) (v (s + ρ))) +
      ((-Complex.I) * (e : ℂ) * forward 1 s e) • v (s + ρ)
  rw [add_comm]
  simp only [map_smul, ← Complex.coe_smul, smul_add, smul_smul, mul_comm, mul_assoc]

/-- Clock transport leaves the ordinary grid-plus-emit action at the
physical clock position, as an equality of representatives in Lebesgue L². -/
theorem bodyContactClock_grid_emit_ae (ξ : Dial R) (hR : 0 < R)
    (u : t.Port) (z : Draw t) (j : JointColumn H P) (s : ℝ) :
    let g := installedContactPulse (H := H) (P := P) hR u z
    let hv := bodyContactOrdinary_contDiff hR u z j
    let D := postdriveClockVectorDerivative ξ hR hv s (1, 0)
    let tick := (-Complex.I) • postdriveClockVectorDerivative ξ hR hv s (0, 1)
    (Complex.I • D - tick : (ClockL2 E.kit.H).E) =ᵐ[volume] fun q =>
      let w := bodyContactOrdinary hR u z j (s, q - s)
      initialClockProfile ξ (q - s) • (columnGridPrice j • w + g.op q w) := by
  dsimp only
  refine (postdriveClockVector_transport_ae ξ hR (bodyContactOrdinary_contDiff hR u z j) s).mono
    (fun q he => ?_)
  rw [he]
  let v := bodyContactOrdinary hR u z j
  have hF : HasFDerivAt v (fderiv ℝ v (s, q - s)) (s, q - s) :=
    ((bodyContactOrdinary_contDiff hR u z j).differentiable (by norm_num)
      (s, q - s)).hasFDerivAt
  have hinner : HasDerivAt (fun a : ℝ => (a, q - s)) (1, 0) s :=
    (hasDerivAt_id' s).prodMk (hasDerivAt_const s (q - s))
  have hd := hF.comp_hasDerivAt_of_eq s hinner rfl
  have hq : s + (q - s) = q := by ring
  have h := hd.unique (bodyContactOrdinary_hasDerivAt hR u z j s (q - s))
  have hI : Complex.I * (-Complex.I) = 1 := by rw [mul_neg, Complex.I_mul_I, neg_neg]
  change Complex.I • (initialClockProfile ξ (q - s) • fderiv ℝ v (s, q - s) (1, 0)) = _
  rw [h, hq, smul_comm Complex.I (initialClockProfile ξ (q - s))]
  congr 1
  rw [smul_smul, hI, one_smul]

/-- The literal emit path supplies the elapsed derivative and tick on
the installed engine, using its mounted Fourier compression. -/
theorem bodyContactOrdinary_autonomous_projection (Y : Engine E) (hR : 1 ≤ R) {B : ℝ}
    (hB : ∀ q, ‖Y.schedule q‖ ≤ B) (u : t.Port) (z : Draw t) (j : JointColumn H P) :
    ∃ U : Iso Y.H (ClockL2 E.kit.H),
      Y.control = sandwich U.toContinuousLinearMap (clockMultiply Y.schedule Y.positive.2.1 hB) ∧
      ∀ s ∈ Icc (loadTime R) Y.stop,
        let hr := zero_lt_one.trans_le hR
        let A := U.toContinuousLinearMap.adjoint
        let hv := bodyContactOrdinary_contDiff hr u z j
        let φ := postdriveClockVector Y.dial hr hv
        let D := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
        let tick := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
        HasDerivAt (fun a => A (φ a)) (A D) s ∧
          A tick = clockTick Y (A (φ s)) ∧
          Complex.I • A D - clockTick Y (A (φ s)) = A (Complex.I • D - tick) :=
  postdriveClock_autonomous_projection Y hR hB
    (bodyContactOrdinary_contDiff (zero_lt_one.trans_le hR) u z j)

/-- The contact comparison on a postdrive cut, conditional on the bare
graph and the physical action defect for the entire installed schedule. -/
theorem bodyContactOrdinary_residual_between (Y : Engine E) (hR : 1 ≤ R)
    {B a b' : ℝ} (hab : a ≤ b') (hdates : Icc a b' ⊆ Icc (loadTime R) Y.stop)
    (hB : ∀ q, ‖Y.schedule q‖ ≤ B) (U : Iso Y.H (ClockL2 E.kit.H))
    (hF : ∀ a w, (U (Y.parts.pair w a) : ℝ → E.kit.H.E) =ᵐ[volume]
      fun q => dialFourierIso Y.dial (Y.dial.T / 2) 0 a q • w)
    (hU : Y.control = sandwich U.toContinuousLinearMap
      (clockMultiply Y.schedule Y.positive.2.1 hB))
    (input : Y.H.E) (u : t.Port) (z : Draw t) (j : JointColumn H P)
    (bare : ℝ → (ClockL2 E.kit.H).E) :
    let hr := zero_lt_one.trans_le hR
    let hv := bodyContactOrdinary_contDiff hr u z j
    let A := U.toContinuousLinearMap.adjoint
    let φ := postdriveClockVector Y.dial hr hv
    let D s := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
    let tick s := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
    let K := clockMultiply Y.schedule Y.positive.2.1 hB
    let defect s := bare s + K (φ s) - (Complex.I • D s - tick s)
    (∀ s ∈ Icc a b', Graph Y.base.operator (A (φ s)) (A (bare s))) →
    IntervalIntegrable defect volume a b' →
    let budget := ‖input - A (φ a)‖ +
      ∫ s in a..b', ‖defect s‖ + B * ‖(1 - projector U) (φ s)‖
    ‖Y.evolution (b' - a) input - A (φ b')‖ ≤ budget ∧
      ‖U (Y.evolution (b' - a) input) - φ b'‖ ≤
        budget + ‖(1 - projector U) (φ b')‖ := by
  dsimp only
  intro hb hi
  let hr := zero_lt_one.trans_le hR
  let hv := bodyContactOrdinary_contDiff hr u z j
  let φ := postdriveClockVector Y.dial hr hv
  let D s := postdriveClockVectorDerivative Y.dial hr hv s (1, 0)
  let tick s := (-Complex.I) • postdriveClockVectorDerivative Y.dial hr hv s (0, 1)
  let K := clockMultiply Y.schedule Y.positive.2.1 hB
  let defect s := bare s + K (φ s) - (Complex.I • D s - tick s)
  have hsign (s : ℝ) (_ : s ∈ Icc a b') :
      -defect s = Complex.I • D s - bare s - tick s - K (φ s) := by
    dsimp only [defect]
    abel
  simpa only [norm_neg] using
    (autonomous_projected_residual_between Y hab hB U hU input
      (fun s _ => postdriveClockVector_hasDerivAt Y.dial hr hv s) hb
      (fun s hs => (postdriveClock_projected_transport Y hR U hF hv (hdates hs)).2.1)
      hsign hi.neg)

end QG.Scalar.Records
