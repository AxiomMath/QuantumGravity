import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightPartialRotation
import QG.Scalar.BlackHoles.Records.OpticalTransport.FlightReachedReceiverVacuum

/-! The short body drive and the old-guide receipt on the original run. -/

noncomputable section

open MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Records

open ScalarModel ScalarModel.Null ScalarModel.BH ScalarModel.BH.Driven ScalarModel.RecordTape
open QG.Canonical.BodyLaunch QG.Canonical.RelayBank

variable {c : Constants} {x : Realized c} {w : ScalarModel.Field x} {j : ℝ}
variable {F : Barrier} {f : Factors x} {B : QG.Canonical.BH.System w f j F}
variable {i : Bool} {R : ℝ} {b : Radius} {d : Mesh} {p : Body.Calibration b}
variable {M : Body.Assignment f p} {A : QG.Canonical.BH.Occupation B} {h : R ≥ A.first}
variable {ε C δ : ℝ} {Q : QG.Canonical.BH.Driven.Plan M A i h d ε C δ} {r : Q.Settings}

/-- Endpoints of the sine rotation used by the body drive, with its common phase. -/
theorem bodyArc_endpoints {K : Hilbert} (g : Pulse K) (v w : ℝ → K.E) :
    let y := fun q => cis (-physicalArc g q) •
      (Real.cos (physicalArc g q) • v q + Real.sin (physicalArc g q) • w q)
    y g.first = v g.first ∧ y g.last = (-Complex.I) • w g.last := by
  have hfirst : physicalArc g g.first = 0 := by simp [physicalArc]
  have hlast : physicalArc g g.last = Real.pi / 2 := by
    change Real.pi / 2 * flightPulseProgress g g.last = _
    rw [flightPulseProgress_last, mul_one]
  have hphase : cis (-(Real.pi / 2)) = -Complex.I := by
    rw [cis, Complex.ofReal_neg, mul_neg, Complex.exp_neg, Complex.ofReal_div,
      Complex.ofReal_ofNat, mul_comm Complex.I (↑Real.pi / 2), Complex.exp_pi_div_two_mul_I]
    field_simp [Complex.I_ne_zero]
    rw [pow_two, Complex.I_mul_I, neg_neg]
  exact ⟨by simp [hfirst, cis], by simp [hlast, hphase]⟩

/-- Evaluate the installed body comparison at the two physical times
corresponding to its clock endpoints. The outgoing column retains the
apparatus phase and the offset-dependent carrier in the original row. -/
theorem installedBodyArc_endpoints (V : QG.Canonical.BH.Driven.Run Q r)
    (ρ : ℝ) (v : Letters.E) :
    let g := V.commands.move
    let carrier := fun s => V.commands.row.apparatusPhase s * cis (ρ * massLevel d R Q.start)
    let u := fun s => Q.base.kit.free (c.length * (s - loadTime R))
      (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v))
    let y := fun s => carrier s • Q.base.install
      (V.commands.row.leaving (s + ρ) ρ (Q.load.ψ v))
    let path := fun s => cis (-physicalArc g (s + ρ)) •
      (Real.cos (physicalArc g (s + ρ)) • u s + Real.sin (physicalArc g (s + ρ)) • y s)
    path (g.first - ρ) = u (g.first - ρ) ∧
      path (g.last - ρ) = ((-Complex.I) * carrier (g.last - ρ)) •
        Q.base.install (V.commands.row.leaving g.last ρ (Q.load.ψ v)) := by
  dsimp only
  simp only [sub_add_cancel]
  have hends := bodyArc_endpoints V.commands.move
    (fun q => Q.base.kit.free (c.length * (q - ρ - loadTime R))
      (Q.base.install (QG.Canonical.BH.Driven.arrival A i R h v)))
    (fun q => (V.commands.row.apparatusPhase (q - ρ) * cis (ρ * massLevel d R Q.start)) •
      Q.base.install (V.commands.row.leaving q ρ (Q.load.ψ v)))
  simpa only [smul_smul] using hends

/-- The ideal body exchange takes the incoming column to its outgoing
partner with the sign required by the positive-sine rotation. -/
theorem installedBodyExchange_action (V : QG.Canonical.BH.Driven.Run Q r)
    {q ρ : ℝ} (hq : q ∈ Icc V.commands.move.first V.commands.move.last)
    (hρ : ρ ∈ Icc (-width R) (width R)) (v : Q.load.H.E) :
    let row := V.commands.row
    let u := row.entering q ρ v
    let y := row.leaving q ρ v
    let K := exchangeGenerator row.nonvac (row.exchange q)
    K u = u + Complex.I • y ∧ K y = y - Complex.I • u := by
  let row := V.commands.row
  obtain ⟨hu, hy, hE, hA, hZ, hZA⟩ := row.action q hq ρ hρ v
  let u := row.entering q ρ v
  let y := row.leaving q ρ v
  let K := exchangeGenerator row.nonvac (row.exchange q)
  change K u = u + Complex.I • y ∧ K y = y - Complex.I • u
  constructor
  · simp only [K, u, y, exchangeGenerator, add_apply, smul_apply, sub_apply, hu, hE, hZA,
      sub_zero]
  · change row.nonvac y + Complex.I • ((row.exchange q - (row.exchange q).adjoint) y) =
      y - Complex.I • u
    rw [sub_apply, hy, hZ, hA, zero_sub, smul_neg, sub_eq_add_neg]

/-- The compact error on any partial-rotation combination is paid by the
existing sum of the two applied compression errors. -/
theorem installedBodyExchange_compact_error (V : QG.Canonical.BH.Driven.Run Q r)
    {q ρ : ℝ} (hq : q ∈ Icc V.commands.move.first V.commands.move.last)
    (hρ : ρ ∈ Icc (-width R) (width R)) (v : Q.load.H.E)
    {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
    let row := V.commands.row
    let K := row.compact.generator q - exchangeGenerator row.nonvac (row.exchange q)
    ‖K (a • row.entering q ρ v + b • row.leaving q ρ v)‖ ≤ δ * ‖v‖ := by
  let row := V.commands.row
  let K := row.compact.generator q - exchangeGenerator row.nonvac (row.exchange q)
  change ‖K (a • row.entering q ρ v + b • row.leaving q ρ v)‖ ≤ _
  rw [map_add, map_smul, map_smul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  calc
    _ ≤ ‖K (row.entering q ρ v)‖ + ‖K (row.leaving q ρ v)‖ :=
      add_le_add ((mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (one_mul _))
        ((mul_le_mul_of_nonneg_right hb (norm_nonneg _)).trans_eq (one_mul _))
    _ ≤ _ := row.compress q hq ρ hρ v

/-- The leaving chart of the short drive and the before chart of the receipt
use the same field phase at every schedule date and the same offset. -/
private theorem bodyLeaving_pair_eq_oldReceiptBefore (V : QG.Canonical.BH.Driven.Run Q r)
    (q ρ : ℝ) (u : (Dits Q.load.old).E) (v : (Dits Q.load.rem).E) :
    Q.base.install (V.commands.row.leaving q ρ (Q.load.split.pair u v)) =
      V.oldReceipt.before q ρ (Q.load.split.pair u v) := by
  rw [V.commands.row.leavingAction, V.oldReceipt.beforeAction, V.sharedOldPrice]

/-- The transition between the two named field charts holds on every coherent admitted
input, at the same clock date and offset. -/
theorem bodyLeaving_eq_oldReceiptBefore (V : QG.Canonical.BH.Driven.Run Q r)
    (q ρ : ℝ) (v : Q.load.H.E) :
    Q.base.install (V.commands.row.leaving q ρ v) = V.oldReceipt.before q ρ v := by
  have he : Q.base.install.toContinuousLinearMap.comp
      (V.commands.row.leaving q ρ).toContinuousLinearMap =
        (V.oldReceipt.before q ρ).toContinuousLinearMap := by
    apply QG.Recognition.onTotal (QG.Witness.pairTotal Q.load.split)
    rintro ⟨u, b⟩
    exact bodyLeaving_pair_eq_oldReceiptBefore V q ρ u b
  exact DFunLike.congr_fun he v

/-- The two receipt endpoint columns with the actual envelope progress. -/
def oldReceiptOrbit (V : QG.Canonical.BH.Driven.Run Q r) (ρ : ℝ) (u : Q.load.H.E) (q : ℝ) :
    Q.base.kit.H.E :=
  flightBlend (flightPulseProgress V.commands.guides q)
    (V.oldReceipt.before q ρ u) (V.oldReceipt.after q ρ u)

theorem oldReceiptOrbit_first (V : QG.Canonical.BH.Driven.Run Q r) (ρ : ℝ) (u : Q.load.H.E) :
    oldReceiptOrbit V ρ u V.commands.guides.first =
      V.oldReceipt.before V.commands.guides.first ρ u := by
  rw [oldReceiptOrbit, flightPulseProgress_first, flightBlend_zero]

theorem oldReceiptOrbit_last (V : QG.Canonical.BH.Driven.Run Q r) (ρ : ℝ) (u : Q.load.H.E) :
    oldReceiptOrbit V ρ u V.commands.guides.last =
      V.oldReceipt.after V.commands.guides.last ρ u := by
  rw [oldReceiptOrbit, flightPulseProgress_last, flightBlend_one]

/-- The receipt chart continues as its original outgoing column on the
whole interval after the compact envelope, including the pin entrance. -/
theorem oldReceiptOrbit_after (V : QG.Canonical.BH.Driven.Run Q r) (ρ : ℝ)
    (u : Q.load.H.E) {q : ℝ} (hq : V.commands.guides.last ≤ q) :
    oldReceiptOrbit V ρ u q = V.oldReceipt.after q ρ u := by
  let g := V.commands.guides
  have hs : Function.support g.shape ⊆ Ioc g.first q :=
    (subset_tsupport g.shape).trans (g.envelope.2.2.2.trans
      (fun _ ht => ⟨ht.1, ht.2.le.trans hq⟩))
  have hprogress : flightPulseProgress g q = 1 := by
    rw [flightPulseProgress, intervalIntegral.integral_eq_integral_of_support_subset hs,
      g.envelope.2.2.1]
  rw [oldReceiptOrbit, hprogress, flightBlend_one]

/-- Exact propagation of a reciprocal moving pair for the installed swap,
modulo the supplied motion of each endpoint under the other terms. -/
theorem oldReceiptOrbit_exactExchange (V : QG.Canonical.BH.Driven.Run Q r)
    {q : ℝ} {u v : ℝ → Q.base.kit.H.E} {Gu Gv : Q.base.kit.H.E}
    (hu : HasDerivAt u ((-Complex.I) • Gu) q)
    (hv : HasDerivAt v ((-Complex.I) • Gv) q)
    (hs : V.oldReceipt.swap q (u q) = v q) :
    let g := V.commands.guides
    let θ := flightPulseProgress g
    let ψ := fun s => flightBlend (θ s) (u s) (v s)
    HasDerivAt ψ ((-Complex.I) • (flightBlend (θ q) Gu Gv + g.op q (ψ q))) q := by
  let g := V.commands.guides
  let S := unitaryOp (V.oldReceipt.swap q)
  have hforward : S (u q) = v q := hs
  have hreverse : S (v q) = u q := by
    change V.oldReceipt.swap q (v q) = u q
    rw [← hs, V.oldReceipt.involution]
  have he := flightBlend_residual (g.op q) S (g.envelope.2.1 q)
    (V.oldReceipt.generator q) (flightPulseProgress_hasDerivAt g q)
    (ev := 0) (ew := 0) (by simpa only [add_zero] using hu)
    (by simpa only [add_zero] using hv)
  simpa only [flightBlendDefect, hforward, hreverse, sub_self, flightBlend,
    smul_zero, add_zero] using he.1

/-- The original compact exchange contributes exactly its installed pulse
generator. The defect is priced by the two actual applied column errors
and any residuals in the moving endpoint equations. -/
theorem oldReceiptOrbit_residual (V : QG.Canonical.BH.Driven.Run Q r)
    {q ρ : ℝ} (hq : q ∈ Icc V.commands.guides.first V.commands.guides.last)
    (hρ : ρ ∈ Icc (-width R) (width R)) (u : Q.load.H.E) (hu : ‖u‖ ≤ 1)
    {Gb Ga eb ea : Q.base.kit.H.E}
    (hb : HasDerivAt (fun s => V.oldReceipt.before s ρ u) ((-Complex.I) • Gb + eb) q)
    (ha : HasDerivAt (fun s => V.oldReceipt.after s ρ u) ((-Complex.I) • Ga + ea) q) :
    let g := V.commands.guides
    let θ := flightPulseProgress g q
    ∃ e, HasDerivAt (oldReceiptOrbit V ρ u)
      ((-Complex.I) • (flightBlend θ Gb Ga + g.op q (oldReceiptOrbit V ρ u q)) + e) q ∧
      ‖e‖ ≤ ‖eb‖ + ‖ea‖ + Real.pi / 2 * g.shape q * δ := by
  let g := V.commands.guides
  let S := unitaryOp (V.oldReceipt.swap q)
  have he := flightBlend_residual (g.op q) S (g.envelope.2.1 q)
    (V.oldReceipt.generator q) (flightPulseProgress_hasDerivAt g q) hb ha
  refine ⟨_, he.1, he.2.trans ?_⟩
  exact add_le_add_right
    (mul_le_mul_of_nonneg_left (V.oldReceipt.transfer q hq ρ hρ u hu)
      (mul_nonneg (div_nonneg Real.pi_pos.le (by norm_num : (0 : ℝ) ≤ 2)) (g.envelope.2.1 q))) _

end QG.Scalar.Records
