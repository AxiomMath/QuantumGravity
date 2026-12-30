import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorRawVacuum
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalBudget
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots

/-! The exact terminal tail on the augmented field, with the partner still
present wherever its body label is legal. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private emptyEdge output_emptyEdge edgeAddress_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerRawVacuumColumn
open private terminal_arrival_budget canonical_terminal_retention from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryTerminalSlots
open private terminal_vacuum_eq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
open private partnerGroundIndex partnerGround_unique partnerLevelProjection_ground
  partnerLevelProjection_apply partnerExitStep_support partnerEmpty_step
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open private propagation from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private visitSlotSpace_mono from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private liveResidual_norm_le from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExitComparison
open private iterate_unitary_norm unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}

private abbrev Body := partnerBodyHilbert x d D
private abbrev Past := partnerSlotSupport x d D H (1 ≤ ·)

variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev Y := walk (x := x) (H := H) G A E decay
private abbrev C := (comparison G A K E hmargin decay).map
private abbrev U := partnerExitStep x d D (C G A K E hmargin decay)
private abbrev prop := propagation G A K E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
private abbrev raw := stationaryGatesWithExterior (F := F) G A E

private def terminalFactor (i : PartnerBodyIndex d D) : ℝ :=
  if h : boundary d i.1 then terminalRetention G F h i.2.1 else 0

/-- The original terminal support condition on the full augmented carrier. -/
def OnTerminal (v : (Body (x := x) (d := d) (D := D)).E) : Prop :=
  ∀ i : PartnerBodyIndex d D, 0 < i.1 → ¬ boundary d i.1 → v i = 0

private theorem body_other (i : PartnerBodyIndex d D) {m : ℕ} (hi : i.1 ≠ m)
    (j : Fin (dimension d m)) (a : Option D.Index) (v : x.H.E) :
    partnerBody x d D m j a v i = 0 := by
  unfold partnerBody
  split
  · exact lp.single_apply_ne _ _ _ (fun h => hi (congrArg Sigma.fst h))
  · rfl

private theorem output_other (i : PartnerBodyIndex d D) {m : ℕ}
    (a : Option D.Index) (e : PartnerWalk.Edge d) (hi : i.1 ≠ e.level)
    (w : (Y (F := F) (x := x) (H := H) G A E decay).slot.rem.E) :
    PartnerWalk.output (Y G A E decay) P (partnerBody x d D) m a e w i = 0 := by
  unfold PartnerWalk.output
  split
  · cases a with
    | none => rfl
    | some b => exact body_other i hi _ _ _
  · exact body_other i hi _ _ _

private theorem terminal_basis_coordinate {m : ℕ} (hm : boundary d m)
    (j : Fin (dimension d m)) (a : Option D.Index) (ha : PartnerWalk.legal s m a)
    (z : x.H.E) (hz : z ∈ visitSlotSpace x H d (1 ≤ ·))
    (i : PartnerBodyIndex d D) (hi : 0 < i.1) :
    U G A K E hmargin decay (partnerBody x d D m j a z) i =
      (terminalFactor (D := D) (F := F) G i : ℂ) • visitFree d x (partnerBody x d D m j a z i) := by
  let Y := Y (F := F) (x := x) (H := H) G A E decay
  have hz' : z ∈ visitSlotSpace x H d (· ≠ 0) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) hz
  have hY : range (Y.slot.V PartnerWalk.vacuumWord) = (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_vacuum x H d G.spacing_pos
  have hr : z ∈ range (Y.slot.V PartnerWalk.vacuumWord) := hY ▸ hz'
  obtain ⟨w, rfl⟩ := hr
  let b := PartnerWalk.atAddress Y (partnerBody x d D) (PartnerWalk.emptyAddress m j a) w
  let T := lp.evalCLM ℂ (fun _ : PartnerBodyIndex d D => x.H.E) 2 i
  let e₀ : PartnerWalk.Edge d := emptyEdge j
  let q : ℂ := terminalRetention G F hm j
  have hcol := T.hasSum (vacuumColumn G A K E hmargin decay (Or.inl (Or.inr (Or.inr (Or.inr hm)))) j a ha w)
  have hraw : ∀ e : PartnerWalk.Edge d, (raw (F := F) G A E).C e.address (m,j.val,0) =
      (stationaryGates G A F).C e.address (m,j.val,0) := fun e =>
    stationaryGatesWithExterior_vacuum_unchanged G A E (fun h => h.2.2.1 hm) j e.address
  have hq : (raw (F := F) G A E).C e₀.address (m,j.val,0) = q := by
    rw [hraw]
    change stationaryVacuum (stationaryGates G A F) m j j = _
    rw [terminal_vacuum_eq G A hm, Matrix.diagonal_apply_eq]
    rfl
  have hsum : C G A K E hmargin decay b i = q • b i := by
    have hs : HasSum (fun e : PartnerWalk.Edge d => if e = e₀ then q • b i else 0) (q • b i) :=
      hasSum_ite_eq e₀ _
    refine hcol.unique (hs.congr_fun fun e => ?_)
    symm
    change (if e = e₀ then q • b i else 0) =
      (raw (F := F) G A E).C e.address (m,j.val,0) •
        PartnerWalk.output Y P (partnerBody x d D) m a e w i
    by_cases he : e = e₀
    · rw [he, ite_eq_left rfl, hq, output_emptyEdge]
    · rw [ite_eq_right he]
      by_cases hc : (raw (F := F) G A E).C e.address (m,j.val,0) = 0
      · rw [hc, zero_smul]
      · rw [hraw] at hc
        rcases ((stationaryGates G A F).last m hm).choose_spec j |>.2.2 e.address hc with hh | hh
        · exact False.elim (he (edgeAddress_injective hh))
        · have hz : e.level = 0 := congrArg Prod.fst hh
          rw [output_other G A E decay i a e (fun h => hi.ne' (h.trans hz)) w, smul_zero]
  change visitFree d x (C G A K E hmargin decay b i) =
    (terminalFactor (D := D) (F := F) G i : ℂ) • visitFree d x (b i)
  rw [hsum, map_smul]
  let l : PartnerBodyIndex d D := ⟨m,j,⟨a,ha⟩⟩
  by_cases he : i = l
  · subst i
    simp [terminalFactor, l, hm, q]
  · have hb : b i = 0 := by
      change partnerBody x d D m j a (Y.slot.V PartnerWalk.vacuumWord w) i = 0
      rw [partnerBody, dite_eq_left ha]
      exact lp.single_apply_ne _ _ _ he
    rw [hb, map_zero, smul_zero, smul_zero]

private theorem terminal_coordinate {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (ht : OnTerminal v)
    (i : PartnerBodyIndex d D) (hi : 0 < i.1) :
    U G A K E hmargin decay v i =
      (terminalFactor (D := D) (F := F) G i : ℂ) • visitFree d x (v i) := by
  let eval := lp.evalCLM ℂ (fun _ : PartnerBodyIndex d D => x.H.E) 2 i
  let X := eval.comp (unitaryOp (U G A K E hmargin decay))
  let Z := (terminalFactor (D := D) (F := F) G i : ℂ) • (unitaryOp (visitFree d x)).comp eval
  have hs := lp.hasSum_single ENNReal.ofNat_ne_top v
  change X v = Z v
  refine (X.hasSum hs).unique ((Z.hasSum hs).congr_fun fun j => ?_)
  symm
  let b : (Body (x := x) (d := d) (D := D)).E := lp.single 2 j (v j)
  change Z b = X b
  change (terminalFactor (D := D) (F := F) G i : ℂ) • visitFree d x (b i) =
    U G A K E hmargin decay b i
  by_cases h0 : j.1 = 0
  · have hj := partnerGround_unique d D j h0
    subst j
    change (terminalFactor (D := D) (F := F) G i : ℂ) • visitFree d x ((partnerEmpty x d D) (v _) i) =
      U G A K E hmargin decay ((partnerEmpty x d D) (v _)) i
    rw [partnerEmpty_step x d D H (C G A K E hmargin decay) (prop G A K E hmargin decay) (hv _)]
    have hg (z : x.H.E) : (partnerEmpty x d D) z i = 0 :=
      lp.single_apply_ne _ _ _ (fun he => hi.ne' (congrArg Sigma.fst he))
    rw [hg, hg, map_zero, smul_zero]
  · by_cases hb : boundary d j.1
    · let y := partnerBody x d D j.1 j.2.1 j.2.2.val (v j)
      have hy : y = lp.single 2 j (v j) := by
        rw [show y = partnerBody x d D j.1 j.2.1 j.2.2.val (v j) from rfl,
          partnerBody, dite_eq_left j.2.2.property]
        cases j
        rfl
      rw [show b = y from hy.symm]
      exact (terminal_basis_coordinate G A K E hmargin decay hb _ _ j.2.2.property _ (hv j) i hi).symm
    · dsimp only [b]
      rw [ht j (Nat.pos_of_ne_zero h0) hb, lp.single_zero, map_zero]
      simp

/-- The ground and terminal mask on the original augmented coordinates. -/
def terminalPart (v : (Body (x := x) (d := d) (D := D)).E) : (Body (x := x) (d := d) (D := D)).E :=
  ⟨fun i => if i.1 = 0 ∨ boundary d i.1 then v i else 0,
    (lp.memℓp v).mono' (fun i => by split <;> simp)⟩

@[simp] theorem terminalPart_apply (v : (Body (x := x) (d := d) (D := D)).E)
    (i : PartnerBodyIndex d D) :
    terminalPart v i = if i.1 = 0 ∨ boundary d i.1 then v i else 0 := rfl

private abbrev residual : Op (Body (x := x) (d := d) (D := D)) :=
  1 - projector (partnerEmpty x d D)

private theorem residual_apply (v : (Body (x := x) (d := d) (D := D)).E) (i : PartnerBodyIndex d D) :
    residual v i = if i.1 = 0 then 0 else v i := by
  change v i - (projector (partnerEmpty x d D) v) i = _
  rw [← partnerLevelProjection_ground, partnerLevelProjection_apply]
  split <;> simp

private theorem terminal_step_support {v : (Body (x := x) (d := d) (D := D)).E}
    (hv : v ∈ Past (H := H)) (ht : OnTerminal v) :
    OnTerminal (U G A K E hmargin decay v) := by
  intro i hi hb
  rw [terminal_coordinate G A K E hmargin decay hv ht i hi, terminalFactor, dite_eq_right hb,
    Complex.ofReal_zero, zero_smul]

private theorem terminal_step_residual {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    {v : (Body (x := x) (d := d) (D := D)).E} (hv : v ∈ Past (H := H)) (ht : OnTerminal v) :
    ‖residual (U G A K E hmargin decay v)‖ ≤ ρ * ‖residual v‖ := by
  have hq (i : PartnerBodyIndex d D) : terminalFactor (F := F) G i ∈ Icc 0 ρ := by
    unfold terminalFactor
    split
    · exact ⟨Real.sqrt_nonneg _, hret _ _ _⟩
    · exact ⟨le_rfl, hρ⟩
  have h : ‖residual (U G A K E hmargin decay v)‖ ≤ ‖(ρ : ℂ) • residual v‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖residual (U G A K E hmargin decay v) i‖ ≤ ‖(ρ : ℂ) • residual v i‖
    by_cases hi : i.1 = 0
    · rw [residual_apply, residual_apply, ite_eq_left hi, ite_eq_left hi, smul_zero]
    · rw [residual_apply, residual_apply, ite_eq_right hi, ite_eq_right hi,
        terminal_coordinate G A K E hmargin decay hv ht i (Nat.pos_of_ne_zero hi),
        norm_smul, norm_smul, (visitFree d x).norm_map, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hq i).1, Real.norm_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_right (hq i).2 (norm_nonneg _)
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ] at h

/-- On arbitrary coherent ground-plus-terminal input, the original
unthinned comparison walk contracts the positive body residual by
the terminal retention rate at every visit. -/
theorem terminal_tail {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    {v : (Body (x := x) (d := d) (D := D)).E} (hv : v ∈ Past (H := H)) (ht : OnTerminal v)
    (k : ℕ) :
    let W := data G A K E hmargin decay
    ‖(1 - projector W.empty) (W.U^[k] v)‖ ≤ ρ ^ k * ‖(1 - projector W.empty) v‖ := by
  change ‖residual ((U G A K E hmargin decay)^[k] v)‖ ≤ ρ ^ k * ‖residual v‖
  let V := U G A K E hmargin decay
  have hs (n : ℕ) : V^[n] v ∈ Past (H := H) ∧ OnTerminal (V^[n] v) := by
    induction n with
    | zero => exact ⟨hv, ht⟩
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        refine ⟨?_, terminal_step_support G A K E hmargin decay ih.1 ih.2⟩
        simpa using partnerExitStep_support x d D H G.spacing_pos (C G A K E hmargin decay)
          (prop G A K E hmargin decay) 1 ih.1
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (terminal_step_residual G A K E hmargin decay hρ hret (hs k).1 (hs k).2).trans
        ((mul_le_mul_of_nonneg_left ih hρ).trans_eq (mul_assoc _ _ _).symm)

/-- After a cutoff the remaining contribution to the residual is the
norm of the literal off-terminal component plus the geometric tail
of the coherent ground-plus-terminal component. -/
theorem terminal_tail_after_cutoff {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    {v : (Body (x := x) (d := d) (D := D)).E} (hv : v ∈ Past (H := H)) (N k : ℕ) :
    let V := U G A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[N + k] v)‖ ≤
      ‖V^[N] v - terminalPart (V^[N] v)‖ + ρ^k * ‖v‖ := by
  let V := U G A K E hmargin decay
  let w := V^[N] v
  let z := terminalPart w
  let u := w - z
  have hw (n : ℕ) : V^[n] v ∈ Past (H := H) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        simpa using partnerExitStep_support x d D H G.spacing_pos (C G A K E hmargin decay)
          (prop G A K E hmargin decay) 1 ih
  have hz : z ∈ Past (H := H) := by
    intro i
    change terminalPart w i ∈ _
    rw [terminalPart_apply]
    split
    · exact hw N i
    · exact Submodule.zero_mem _
  have ht : OnTerminal z := by
    intro i hi hb
    exact ite_eq_right (not_or_intro hi.ne' hb)
  have hnorm : ‖z‖ ≤ ‖w‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    change ‖terminalPart w i‖ ≤ ‖w i‖
    rw [terminalPart_apply]
    split <;> simp
  have hupper := (liveResidual_norm_le (partnerEmpty x d D) (V^[k] u)).trans_eq
    (iterate_unitary_norm V k u)
  have hterminal := terminal_tail G A K E hmargin decay hρ hret hz ht k
  change ‖residual (V^[k] z)‖ ≤ ρ^k * ‖residual z‖ at hterminal
  change ‖residual (V^[N + k] v)‖ ≤ ‖u‖ + ρ^k * ‖v‖
  rw [add_comm N k, Function.iterate_add_apply]
  change ‖residual (V^[k] w)‖ ≤ _
  have hsplit : residual (V^[k] w) = residual (V^[k] u) + residual (V^[k] z) := by
    rw [← sub_add_cancel w z, ← unitaryOp_pow_apply, map_add, map_add,
      unitaryOp_pow_apply, unitaryOp_pow_apply]
  rw [hsplit]
  refine (norm_add_le _ _).trans (add_le_add hupper (hterminal.trans ?_))
  exact mul_le_mul_of_nonneg_left
    (((liveResidual_norm_le (partnerEmpty x d D) z).trans hnorm).trans_eq
      (iterate_unitary_norm V N v)) (pow_nonneg hρ _)

/-- The original logarithmic terminal allowance pays the entire
ground-plus-terminal component of the augmented walk. The off-terminal
error is only measured once, on the same carrier at the cutoff. -/
theorem terminal_tail_after_logarithmic_cutoff {R B : ℝ}
    (hR : 2 ≤ R) (hlog : 1 ≤ Real.log R)
    (hll : 1 ≤ Real.log (Real.log R))
    (hB : 1 + d.A * d.C ^ 2 / 2 ≤ B) (hB₀ : 0 ≤ B)
    (ht : 1 ≤ Real.log s.2.1) (hcompare : Real.log R / 2 ≤ Real.log s.2.1)
    (hlarge : ((25 : ℝ) * B ^ 3)^2 ≤ Real.log R)
    {v : (Body (x := x) (d := d) (D := D)).E} (hv : v ∈ Past (H := H)) (hn : ‖v‖ ≤ 1)
    (N k : ℕ) (hk : terminalExtraSlots R ≤ k)
    (hupper : let V := U G A K E hmargin decay
      ‖V^[N] v - terminalPart (V^[N] v)‖ ≤ R ^ (-Real.log (Real.log R)) / 2) :
    let W := data G A K E hmargin decay
    ‖(1 - projector W.empty) (W.U^[N + k] v)‖ ≤ R ^ (-Real.log (Real.log R)) := by
  let ρ := (Real.log R) ^ (-1/4 : ℝ)
  have hρ : 0 ≤ ρ := Real.rpow_nonneg (by linarith) _
  have hret m (hm : boundary d m) j : terminalRetention G F hm j ≤ ρ :=
    canonical_terminal_retention G F hB hB₀ ht hcompare hlog hlarge hm j
  have htail : ρ^k ≤ R ^ (-Real.log (Real.log R)) / 2 := by
    simpa only [Real.rpow_zero, mul_one] using
      (terminal_arrival_budget hR hlog (by simpa only [zero_add] using hll : (0 : ℝ) + 1 ≤ _) hρ le_rfl hk)
  have h := terminal_tail_after_cutoff G A K E hmargin decay hρ hret hv N k
  dsimp only at hupper
  exact h.trans ((add_le_add hupper ((mul_le_of_le_one_right (pow_nonneg hρ _) hn).trans htail)).trans_eq
    (by ring))

end QG.Scalar.Microscopic.StationaryExterior
