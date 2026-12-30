import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail

/-! First-zero residence on the actual augmented comparison carrier. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Boson
open scoped Classical Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open private U C prop Past Body terminal_step_support from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private matrix from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
open private partnerExitStep_support from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExit
open private bodySlotProjection bodySlotProjection_fixed coord_vacuumColumn vacIndex slotColumn_apply
  from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerExitPropagation
open private slotProjection slotProjection_fixed visitSlotSpace_mono
  fullWave fullWave_valid fullWave_gram from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private initial_past_level from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalBudget

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}

private abbrev Aug := (Body (x := x) (d := d) (D := D)).E

private def upperMap (v : Aug (x := x) (d := d) (D := D)) : Aug (x := x) (d := d) (D := D) :=
  v - terminalPart v

private theorem upperMap_apply (v : Aug (x := x) (d := d) (D := D))
    (i : PartnerBodyIndex d D) : upperMap v i = if i.1 = 0 ∨ boundary d i.1 then 0 else v i := by
  change v i - terminalPart v i = _
  rw [terminalPart_apply]
  split <;> simp

private theorem upperMap_norm (v : Aug (x := x) (d := d) (D := D)) : ‖upperMap v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  intro i
  rw [upperMap_apply]
  split <;> simp

/-- Projection retaining precisely the original off-terminal body levels. -/
def upperProjection : Op (Body (x := x) (d := d) (D := D)) :=
  LinearMap.mkContinuous
    { toFun := upperMap
      map_add' := fun v w => lp.ext (funext fun i => by
        change upperMap (v+w) i = upperMap v i + upperMap w i
        simp only [upperMap_apply]
        split <;> simp)
      map_smul' := fun a v => lp.ext (funext fun i => by
        change upperMap (a • v) i = a • upperMap v i
        simp only [upperMap_apply]
        split <;> simp) }
    1 (fun v => by simpa using upperMap_norm v)

private theorem upperProjection_apply_coord (v : Aug (x := x) (d := d) (D := D))
    (i : PartnerBodyIndex d D) :
    upperProjection v i = if i.1 = 0 ∨ boundary d i.1 then 0 else v i := upperMap_apply v i

private theorem upperProjection_past {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) : upperProjection v ∈ Past (H := H) := by
  intro i
  rw [upperProjection_apply_coord]
  split
  · exact Submodule.zero_mem _
  · exact hv i

private theorem upperProjection_zero_of_terminal {v : Aug (x := x) (d := d) (D := D)}
    (hv : OnTerminal v) : upperProjection v = 0 := by
  apply lp.ext
  funext i
  rw [upperProjection_apply_coord]
  split
  · rfl
  · rename_i hi
    exact hv i (Nat.pos_of_ne_zero (not_or.mp hi).1) (not_or.mp hi).2

variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

private abbrev W := U G A K E hmargin decay
private abbrev Z : Op (Body (x := x) (d := d) (D := D)) := bodySlotProjection x H d D (· ≠ 1)
private abbrev upperStep := upperProjection.comp (unitaryOp (W G A K E hmargin decay))

private theorem step_past {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) : W G A K E hmargin decay v ∈ Past (H := H) := by
  simpa using partnerExitStep_support x d D H G.spacing_pos (C G A K E hmargin decay)
    (prop G A K E hmargin decay) 1 hv

private theorem zero_past (hs : 0 < spacing s) {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) : Z (H := H) v ∈ Past (H := H) := by
  intro i
  change slotProjection x H d (· ≠ 1) (v i) ∈ _
  apply (slotProjection_fixed x H d _ _).mp
  have he := DFunLike.congr_fun (visitCoherentProjection_commute (visitSectors x)
    (fullWave (c := c) H d) (fullWave_valid H d hs) (fullWave_gram H d hs)
    (fun a => 1 ≤ a.2) (fun a => a.2 ≠ 1)) (v i)
  change slotProjection x H d (1 ≤ ·) (slotProjection x H d (· ≠ 1) (v i)) =
    slotProjection x H d (· ≠ 1) (slotProjection x H d (1 ≤ ·) (v i)) at he
  rw [he, (slotProjection_fixed x H d _ _).mpr (hv i)]

private theorem terminalPart_past {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) : terminalPart v ∈ Past (H := H) := by
  intro i
  rw [terminalPart_apply]
  split
  · exact hv i
  · exact Submodule.zero_mem _

private theorem terminalPart_supported (v : Aug (x := x) (d := d) (D := D)) :
    OnTerminal (terminalPart v) := fun _ hi hb => ite_eq_right (not_or_intro hi.ne' hb)

private theorem upper_step_from_upper {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) :
    upperStep G A K E hmargin decay v = upperStep G A K E hmargin decay (upperProjection v) := by
  change upperProjection (W G A K E hmargin decay v) =
    upperProjection (W G A K E hmargin decay (v - terminalPart v))
  have hz := upperProjection_zero_of_terminal
    (terminal_step_support G A K E hmargin decay (terminalPart_past hv) (terminalPart_supported v))
  rw [map_sub, map_sub, hz, sub_zero]

/-- Upper physical column with a nonempty emitted word at each pass up to
the current visit. Each intermediate body mask and slot projection is taken
on the installed augmented field. -/
def strictUpper (v : Aug (x := x) (d := d) (D := D)) : ℕ → Aug (x := x) (d := d) (D := D)
  | 0 => upperProjection v
  | n + 1 => (1 - Z (H := H)) (upperStep G A K E hmargin decay (strictUpper v n))

/-- First upper-column zero word, after the previous visits' strict words. -/
def firstUpperZero (v : Aug (x := x) (d := d) (D := D)) (n : ℕ) : Aug (x := x) (d := d) (D := D) :=
  Z (H := H) (upperStep G A K E hmargin decay (strictUpper G A K E hmargin decay v n))

private theorem strictUpper_past {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) (n : ℕ) : strictUpper G A K E hmargin decay v n ∈ Past (H := H) := by
  induction n with
  | zero => exact upperProjection_past hv
  | succ n ih =>
    have hm := upperProjection_past (step_past G A K E hmargin decay ih)
    exact Submodule.sub_mem _ hm (zero_past G.spacing_pos hm)

private theorem step_noZero_descent {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) (i : PartnerBodyIndex d D)
    (hb : ∀ j : PartnerBodyIndex d D, i.1 < j.1 → v j = 0) :
    ((1 - Z (H := H)) (upperStep G A K E hmargin decay v)) i = 0 := by
  let ev := lp.evalCLM ℂ (fun _ : PartnerBodyIndex d D => x.H.E) 2 i
  let L := ev.comp ((1 - Z (H := H)).comp (upperStep G A K E hmargin decay))
  let Y := walk (F := F) (x := x) (H := H) G A E decay
  let M := matrix G A K E hmargin decay (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)
  change L v = 0
  have hsum := L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top v)
  refine hsum.unique ((hasSum_zero : HasSum (fun _ : PartnerBodyIndex d D => (0 : x.H.E)) 0).congr_fun ?_)
  intro j
  by_cases hj : i.1 < j.1
  · rw [hb j hj, lp.single_zero, map_zero]
  let u : Aug (x := x) (d := d) (D := D) := lp.single 2 j (v j)
  change L u = 0
  have hp : v j ∈ visitSlotSpace x H d (· ≠ 0) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) (hv j)
  have hr : v j ∈ range (Y.slot.V PartnerWalk.vacuumWord) := by
    have hY : range (Y.slot.V PartnerWalk.vacuumWord) =
        (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) := visitSlotSpace_vacuum x H d G.spacing_pos
    rwa [hY]
  obtain ⟨z, hz⟩ := hr
  have hu : u = partnerSlotColumn Y (vacIndex d D j) z := by
    apply lp.ext
    funext l
    change lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j (v j) l =
      lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j (Y.slot.V PartnerWalk.vacuumWord z) l
    exact congrArg (fun w : x.H.E => lp.single (E := fun _ : PartnerBodyIndex d D => x.H.E) 2 j w l) hz.symm
  have hc : C G A K E hmargin decay u i =
      M.entry (partnerSlotAddress (vacIndex d D i)) (partnerSlotAddress (vacIndex d D j)) • v j := by
    rw [hu, ← hz]
    exact coord_vacuumColumn x H d G.spacing_pos _ _ D M i j (Nat.le_of_not_gt hj) z
  have hpass : W G A K E hmargin decay u i ∈ visitSlotSpace x H d (· ≠ 1) := by
    change visitFree d x (C G A K E hmargin decay u i) ∈ _
    rw [hc, map_smul]
    apply Submodule.smul_mem
    exact visitSlotSpace_mono x H d (fun n hn he => hn (by omega))
      (visitSlotSpace_shift x H d G.spacing_pos _ hp)
  change upperProjection (W G A K E hmargin decay u) i -
    slotProjection x H d (· ≠ 1) (upperProjection (W G A K E hmargin decay u) i) = 0
  apply sub_eq_zero.mpr
  symm
  apply (slotProjection_fixed x H d _ _).mpr
  rw [upperProjection_apply_coord]
  split
  · exact Submodule.zero_mem _
  · exact hpass

/-- Each surviving strict upper visit consumes at least one integer
level, also at the exact earlier partner-delivery crossing. -/
theorem strictUpper_descent {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) (m : ℕ)
    (hbase : ∀ i : PartnerBodyIndex d D, m < i.1 → v i = 0)
    (n : ℕ) (i : PartnerBodyIndex d D) (hi : m < i.1 + n) :
    strictUpper G A K E hmargin decay v n i = 0 := by
  induction n generalizing i with
  | zero =>
      change upperProjection v i = 0
      rw [upperProjection_apply_coord]
      split
      · rfl
      · exact hbase i (by omega)
  | succ n ih =>
      exact step_noZero_descent G A K E hmargin decay
        (strictUpper_past G A K E hmargin decay hv n) i (fun j hj => ih j (by omega))

private theorem upperProjection_evolve {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) (n : ℕ) :
    upperProjection ((W G A K E hmargin decay)^[n] v) =
      (upperStep G A K E hmargin decay)^[n] (upperProjection v) := by
  let V := W G A K E hmargin decay
  have hs (k : ℕ) : V^[k] v ∈ Past (H := H) := by
    induction k with
    | zero => exact hv
    | succ k ih => rw [Function.iterate_succ_apply']; exact step_past G A K E hmargin decay ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    change upperStep G A K E hmargin decay (V^[n] v) = _
    rw [upper_step_from_upper G A K E hmargin decay (hs n), ih]

private theorem upperStep_norm_le (v : Aug (x := x) (d := d) (D := D)) :
    ‖upperStep G A K E hmargin decay v‖ ≤ ‖v‖ :=
  (upperMap_norm _).trans_eq ((W G A K E hmargin decay).norm_map v)

private theorem firstZero_sum_bound (v : Aug (x := x) (d := d) (D := D)) (n : ℕ) :
    ‖(upperStep G A K E hmargin decay)^[n] (upperProjection v) -
      strictUpper G A K E hmargin decay v n‖ ≤
      ∑ j ∈ Finset.range n, ‖firstUpperZero G A K E hmargin decay v j‖ := by
  induction n with
  | zero =>
      change ‖upperProjection v - upperProjection v‖ ≤ _
      simp
  | succ n ih =>
      let L := upperStep G A K E hmargin decay
      let w := L^[n] (upperProjection v)
      let b := strictUpper G A K E hmargin decay v n
      rw [Function.iterate_succ_apply', Finset.sum_range_succ]
      change ‖L w - (L b - firstUpperZero G A K E hmargin decay v n)‖ ≤ _
      have he : L w - (L b - firstUpperZero G A K E hmargin decay v n) =
          L (w - b) + firstUpperZero G A K E hmargin decay v n := by
        rw [map_sub]
        abel
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add ((upperStep_norm_le G A K E hmargin decay _).trans ih) le_rfl)

/-- At the exact finite descent cutoff the unthinned upper residual
is bounded by the first-zero columns of the original augmented walk. -/
theorem cutoff_of_firstUpperZero {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ Past (H := H)) (m : ℕ)
    (hbase : ∀ i : PartnerBodyIndex d D, m < i.1 → v i = 0) :
    let V := W G A K E hmargin decay
    ‖V^[m+1] v - terminalPart (V^[m+1] v)‖ ≤
      ∑ j ∈ Finset.range (m+1), ‖firstUpperZero G A K E hmargin decay v j‖ := by
  have hz : strictUpper G A K E hmargin decay v (m+1) = 0 :=
    lp.ext (funext fun i => strictUpper_descent G A K E hmargin decay hv m hbase _ i (by omega))
  have h := firstZero_sum_bound G A K E hmargin decay v (m+1)
  rw [hz, sub_zero, ← upperProjection_evolve G A K E hmargin decay hv] at h
  exact h

/-- In particular, no extra support hypothesis is needed on the original
coherent initial span of the installed comparison. -/
theorem initial_cutoff_of_firstUpperZero (m : ℕ)
    {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let V := W G A K E hmargin decay
    ‖V^[m+1] v - terminalPart (V^[m+1] v)‖ ≤
      ∑ j ∈ Finset.range (m+1), ‖firstUpperZero G A K E hmargin decay v j‖ := by
  have hp := initial_past_level G A K E hmargin decay m hv
  exact cutoff_of_firstUpperZero G A K E hmargin decay hp.1 m (fun i hi => hp.2 i hi.ne')

/-- The complete squared first-zero loss suffices, with the literal
number of visits appearing as the Cauchy–Schwarz factor. -/
theorem initial_cutoff_sq_of_firstUpperZero (m : ℕ)
    {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) m) :
    let V := W G A K E hmargin decay
    ‖V^[m+1] v - terminalPart (V^[m+1] v)‖ ^ 2 ≤
      ((m+1 : ℕ) : ℝ) * ∑ j ∈ Finset.range (m+1),
        ‖firstUpperZero G A K E hmargin decay v j‖ ^ 2 := by
  let b (j : ℕ) := ‖firstUpperZero G A K E hmargin decay v j‖
  have h := initial_cutoff_of_firstUpperZero G A K E hmargin decay m hv
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range (m+1)) (fun _ => (1 : ℝ)) b

/-- A squared first-zero allowance at the descent cutoff and a single
terminal retention allowance give the finite outgoing residual. -/
theorem residual_of_firstUpperZero {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (m k : ℕ) {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) m)
    (hfirst : (∑ j ∈ Finset.range (m+1), ‖firstUpperZero G A K E hmargin decay v j‖ ^ 2) ≤
      ε^2 / ((m+1 : ℕ) : ℝ)) :
    let V := W G A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[m+1+k] v)‖ ≤ ε + ρ^k := by
  let V := W G A K E hmargin decay
  have hh := initial_cutoff_sq_of_firstUpperZero G A K E hmargin decay m hv.1
  change ‖V^[m+1] v - terminalPart (V^[m+1] v)‖ ^ 2 ≤ _ at hh
  have hmult : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  have hupper : ‖V^[m+1] v - terminalPart (V^[m+1] v)‖ ≤ ε :=
    (sq_le_sq₀ (norm_nonneg _) hε).mp (hh.trans ((mul_le_mul_of_nonneg_left hfirst
      (Nat.cast_nonneg _)).trans_eq (mul_div_cancel₀ _ hmult)))
  have hp := initial_past_level G A K E hmargin decay m hv.1
  exact (terminal_tail_after_cutoff G A K E hmargin decay hρ hret hp.1 (m+1) k).trans
    (add_le_add hupper (mul_le_of_le_one_right (pow_nonneg hρ _) hv.2))

end QG.Scalar.Microscopic.StationaryExterior
