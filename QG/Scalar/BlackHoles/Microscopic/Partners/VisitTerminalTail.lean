import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
import QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

/-! Quantitative survival of the exact terminal contact after the last
incident slot, with coherent arrivals at the terminal band. -/

noncomputable section

open Filter Set Matrix QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private unitaryOp_pow_apply from QG.Scalar.BlackHoles.Microscopic.Partners.VisitExit
open private terminal_vacuum_eq from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryEscape
open private finalWords boundary_pos from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private slotColumns_total visitContact_vacuum_coordinate from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain
open private visitSlotSpace_mono visitEmpty_adjoint_coord visitStep_empty_positive from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s} (G : StationaryContactData d) (D : Allocation d) (F : Barrier)

private abbrev bodySpace (d : Mesh s) := visitHilbert d x.H

private abbrev S (d : Mesh s) : Unitary x.H x.H := visitFree d x

private abbrev U : Unitary (bodySpace x d) (bodySpace x d) :=
  visitStep x H d G.spacing_pos (stationaryGates G D F)

private abbrev E : Iso x.H (bodySpace x d) := visitEmpty d x.H

private abbrev A := visitPhysicalSlot x H d G.spacing_pos

private def R : Op (bodySpace x d) := 1 - projector (E (d := d) x)

private theorem R_apply (v : (bodySpace x d).E) :
    R x v = liveResidual (E x) v := rfl

/-- A body state supported on the ground and the literal terminal band. -/
def terminalBodySupport (v : (bodySpace x d).E) : Prop :=
  ∀ i : VisitBodyIndex d, 0 < i.1 → ¬boundary d i.1 → v i = 0

/-- The exact retention amplitude on a terminal body axis. -/
def terminalRetention {m : ℕ} (hm : boundary d m) (j : Fin (dimension d m)) : ℝ :=
  Real.sqrt (1 - allTrigger F m (finalWords G hm j).val s)

theorem terminalRetention_sq_le {m : ℕ} (hm : boundary d m) (j : Fin (dimension d m))
    {L : ℝ} (hL : 0 < L)
    (hband : L ≤ (2/5) * IdleLaw.mass s m * IdleLaw.mass s (m / (terminalSize d / 2))) :
    (terminalRetention G F hm j) ^ 2 ≤ 2 * (terminalSize d / 2 : ℕ) / (16 * L ^ 2) := by
  have h := terminal_trigger F d m (finalWords G hm j).property G.spacing_pos hL hband
  unfold terminalRetention
  rw [Real.sq_sqrt (sub_nonneg.mpr h.1.2)]
  exact h.2

private theorem R_zero (v : (bodySpace x d).E) (j : Fin (dimension d 0)) :
    R x v ⟨0, j⟩ = 0 := by
  let j₀ : Fin (dimension d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  have hj : j = j₀ := by
    have h : j.val < 1 := j.isLt.trans_le (le_of_eq (visit_dimension_zero d))
    exact Fin.ext (by change j.val = 0; omega)
  rw [hj, R_apply]
  change v ⟨0, j₀⟩ - E x ((E x).toContinuousLinearMap.adjoint v) ⟨0, j₀⟩ = 0
  rw [visitEmpty_adjoint_coord]
  change v ⟨0, j₀⟩ - lp.single (E := fun _ : VisitBodyIndex d => x.H.E) 2 ⟨0, j₀⟩
    (v ⟨0, j₀⟩) ⟨0, j₀⟩ = 0
  rw [lp.single_apply_self, sub_self]

private theorem R_pos (v : (bodySpace x d).E) (i : VisitBodyIndex d) (hi : 0 < i.1) :
    R x v i = v i := by
  let j₀ : Fin (dimension d 0) := ⟨0, by simp [visit_dimension_zero]⟩
  change v i - lp.single (E := fun _ : VisitBodyIndex d => x.H.E) 2 ⟨0, j₀⟩
    ((E x).toContinuousLinearMap.adjoint v) i = v i
  rw [lp.single_apply_ne _ _ _ (fun he => (Nat.ne_of_gt hi) (congrArg Sigma.fst he)), sub_zero]

private theorem R_norm_le (v : (bodySpace x d).E) : ‖R x v‖ ≤ ‖v‖ := by
  apply lp.norm_mono (by norm_num)
  rintro ⟨m, j⟩
  cases m with
  | zero => rw [R_zero, norm_zero]; exact norm_nonneg _
  | succ m => rw [R_pos x v ⟨m + 1, j⟩ (Nat.succ_pos m)]

private theorem terminalContact_coordinate {m l : ℕ} (hm : 0 < m)
    (hl : boundary d l) (i : Fin (dimension d m)) (j : Fin (dimension d l))
    (w : (A x H G).rem.E) :
    (visitContact (stationaryGates G D F) (A x H G)
      (visitBody d x.H l j ((A x H G).V visitVacuumWord w))) ⟨m, i⟩ =
      if he : m = l then
        (stationaryVacuum (stationaryGates G D F) l (he ▸ i) j) •
          ((A x H G).V visitVacuumWord w)
      else 0 := by
  classical
  by_cases h : m = l
  · subst m
    rw [dite_eq_left rfl]
    exact visitContact_vacuum_coordinate x H d G.spacing_pos (stationaryGates G D F) l l i j le_rfl w
  · rw [dite_eq_right h]
    apply eqByTotal (slotColumns_total x H d G.spacing_pos)
    rintro ⟨ν, u⟩
    have he := visitContact_matrix (stationaryGates G D F) (A x H G)
      m l i j ν visitVacuumWord u w
    rw [visitBody_apply d x.H m i, lp.inner_single_left] at he
    rw [he, inner_zero_right]
    obtain ⟨word, hword⟩ := (stationaryGates G D F).last l hl
    have hc : (stationaryGates G D F).C (m, i.val, ν.val) (l, j.val, 0) = 0 := by
      by_contra hn
      rcases (hword j).2.2 _ hn with hstay | hexit
      · exact h (congrArg Prod.fst hstay)
      · exact (Nat.ne_of_gt hm) (congrArg Prod.fst hexit)
    rw [hc, zero_mul]

private theorem terminalStep_basis_positive {l : ℕ} (hl : boundary d l)
    (j : Fin (dimension d l)) {z : x.H.E} (hz : z ∈ visitSlotSpace x H d (1 ≤ ·))
    (i : VisitBodyIndex d) (hi : 0 < i.1) :
    U x H G D F (visitBody d x.H l j z) i =
      (terminalRetention G F hl j : ℂ) • S x d (visitBody d x.H l j z i) := by
  have hz' : z ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) :=
    visitSlotSpace_mono x H d (fun n hn => by omega) hz
  rw [← visitSlotSpace_vacuum x H d G.spacing_pos] at hz'
  obtain ⟨w, rfl⟩ := hz'
  rcases i with ⟨m, i⟩
  change 0 < m at hi
  change S x d (visitContact (stationaryGates G D F) (A x H G)
    (visitBody d x.H l j ((A x H G).V visitVacuumWord w)) ⟨m, i⟩) = _
  rw [terminalContact_coordinate x H G D F hi hl i j w, visitBody_apply]
  by_cases h : m = l
  · subst m
    rw [dite_eq_left rfl, terminal_vacuum_eq G D hl]
    by_cases hj : i = j
    · subst i
      rw [Matrix.diagonal_apply_eq, lp.single_apply_self, map_smul]
      rfl
    · have hne : (⟨l, i⟩ : VisitBodyIndex d) ≠ ⟨l, j⟩ := fun he =>
        hj (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      rw [Matrix.diagonal_apply_ne _ hj, lp.single_apply_ne _ _ _ hne, zero_smul, map_zero, smul_zero]
  · have hne : (⟨m, i⟩ : VisitBodyIndex d) ≠ ⟨l, j⟩ := fun he => h (congrArg Sigma.fst he)
    rw [dite_eq_right h, lp.single_apply_ne _ _ _ hne, map_zero, smul_zero]


private def terminalCoefficient (i : VisitBodyIndex d) : ℝ :=
  if hi : boundary d i.1 then terminalRetention G F hi i.2 else 0

private theorem terminalStep_positive_coordinate {v : (bodySpace x d).E}
    (hp : v ∈ visitBodySpace x H d (1 ≤ ·)) (ht : terminalBodySupport x v)
    (i : VisitBodyIndex d) (hi : 0 < i.1) :
    U x H G D F v i = (terminalCoefficient G F i : ℂ) • S x d (v i) := by
  let eval := lp.evalCLM ℂ (fun _ : VisitBodyIndex d => x.H.E) 2 i
  let T := eval.comp (unitaryOp (U x H G D F))
  let B := (terminalCoefficient G F i : ℂ) • (unitaryOp (S x d)).comp eval
  have hs := lp.hasSum_single ENNReal.ofNat_ne_top v
  have hT := T.hasSum hs
  have hB := B.hasSum hs
  change T v = B v
  refine hT.unique (hB.congr_fun ?_)
  intro j
  change U x H G D F (visitBody d x.H j.1 j.2 (v j)) i =
    (terminalCoefficient G F i : ℂ) • S x d (visitBody d x.H j.1 j.2 (v j) i)
  rcases j with ⟨l, j⟩
  by_cases hl : l = 0
  · subst l
    rw [visitBody_ground]
    change U x H G D F (E x (v ⟨0, j⟩)) i =
      (terminalCoefficient G F i : ℂ) • S x d (E x (v ⟨0, j⟩) i)
    rw [visitStep_empty_positive x H d G.spacing_pos (stationaryGates G D F) (hp ⟨0, j⟩)]
    have hE (z : x.H.E) : E x z i = 0 := by
      change (visitBody d x.H 0 _ z) i = 0
      rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => (Nat.ne_of_gt hi) (congrArg Sigma.fst h))]
    rw [hE, hE, map_zero, smul_zero]
  · by_cases hb : boundary d l
    · rw [terminalStep_basis_positive x H G D F hb j (hp ⟨l, j⟩) i hi]
      by_cases he : i = ⟨l, j⟩
      · subst i
        rw [terminalCoefficient, dite_eq_left hb]
      · rw [visitBody_apply, lp.single_apply_ne _ _ _ he, map_zero, smul_zero, smul_zero]
    · have hz := ht ⟨l, j⟩ (Nat.pos_of_ne_zero hl) hb
      rw [hz, map_zero, map_zero]
      change (0 : x.H.E) = _ • S x d 0
      rw [map_zero, smul_zero]

private theorem terminalStep_support {v : (bodySpace x d).E}
    (hp : v ∈ visitBodySpace x H d (1 ≤ ·)) (ht : terminalBodySupport x v) :
    terminalBodySupport x (U x H G D F v) := by
  intro i hi h
  rw [terminalStep_positive_coordinate x H G D F hp ht i hi,
    terminalCoefficient, dite_eq_right h, Complex.ofReal_zero, zero_smul]

private theorem terminalStep_past {v : (bodySpace x d).E}
    (hp : v ∈ visitBodySpace x H d (1 ≤ ·)) :
    U x H G D F v ∈ visitBodySpace x H d (1 ≤ ·) := by
  simpa only [min_eq_right (by decide : (0 : ℤ) ≤ 1), zero_add] using
    visitStep_support x H d G.spacing_pos (stationaryGates G D F) 1 hp

private theorem terminalRetention_nonneg {m : ℕ} (hm : boundary d m) (j : Fin (dimension d m)) :
    0 ≤ terminalRetention G F hm j := Real.sqrt_nonneg _

private theorem terminalStep_residual_norm {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    {v : (bodySpace x d).E} (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : terminalBodySupport x v) :
    ‖R x (U x H G D F v)‖ ≤ ρ * ‖R x v‖ := by
  have hr (i : VisitBodyIndex d) : 0 ≤ terminalCoefficient G F i ∧ terminalCoefficient G F i ≤ ρ := by
    unfold terminalCoefficient
    split
    · exact ⟨terminalRetention_nonneg G F _ _, hret _ _ _⟩
    · exact ⟨le_rfl, hρ⟩
  have hh : ‖R x (U x H G D F v)‖ ≤ ‖(ρ : ℂ) • R x v‖ := by
    apply lp.norm_mono (by norm_num)
    intro i
    by_cases hi : 0 < i.1
    · change ‖R x (U x H G D F v) i‖ ≤ ‖(ρ : ℂ) • R x v i‖
      rw [R_pos x _ i hi, R_pos x _ i hi, terminalStep_positive_coordinate x H G D F hp ht i hi,
        norm_smul, norm_smul, (S x d).norm_map, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg (hr i).1, Real.norm_of_nonneg hρ]
      exact mul_le_mul_of_nonneg_right (hr i).2 (norm_nonneg _)
    · rcases i with ⟨m, j⟩
      change ¬0 < m at hi
      have hm : m = 0 := Nat.eq_zero_of_not_pos hi
      subst m
      rw [R_zero, norm_zero]
      exact norm_nonneg _
  rwa [norm_smul, Complex.norm_real, Real.norm_of_nonneg hρ] at hh

/-- Every coherent state in the terminal body band and ground has the
same uniform reflection bound at each visit after the last incidence. -/
theorem terminalTail_residual {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    {v : (bodySpace x d).E} (hp : v ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : terminalBodySupport x v) (k : ℕ) :
    ‖liveResidual (E x) ((U x H G D F)^[k] v)‖ ≤ ρ ^ k * ‖liveResidual (E x) v‖ := by
  let V := U x H G D F
  have hps (n : ℕ) : V^[n] v ∈ visitBodySpace x H d (1 ≤ ·) := by
    induction n with
    | zero => exact hp
    | succ n ih => rw [Function.iterate_succ_apply']; exact terminalStep_past x H G D F ih
  have hts (n : ℕ) : terminalBodySupport x (V^[n] v) := by
    induction n with
    | zero => exact ht
    | succ n ih => rw [Function.iterate_succ_apply']; exact terminalStep_support x H G D F (hps n) ih
  simp only [← R_apply]
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', pow_succ']
      exact (terminalStep_residual_norm x H G D F hρ hret (hps k) (hts k)).trans
        ((mul_le_mul_of_nonneg_left ih hρ).trans_eq (mul_assoc _ _ _).symm)

private theorem terminalTail_ground {z : x.H.E} (hz : z ∈ visitSlotSpace x H d (1 ≤ ·)) (k : ℕ) :
    R x ((U x H G D F)^[k] (E x z)) = 0 := by
  rw [visitStep_empty_iterate x H d G.spacing_pos (stationaryGates G D F) hz k, R_apply]
  unfold liveResidual
  have he : (E (d := d) x).toContinuousLinearMap.adjoint.comp
      (E (d := d) x).toContinuousLinearMap = ContinuousLinearMap.id ℂ x.H.E :=
    (E (d := d) x).toContinuousLinearMap.isometry_iff_adjoint_comp_self.mp (E (d := d) x).isometry
  rw [show (E x).toContinuousLinearMap.adjoint
    (E x ((S x d)^[k] z)) = (S x d)^[k] z from DFunLike.congr_fun he _ , sub_self]

private theorem visit_iterate_norm (v : (bodySpace x d).E) (k : ℕ) :
    ‖(U x H G D F)^[k] v‖ = ‖v‖ := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', (U x H G D F).norm_map, ih]

/-- At the cutoff date, the exact state is the sum of an outgoing
empty-body term, an uncrossed remainder, and earlier terminal arrivals
evolved to the cutoff date. The uncrossed remainder can feed the later
terminal block and is paid once by its full physical norm. -/
theorem terminalTail_arrivals {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (cutoff extra : ℕ) {ground : x.H.E} (hg : ground ∈ visitSlotSpace x H d (1 ≤ ·))
    (upper : (bodySpace x d).E) (arrive : Fin (cutoff + 1) → (bodySpace x d).E)
    (hp : ∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : ∀ j, terminalBodySupport x (arrive j)) :
    ‖liveResidual (E x) ((U x H G D F)^[extra] (E x ground + upper +
      ∑ j, (U x H G D F)^[cutoff - j.val] (arrive j)))‖ ≤
      ‖upper‖ + ρ ^ extra * ∑ j, ‖arrive j‖ := by
  let V := U x H G D F
  let P := R x * unitaryOp V ^ extra
  have hP (v : (bodySpace x d).E) : P v = R x (V^[extra] v) := by
    rw [show P v = R x ((unitaryOp V ^ extra) v) from rfl, unitaryOp_pow_apply]
  change ‖R x (V^[extra] (E x ground + upper + ∑ j, V^[cutoff - j.val] (arrive j)))‖ ≤ _
  rw [← hP, map_add, map_add, map_sum, hP (E x ground), terminalTail_ground x H G D F hg,
    zero_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [hP]
    exact (R_norm_le x _).trans_eq (visit_iterate_norm x H G D F _ _)
  · rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [hP, ← Function.iterate_add_apply, R_apply]
    refine (terminalTail_residual x H G D F hρ.1 hret (hp j) (ht j) _).trans ?_
    rw [pow_add, ← R_apply]
    have hpow : ρ ^ (cutoff - j.val) ≤ 1 := pow_le_one₀ hρ.1 hρ.2
    have ha : ρ ^ (cutoff - j.val) * ‖R x (arrive j)‖ ≤ ‖arrive j‖ :=
      (mul_le_of_le_one_left (norm_nonneg _) hpow).trans (R_norm_le x _)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left ha (pow_nonneg hρ.1 _)


/-- The canonical fitted terminal words have a uniform lost probability
bounded by a constant divided by the logarithm of the total mass. The
constant uses an upper bound on the number of terminal pairs per log. -/
theorem terminalRetention_canonical_sq_le {K : ℝ} (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K)
    (ht : 1 ≤ Real.log s.2.1) {m : ℕ} (hm : boundary d m) (j : Fin (dimension d m)) :
    (terminalRetention G F hm j) ^ 2 ≤ ((25 / 2 : ℝ) * K ^ 3) / Real.log s.2.1 := by
  let t := Real.log s.2.1
  let n := terminalSize d / 2
  let q := m / n
  have ht₀ : 0 < t := zero_lt_one.trans_le ht
  have hA : 0 ≤ d.A := by linarith [d.allowed.2.2.2.2.2.2.2.1, Real.pi_pos]
  have hc : 1 ≤ d.C := d.allowed.2.2.2.2.2.2.1.le
  have hK₀ : 0 < K := lt_of_lt_of_le (by positivity) hK
  have hn : (n : ℝ) ≤ K * t := by
    have hn' : n = ⌈d.A * d.C ^ 2 * t / 2⌉₊ := by
      simp [n, t, terminalSize]
    rw [hn']
    refine (Nat.ceil_lt_add_one (show 0 ≤ d.A * d.C ^ 2 * t / 2 by positivity)).le.trans ?_
    calc
      d.A * d.C ^ 2 * t / 2 + 1 ≤ d.A * d.C ^ 2 * t / 2 + t := by gcongr
      _ = (1 + d.A * d.C ^ 2 / 2) * t := by ring
      _ ≤ K * t := mul_le_mul_of_nonneg_right hK ht₀.le
  have hn₀ : 0 < n := (G.terminal_fit m hm).1
  have hq₀ : 0 < q := (by decide : 0 < 60).trans_le (G.terminal_fit m hm).2.1
  have hmq : m ≤ 2 * n * q := by
    have he : q * n + m % n = m := by simpa only [q, Nat.mul_comm] using Nat.div_add_mod m n
    have hnq : n ≤ q * n := calc
      n = 1 * n := (Nat.one_mul n).symm
      _ ≤ q * n := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hq₀)
    have hrem := Nat.mod_lt m hn₀
    calc
      m = q * n + m % n := he.symm
      _ ≤ q * n + n := by omega
      _ ≤ q * n + q * n := Nat.add_le_add_left hnq _
      _ = 2 * n * q := by ring
  have hmin : (9/10 : ℝ) * t ≤ IdleLaw.mass s m := by
    have h := hm.1
    change (0.9 : ℝ) * d.C * Real.sqrt (t ^ 2) ≤ IdleLaw.mass s m at h
    rw [Real.sqrt_sq ht₀.le] at h
    have h' : (9/10 : ℝ) * d.C * t ≤ IdleLaw.mass s m := by
      convert h using 1; ring
    calc
      (9/10 : ℝ) * t = (9/10 : ℝ) * 1 * t := by ring
      _ ≤ (9/10 : ℝ) * d.C * t := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hc (by norm_num)) ht₀.le
      _ ≤ _ := h'
  have hq : (9/10 : ℝ) / (2*K) ≤ IdleLaw.mass s q := by
    have hmass : IdleLaw.mass s m ≤ 2 * (n : ℝ) * IdleLaw.mass s q := by
      have hcast : (m : ℝ) ≤ 2 * (n : ℝ) * (q : ℝ) := by exact_mod_cast hmq
      unfold IdleLaw.mass
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hcast G.spacing_pos.le
    have hqnonneg : 0 ≤ IdleLaw.mass s q := mul_nonneg (Nat.cast_nonneg _) G.spacing_pos.le
    have hh : (9/10 : ℝ) * t ≤ (2*K * IdleLaw.mass s q) * t := calc
      _ ≤ IdleLaw.mass s m := hmin
      _ ≤ 2 * (n : ℝ) * IdleLaw.mass s q := hmass
      _ ≤ 2 * (K*t) * IdleLaw.mass s q := by gcongr
      _ = _ := by ring
    apply (div_le_iff₀ (by positivity : 0 < 2*K)).mpr
    calc
      (9/10 : ℝ) ≤ (2*K) * IdleLaw.mass s q := le_of_mul_le_mul_right hh ht₀
      _ = IdleLaw.mass s q * (2*K) := mul_comm _ _
  let L := t / (10 * K)
  have hL : 0 < L := div_pos ht₀ (by positivity)
  have hl : L ≤ (2/5 : ℝ) * IdleLaw.mass s m * IdleLaw.mass s q := calc
    L = (1/10 : ℝ) * (t/K) := by dsimp [L]; ring
    _ ≤ (81/500 : ℝ) * (t/K) :=
      mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg ht₀.le hK₀.le)
    _ = (2/5 : ℝ) * ((9/10 : ℝ) * t) * ((9/10 : ℝ) / (2*K)) := by ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hmin (by norm_num)) hq (by positivity)
      (mul_nonneg (by norm_num) (mul_nonneg (Nat.cast_nonneg _) G.spacing_pos.le))
  calc
    _ ≤ 2 * (n : ℝ) / (16 * L ^ 2) := terminalRetention_sq_le G F hm j hL hl
    _ ≤ 2 * (K * t) / (16 * L ^ 2) := by gcongr
    _ = _ := by
      dsimp [L]
      change 2 * (K * t) / (16 * (t / (10*K)) ^ 2) = (25/2 * K ^ 3) / t
      field_simp [hK₀.ne', ht₀.ne']; ring

private theorem terminal_power_rapid {M ρ p q : ℝ} {k : ℕ}
    (hM : 0 < M) (hρ : 0 ≤ ρ) (hpq : 0 ≤ p+q)
    (hk : Real.log M ≤ (k : ℝ)) (hsmall : ρ ≤ Real.exp (-(p+q))) :
    ρ ^ k * M ^ p ≤ M ^ (-q) := by
  have hp : ρ ^ k ≤ M ^ (-(p+q)) := calc
    _ ≤ Real.exp (-(p+q)) ^ k := pow_le_pow_left₀ hρ hsmall _
    _ = Real.exp (-(p+q) * k) := by rw [mul_comm (-(p+q)) (k : ℝ), Real.exp_nat_mul]
    _ ≤ Real.exp (Real.log M * -(p+q)) := by
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonpos_left hk (neg_nonpos.mpr hpq)]
    _ = _ := (Real.rpow_def_of_pos hM _).symm
  calc
    _ ≤ M ^ (-(p+q)) * M ^ p := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = M ^ (-(p+q) + p) := (Real.rpow_add hM _ _).symm
    _ = _ := by congr 1; ring

/-- A polynomial ceiling on the total arrival norm, an upper remainder
of norm at most `ε`, and at least log-many extra visits give the stated
rapid residual. The explicit large-mass condition depends on the
desired inverse power and the polynomial ceiling exponent. -/
theorem terminalTail_arrivals_rapid {K p q ε : ℝ}
    (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K) (ht : 1 ≤ Real.log s.2.1) (hpq : 0 ≤ p + q)
    (hlarge : (25/2 : ℝ) * K ^ 3 ≤ Real.log s.2.1 * Real.exp (-2*(p+q)))
    (cutoff extra : ℕ) (hextra : Real.log s.2.1 ≤ (extra : ℝ))
    {ground : x.H.E} (hg : ground ∈ visitSlotSpace x H d (1 ≤ ·))
    (upper : (bodySpace x d).E) (hu : ‖upper‖ ≤ ε)
    (arrive : Fin (cutoff + 1) → (bodySpace x d).E)
    (hp : ∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·))
    (hterm : ∀ j, terminalBodySupport x (arrive j))
    (hbudget : ∑ j, ‖arrive j‖ ≤ s.2.1 ^ p) :
    ‖liveResidual (E x) ((U x H G D F)^[extra] (E x ground + upper +
      ∑ j, (U x H G D F)^[cutoff - j.val] (arrive j)))‖ ≤ ε + s.2.1 ^ (-q) := by
  let a := (25/2 : ℝ) * K ^ 3 / Real.log s.2.1
  let ρ := Real.sqrt a
  have ht₀ : 0 < Real.log s.2.1 := zero_lt_one.trans_le ht
  have hsmall : ρ ≤ Real.exp (-(p+q)) := by
    apply (Real.sqrt_le_iff).mpr ⟨by positivity, ?_⟩
    rw [pow_two, ← Real.exp_add, show -(p+q) + -(p+q) = -2*(p+q) by ring]
    exact (div_le_iff₀ ht₀).mpr (by simpa only [mul_comm] using hlarge)
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨Real.sqrt_nonneg _, hsmall.trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hpq))⟩
  have hret (m : ℕ) (hm : boundary d m) (j : Fin (dimension d m)) :
      terminalRetention G F hm j ≤ ρ := by
    have hsq := terminalRetention_canonical_sq_le G F hK ht hm j
    exact Real.le_sqrt_of_sq_le hsq
  refine (terminalTail_arrivals x H G D F hρ hret cutoff extra hg upper arrive hp hterm).trans
    (add_le_add hu ?_)
  exact (mul_le_mul_of_nonneg_left hbudget (pow_nonneg hρ.1 _)).trans
    (terminal_power_rapid G.total_pos hρ.1 hpq hextra hsmall)

/-- A bound by `B` on each first-arrival component gives the polynomial
ceiling `(cutoff + 1) * B` in the rapid residual estimate. -/
theorem terminalTail_arrivals_rapid_counted {K p q ε B : ℝ}
    (hK : 1 + d.A * d.C ^ 2 / 2 ≤ K) (ht : 1 ≤ Real.log s.2.1) (hpq : 0 ≤ p + q)
    (hlarge : (25/2 : ℝ) * K ^ 3 ≤ Real.log s.2.1 * Real.exp (-2*(p+q)))
    (cutoff extra : ℕ) (hextra : Real.log s.2.1 ≤ (extra : ℝ))
    {ground : x.H.E} (hg : ground ∈ visitSlotSpace x H d (1 ≤ ·))
    (upper : (bodySpace x d).E) (hu : ‖upper‖ ≤ ε)
    (arrive : Fin (cutoff + 1) → (bodySpace x d).E)
    (hp : ∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·))
    (hterm : ∀ j, terminalBodySupport x (arrive j))
    (hB : ∀ j, ‖arrive j‖ ≤ B) (hbudget : (cutoff + 1 : ℕ) * B ≤ s.2.1 ^ p) :
    ‖liveResidual (E x) ((U x H G D F)^[extra] (E x ground + upper +
      ∑ j, (U x H G D F)^[cutoff - j.val] (arrive j)))‖ ≤ ε + s.2.1 ^ (-q) := by
  apply terminalTail_arrivals_rapid x H G D F hK ht hpq hlarge cutoff extra hextra hg upper hu
    arrive hp hterm
  calc
    _ ≤ ∑ _j : Fin (cutoff + 1), B := Finset.sum_le_sum (fun j _ => hB j)
    _ = (cutoff + 1 : ℕ) * B := by simp
    _ ≤ _ := hbudget

/-- Further external input during the extra visits is paid by the sum
of its physical norms. Feed from the uncrossed state already present
at the cutoff is included in the single `upper` term. -/
theorem terminalTail_arrivals_with_feed {ρ : ℝ} (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (cutoff extra : ℕ) {ground : x.H.E} (hg : ground ∈ visitSlotSpace x H d (1 ≤ ·))
    (upper : (bodySpace x d).E) (arrive : Fin (cutoff + 1) → (bodySpace x d).E)
    (hp : ∀ j, arrive j ∈ visitBodySpace x H d (1 ≤ ·))
    (ht : ∀ j, terminalBodySupport x (arrive j))
    (feed : Fin (extra + 1) → (bodySpace x d).E) :
    ‖liveResidual (E x) ((U x H G D F)^[extra] (E x ground + upper +
      ∑ j, (U x H G D F)^[cutoff - j.val] (arrive j)) +
      ∑ j, (U x H G D F)^[extra - j.val] (feed j))‖ ≤
      ‖upper‖ + ρ ^ extra * (∑ j, ‖arrive j‖) + ∑ j, ‖feed j‖ := by
  rw [← R_apply, map_add, map_sum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [R_apply]
    exact terminalTail_arrivals x H G D F hρ hret cutoff extra hg upper arrive hp ht
  · refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun j _ => ?_))
    exact (R_norm_le x _).trans_eq (visit_iterate_norm x H G D F _ _)

end QG.Scalar.Microscopic
