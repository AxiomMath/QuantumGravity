import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstArrival
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryOpeningEntry
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! The installed upper compression at the integer-level cutoff splits
over the physical first-zero port records. -/

noncomputable section

open Filter Set ContinuousLinearMap QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH
open QG.ScalarModel.BH.IdleLaw QG.Recognition
open scoped Classical InnerProductSpace ENNReal Topology

namespace QG.Scalar.Microscopic.StationaryUpperResidence

open private slotProjection slotProjection_fixed slotProjection_inner bodyProjection bodyProjection_inner
  visitSlotSpace_mono visitBodySpace_fixed fullWave fullWave_valid fullWave_gram SlotMode from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPastFock
open private centeredWave centeredWave_valid centeredWave_inverse from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPortModes
open private visitStep_vacuum_coordinate slotColumns_total vacuumCharge levelMatrix levelMatrix_same from QG.Scalar.BlackHoles.Microscopic.Partners.VisitPhysicalDrain

variable {s : IdleLaw.Setting} {c : Constants} (x : Realized c) (H : Harmonics)
  {d : Mesh s}

private abbrev Body := visitHilbert d x.H
private abbrev Past := visitBodySpace x H d (1 ≤ ·)

private instance slotSpaceComplete (p : ℤ → Prop) : CompleteSpace (visitSlotSpace x H d p) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

/-- The exact Fock vacuum test on the physical visit at slot (t),
amplified over the original body coordinates. -/
def zeroSlot (t : ℤ) : Op (Body (d := d) x) := bodyProjection x H d (· ≠ t)

private theorem zeroSlot_inner (t : ℤ) (v w : (Body (d := d) x).E) :
    ⟪zeroSlot x H t v, w⟫_ℂ = ⟪v, zeroSlot x H t w⟫_ℂ :=
  bodyProjection_inner x H d _ v w

private theorem zeroSlot_idem (t : ℤ) (v : (Body (d := d) x).E) :
    zeroSlot x H t (zeroSlot x H t v) = zeroSlot x H t v := by
  apply lp.ext
  funext i
  change slotProjection x H d (· ≠ t) (slotProjection x H d (· ≠ t) (v i)) =
    slotProjection x H d (· ≠ t) (v i)
  exact (slotProjection_fixed x H d _ _).mpr
    ((visitSlotSpace x H d (· ≠ t)).starProjection_apply_mem _)

private theorem bodyProjection_commute (hs : 0 < spacing s) (p q : ℤ → Prop)
    (v : (Body (d := d) x).E) :
    bodyProjection x H d p (bodyProjection x H d q v) =
      bodyProjection x H d q (bodyProjection x H d p v) := by
  apply lp.ext
  funext i
  exact DFunLike.congr_fun (visitCoherentProjection_commute (visitSectors x)
    (fullWave (c := c) H d) (fullWave_valid H d hs) (fullWave_gram H d hs)
    (fun a => p a.2) (fun a => q a.2)) (v i)

private theorem zeroSlot_past (hs : 0 < spacing s) (t : ℤ) {v : (Body (d := d) x).E}
    (hv : v ∈ Past x H) : zeroSlot x H t v ∈ Past x H := by
  apply (visitBodySpace_fixed x H d _ _).mp
  change bodyProjection x H d (1 ≤ ·) (bodyProjection x H d (· ≠ t) v) =
    bodyProjection x H d (· ≠ t) v
  rw [bodyProjection_commute x H hs, (visitBodySpace_fixed x H d _ _).mpr hv]

private theorem free_inverse_mem (hs : 0 < spacing s) (t : ℤ) {v : x.H.E}
    (hv : v ∈ visitSlotSpace x H d (· ≠ t + 1)) :
    (visitFree d x).symm v ∈ visitSlotSpace x H d (· ≠ t) := by
  let Z := visitSlotSpace x H d (· ≠ t)
  have hspan : Submodule.span ℂ {v | ∃ f, Amplitude f ∧
      (∀ i : SlotMode, ¬(i.2 ≠ t + 1) → pairAmp (fullWave (c := c) H d i) f = 0) ∧
      v = (visitSectors x).expVec f} ≤ Z.comap (visitFree d x).symm.toLinearEquiv.toLinearMap := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, hf, hcut, rfl⟩
    let u := centeredWave (s := s) c (-period d) f
    have hu : Amplitude u := centeredWave_valid c _ hf
    have hfu : visitFreeAmplitude (c := c) d u = f := centeredWave_inverse c _ f
    have he : (visitFree d x).symm ((visitSectors x).expVec f) = (visitSectors x).expVec u := by
      apply (visitFree d x).injective
      rw [(visitFree d x).apply_symm_apply, visitSectors_expVec x f hf, visitSectors_expVec x u hu,
        visitFree_expVec d x u hu]
      exact congrArg x.F.expVec hfu.symm
    change (visitFree d x).symm ((visitSectors x).expVec f) ∈ Z
    rw [he]
    apply Submodule.le_topologicalClosure _
    apply Submodule.subset_span
    refine ⟨u, hu, fun i hi => ?_, rfl⟩
    have h := visitFreeAmplitude_pair (c := c) d hs H i.1.val i.2 u
    rw [hfu] at h
    exact h.symm.trans (hcut (i.1, i.2 + 1) (by simp only [not_ne_iff] at hi ⊢; rw [hi]))
  exact closure_minimal hspan ((Submodule.isClosed_topologicalClosure _).preimage
    (visitFree d x).symm.continuous) hv

private theorem free_zeroSlot (hs : 0 < spacing s) (t : ℤ) (v : x.H.E) :
    slotProjection x H d (· ≠ t + 1) (visitFree d x v) =
      visitFree d x (slotProjection x H d (· ≠ t) v) := by
  let S := visitSlotSpace x H d (· ≠ t)
  let T := visitSlotSpace x H d (· ≠ t + 1)
  let U := visitFree d x
  have h₁ : U (slotProjection x H d (· ≠ t) v) ∈ T :=
    visitSlotSpace_mono x H d (fun n hn he => hn (by rw [he]; omega))
      (visitSlotSpace_shift x H d hs _ (S.starProjection_apply_mem v))
  change T.starProjection (U v) = U (S.starProjection v)
  apply T.eq_starProjection_of_mem_orthogonal h₁
  apply (T.mem_orthogonal _).mpr
  intro w hw
  have h₂ : U.symm w ∈ S := free_inverse_mem x H hs t hw
  have ho := (S.mem_orthogonal _).mp (S.sub_starProjection_mem_orthogonal v) _ h₂
  change ⟪w, U v - U (S.starProjection v)⟫_ℂ = 0
  rw [← map_sub, ← U.apply_symm_apply w, U.inner_map_map]
  exact ho

section Walk

variable (G : StationaryContactData d) (A : Allocation d)
  (F : Barrier) (B : ExteriorFallbackMargins d)

private abbrev gates := stationaryGatesWithExterior (F := F) G A B
private abbrev U := visitStep x H d G.spacing_pos (gates G A F B)
private abbrev Q := 1 - StationaryFirstArrival.terminalProjection (d := d) x H

/-- One installed visit followed by the exact upper-body cut. -/
def upperStep : Op (Body (d := d) x) := (Q x H).comp (unitaryOp (U x H G A F B))

private theorem step_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) :
    U x H G A F B v ∈ Past x H := by
  simpa only [min_eq_right (by decide : (0 : ℤ) ≤ 1), zero_add] using
    visitStep_support x H d G.spacing_pos (gates G A F B) 1 hv

private theorem q_coordinate {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (i : VisitBodyIndex d) :
    Q x H v i = if i.1 = 0 ∨ boundary d i.1 then 0 else v i := by
  change v i - StationaryFirstArrival.terminalProjection x H v i = _
  rw [StationaryFirstArrival.terminalProjection_coordinate x H v hv]
  split <;> simp

private theorem q_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) : Q x H v ∈ Past x H :=
  (Past x H).sub_mem hv (StationaryFirstArrival.terminalProjection_support x H v).1

private theorem upperStep_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) :
    upperStep x H G A F B v ∈ Past x H := q_past x H (step_past x H G A F B hv)

private theorem q_zeroSlot (hs : 0 < spacing s) (t : ℤ)
    {v : (Body (d := d) x).E} (hv : v ∈ Past x H) :
    zeroSlot x H t (Q x H v) = Q x H (zeroSlot x H t v) := by
  apply lp.ext
  funext i
  change slotProjection x H d (· ≠ t) (Q x H v i) = Q x H (zeroSlot x H t v) i
  rw [q_coordinate x H hv, q_coordinate x H (zeroSlot_past x H hs t hv)]
  split
  · exact map_zero _
  · rfl

private theorem upperStep_zeroSlot (t : ℤ) (ht : t ≠ 0)
    {v : (Body (d := d) x).E} (hv : v ∈ Past x H) :
    zeroSlot x H (t + 1) (upperStep x H G A F B v) =
      upperStep x H G A F B (zeroSlot x H t v) := by
  have hU : zeroSlot x H (t + 1) (U x H G A F B v) =
      U x H G A F B (zeroSlot x H t v) := by
    let C := visitContact (gates G A F B) (visitPhysicalSlot x H d G.spacing_pos)
    have hC : zeroSlot x H t (C v) = C (zeroSlot x H t v) :=
      visitContact_slotProjection x H d G.spacing_pos (gates G A F B) (· ≠ t)
        (Ne.symm ht) v
    apply lp.ext
    funext i
    change slotProjection x H d (· ≠ t + 1) (visitFree d x (C v i)) =
      visitFree d x (C (zeroSlot x H t v) i)
    rw [free_zeroSlot x H G.spacing_pos t]
    exact congrArg (fun w : (Body (d := d) x).E => visitFree d x (w i)) hC
  change zeroSlot x H (t + 1) (Q x H (U x H G A F B v)) =
    Q x H (U x H G A F B (zeroSlot x H t v))
  rw [q_zeroSlot x H G.spacing_pos _ (step_past x H G A F B hv), hU]

private theorem upperStep_norm_le (v : (Body (d := d) x).E) :
    ‖upperStep x H G A F B v‖ ≤ ‖v‖ := by
  let T := StationaryFirstArrival.terminalSpace x H d
  let u := U x H G A F B v
  change ‖u - T.starProjection u‖ ≤ ‖v‖
  rw [← (U x H G A F B).norm_map v]
  have h := (T.mem_orthogonal _).mp (T.sub_starProjection_mem_orthogonal u) _
    (T.starProjection_apply_mem u)
  have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
  have hu : T.starProjection u + (u - T.starProjection u) = u := by abel
  rw [hu] at he
  nlinarith [norm_nonneg (u - T.starProjection u), norm_nonneg u]

/-- The still-active column after each visit is restricted to the
nonzero word in the new outgoing slot. -/
def noZero (v : (Body (d := d) x).E) : ℕ → (Body (d := d) x).E
  | 0 => v
  | n + 1 =>
    let a := upperStep x H G A F B (noZero v n)
    a - zeroSlot x H 1 a

/-- The actual first-zero column in visit (n+1), with its upper-body
projection already applied. -/
def firstZero (v : (Body (d := d) x).E) (n : ℕ) : (Body (d := d) x).E :=
  zeroSlot x H 1 (upperStep x H G A F B (noZero x H G A F B v n))

private theorem noZero_succ (v : (Body (d := d) x).E) (n : ℕ) :
    noZero x H G A F B v (n + 1) =
      upperStep x H G A F B (noZero x H G A F B v n) - firstZero x H G A F B v n := rfl

private theorem noZero_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ) :
    noZero x H G A F B v n ∈ Past x H := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [noZero_succ]
    have hp := upperStep_past x H G A F B ih
    exact (Past x H).sub_mem hp (zeroSlot_past x H G.spacing_pos 1 hp)

private theorem firstZero_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ) :
    firstZero x H G A F B v n ∈ Past x H :=
  zeroSlot_past x H G.spacing_pos 1 (upperStep_past x H G A F B (noZero_past x H G A F B hv n))

private theorem noZero_record {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ)
    (t : ℤ) (ht₀ : 1 ≤ t) (ht₁ : t ≤ n) :
    zeroSlot x H t (noZero x H G A F B v n) = 0 := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    rw [noZero_succ, map_sub, firstZero]
    by_cases h : t = 1
    · subst t
      rw [zeroSlot_idem, sub_self]
    · let w := noZero x H G A F B v n
      have hprev : zeroSlot x H (t - 1) w = 0 := ih _ (by omega) (by omega)
      have hcur : zeroSlot x H t (upperStep x H G A F B w) = 0 := by
        have he := upperStep_zeroSlot x H G A F B (t - 1) (by omega) (noZero_past x H G A F B hv n)
        rw [sub_add_cancel, hprev, map_zero] at he
        exact he
      change zeroSlot x H t (upperStep x H G A F B w) -
        zeroSlot x H t (zeroSlot x H 1 (upperStep x H G A F B w)) = 0
      have hc : zeroSlot x H t (zeroSlot x H 1 (upperStep x H G A F B w)) =
          zeroSlot x H 1 (zeroSlot x H t (upperStep x H G A F B w)) :=
        bodyProjection_commute x H G.spacing_pos _ _ _
      rw [hc, hcur, map_zero, sub_zero]

private theorem step_noZero_descent {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (i : VisitBodyIndex d) (hb : ∀ j : VisitBodyIndex d, i.1 < j.1 → v j = 0) :
    (upperStep x H G A F B v - zeroSlot x H 1 (upperStep x H G A F B v)) i = 0 := by
  let ev := lp.evalCLM ℂ (fun _ : VisitBodyIndex d => x.H.E) 2 i
  let L := ev.comp ((1 - zeroSlot x H 1).comp (upperStep x H G A F B))
  change L v = 0
  have hs := L.hasSum (lp.hasSum_single ENNReal.ofNat_ne_top v)
  have hz (j : VisitBodyIndex d) :
      L (visitBody d x.H j.1 j.2 (v j)) = 0 := by
    by_cases hj : i.1 < j.1
    · rw [hb j hj, map_zero, map_zero]
    · let a := visitBody d x.H j.1 j.2 (v j)
      have hp : a ∈ Past x H := by
        intro k
        change (visitBody d x.H j.1 j.2 (v j)) k ∈ visitSlotSpace x H d (1 ≤ ·)
        rw [visitBody_apply]
        by_cases hk : k = j
        · subst k
          rw [lp.single_apply_self]
          exact hv j
        · rw [lp.single_apply_ne _ _ _ hk]
          exact Submodule.zero_mem _
      let w := U x H G A F B a
      have hw : w ∈ Past x H := step_past x H G A F B hp
      have he : w i ∈ visitSlotSpace x H d (· ≠ 1) := by
        have hjpast : v j ∈ visitSlotSpace x H d (· ≠ 0) :=
          visitSlotSpace_mono x H d (fun n hn => by omega) (hv j)
        have hf : visitFree d x (v j) ∈ visitSlotSpace x H d (· ≠ 1) :=
          visitSlotSpace_mono x H d (fun n hn he => hn (by omega))
            (visitSlotSpace_shift x H d G.spacing_pos _ hjpast)
        rcases i with ⟨m, ii⟩
        rcases j with ⟨l, jj⟩
        change m < l → False at hj
        change (U x H G A F B (visitBody d x.H l jj (v ⟨l, jj⟩))) ⟨m, ii⟩ ∈ _
        rw [visitStep_vacuum_coordinate x H d G.spacing_pos (gates G A F B) m l ii jj
          (Nat.le_of_not_gt hj) hjpast]
        exact Submodule.smul_mem _ _ hf
      change Q x H w i - slotProjection x H d (· ≠ 1) (Q x H w i) = 0
      apply sub_eq_zero.mpr
      symm
      apply (slotProjection_fixed x H d _ _).mpr
      rw [q_coordinate x H hw]
      split
      · exact Submodule.zero_mem _
      · exact he
  have hsz : HasSum (fun j : VisitBodyIndex d => L (lp.single 2 j (v j))) (0 : x.H.E) := by
    refine (hasSum_zero : HasSum (fun _ : VisitBodyIndex d => (0 : x.H.E)) 0).congr_fun ?_
    intro j
    exact hz j
  exact hs.unique hsz

/-- A surviving nonzero prefix consumes at least one integer level in
each visit. -/
theorem noZero_descent {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (initial : ℕ) (hb : ∀ i : VisitBodyIndex d, initial < i.1 → v i = 0)
    (n : ℕ) (i : VisitBodyIndex d) (hi : initial < i.1 + n) :
    noZero x H G A F B v n i = 0 := by
  induction n generalizing i with
  | zero => exact hb i (by omega)
  | succ n ih =>
    rw [noZero_succ, firstZero]
    exact step_noZero_descent x H G A F B (noZero_past x H G A F B hv n) i
      (fun j hj => ih j (by omega))

theorem noZero_cutoff {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (initial : ℕ) (hb : ∀ i : VisitBodyIndex d, initial < i.1 → v i = 0) :
    noZero x H G A F B v (initial + 1) = 0 := by
  apply lp.ext
  funext i
  exact noZero_descent x H G A F B hv initial hb _ i (by omega)

private theorem iterate_past {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ) :
    (upperStep x H G A F B)^[n] v ∈ Past x H := by
  induction n with
  | zero => exact hv
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact upperStep_past x H G A F B ih

private theorem iterate_zeroSlot (t : ℤ) (ht : 1 ≤ t)
    {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ) :
    zeroSlot x H (t + n) ((upperStep x H G A F B)^[n] v) =
      (upperStep x H G A F B)^[n] (zeroSlot x H t v) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      show t + ((n + 1 : ℕ) : ℤ) = (t + n) + 1 by push_cast; ring,
      upperStep_zeroSlot x H G A F B _ (by omega) (iterate_past x H G A F B hv n), ih]

private theorem firstZero_hasZero (v : (Body (d := d) x).E) (n : ℕ) :
    zeroSlot x H 1 (firstZero x H G A F B v n) = firstZero x H G A F B v n :=
  zeroSlot_idem x H _ _

private theorem firstZero_older_nonzero {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (n : ℕ) (t : ℤ) (ht₀ : 2 ≤ t) (ht₁ : t ≤ (n : ℤ) + 1) :
    zeroSlot x H t (firstZero x H G A F B v n) = 0 := by
  let w := noZero x H G A F B v n
  let K := upperStep x H G A F B
  have he := upperStep_zeroSlot x H G A F B (t - 1) (by omega) (noZero_past x H G A F B hv n)
  rw [sub_add_cancel, noZero_record x H G A F B hv n (t - 1) (by omega) (by omega), map_zero] at he
  change zeroSlot x H t (zeroSlot x H 1 (K w)) = 0
  have hc : zeroSlot x H t (zeroSlot x H 1 (K w)) = zeroSlot x H 1 (zeroSlot x H t (K w)) :=
    bodyProjection_commute x H G.spacing_pos _ _ _
  rw [hc, he, map_zero]

/-- Before the cutoff the compressed column is the no-zero prefix plus
the coherently propagated contributions from each first-zero date. -/
theorem expand (v : (Body (d := d) x).E) (N : ℕ) :
    (upperStep x H G A F B)^[N] v = noZero x H G A F B v N +
      ∑ j ∈ Finset.range N, (upperStep x H G A F B)^[N - 1 - j] (firstZero x H G A F B v j) := by
  let K := upperStep x H G A F B
  let b := noZero x H G A F B v
  let f := firstZero x H G A F B v
  change K^[N] v = b N + ∑ j ∈ Finset.range N, K^[N - 1 - j] (f j)
  induction N with
  | zero => simp [b, noZero]
  | succ N ih =>
    rw [Function.iterate_succ_apply', ih, map_add, map_sum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, Function.iterate_zero_apply]
    have hs : (∑ j ∈ Finset.range N, K (K^[N - 1 - j] (f j))) =
        ∑ j ∈ Finset.range N, K^[N - j] (f j) := by
      apply Finset.sum_congr rfl
      intro j hj
      have hj' := Finset.mem_range.mp hj
      rw [show N - j = (N - 1 - j) + 1 by omega, Function.iterate_succ_apply']
    rw [hs]
    have hb : K (b N) = b (N + 1) + f N := by
      change _ = noZero x H G A F B v (N + 1) + _
      rw [noZero_succ, sub_add_cancel]
    rw [hb]
    abel

private theorem evolved_firstZero_orthogonal {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    {j k N : ℕ} (hjk : j < k) (hkN : k < N) :
    ⟪(upperStep x H G A F B)^[N - 1 - j] (firstZero x H G A F B v j),
      (upperStep x H G A F B)^[N - 1 - k] (firstZero x H G A F B v k)⟫_ℂ = 0 := by
  let K := upperStep x H G A F B
  let f := firstZero x H G A F B v
  let t : ℤ := (N : ℤ) - j
  have hj : zeroSlot x H t (K^[N - 1 - j] (f j)) = K^[N - 1 - j] (f j) := by
    have h := iterate_zeroSlot x H G A F B 1 le_rfl (firstZero_past x H G A F B hv j) (N - 1 - j)
    rw [show (1 : ℤ) + ((N - 1 - j : ℕ) : ℤ) = t by dsimp [t]; omega, firstZero_hasZero] at h
    exact h
  have hk : zeroSlot x H t (K^[N - 1 - k] (f k)) = 0 := by
    have h := iterate_zeroSlot x H G A F B ((k : ℤ) + 1 - j) (by omega)
      (firstZero_past x H G A F B hv k) (N - 1 - k)
    rw [show (k : ℤ) + 1 - j + ((N - 1 - k : ℕ) : ℤ) = t by dsimp [t]; omega,
      firstZero_older_nonzero x H G A F B hv k _ (by omega) (by omega)] at h
    exact h.trans (Function.iterate_fixed (map_zero _) _)
  change ⟪K^[N - 1 - j] (f j), K^[N - 1 - k] (f k)⟫_ℂ = 0
  rw [← hj, zeroSlot_inner, hk, inner_zero_right]

private theorem norm_sum_sq {ι : Type} (S : Finset ι) (f : ι → (Body (d := d) x).E)
    (h : ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ⟪f j, f k⟫_ℂ = 0) :
    ‖∑ i ∈ S, f i‖ ^ 2 = ∑ i ∈ S, ‖f i‖ ^ 2 := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    have ho : ⟪f a, ∑ i ∈ S, f i⟫_ℂ = 0 := by
      rw [inner_sum]
      exact Finset.sum_eq_zero fun j hj => h a (Finset.mem_insert_self _ _) j
        (Finset.mem_insert_of_mem hj) (fun he => ha (he ▸ hj))
    have he := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ ho
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ← ih (fun j hj k hk hjk => h j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk) hjk)]
    simpa only [pow_two] using he

private theorem upperStep_iterate_norm_le (v : (Body (d := d) x).E) (n : ℕ) :
    ‖(upperStep x H G A F B)^[n] v‖ ≤ ‖v‖ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (upperStep_norm_le x H G A F B _).trans ih

/-- At the common integer-level cutoff the coherent upper survivor is
bounded by the sum of the actual first-zero squared Hilbert norms.
The later propagation can discard additional terminal components. -/
theorem cutoff_norm_sq_le {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (initial : ℕ) (hb : ∀ i : VisitBodyIndex d, initial < i.1 → v i = 0) :
    ‖(upperStep x H G A F B)^[initial + 1] v‖ ^ 2 ≤
      ∑ j ∈ Finset.range (initial + 1), ‖firstZero x H G A F B v j‖ ^ 2 := by
  let N := initial + 1
  let K := upperStep x H G A F B
  let f := firstZero x H G A F B v
  let z (j : ℕ) := K^[N - 1 - j] (f j)
  rw [expand x H G A F B, noZero_cutoff x H G A F B hv initial hb, zero_add]
  change ‖∑ j ∈ Finset.range N, z j‖ ^ 2 ≤ _
  have ho (j : ℕ) (hj : j ∈ Finset.range N) (k : ℕ) (hk : k ∈ Finset.range N) (hn : j ≠ k) :
      ⟪z j, z k⟫_ℂ = 0 := by
    rcases lt_or_gt_of_ne hn with hjk | hkj
    · exact evolved_firstZero_orthogonal x H G A F B hv hjk (Finset.mem_range.mp hk)
    · rw [← inner_conj_symm, show ⟪z k, z j⟫_ℂ = 0 from
        evolved_firstZero_orthogonal x H G A F B hv hkj (Finset.mem_range.mp hj), map_zero]
  rw [norm_sum_sq x _ z ho]
  exact Finset.sum_le_sum fun j _ =>
    pow_le_pow_left₀ (norm_nonneg _) (upperStep_iterate_norm_le x H G A F B (f j) _) 2

/-- Use precisely the vacuum-loaded initial column and the initial upper
projection from the first-arrival construction. -/
theorem installed_upper_le (initial : ℕ) (i : Fin (dimension d initial)) :
    let v := visitBody d x.H initial i x.o
    ‖StationaryFirstArrival.upper x H G A F B v (initial + 1)‖ ^ 2 ≤
      ∑ j ∈ Finset.range (initial + 1), ‖firstZero x H G A F B (Q x H v) j‖ ^ 2 := by
  let v := visitBody d x.H initial i x.o
  have hp : v ∈ Past x H := StationaryFirstArrival.initial_past x H initial i
  have hb : ∀ j : VisitBodyIndex d, initial < j.1 → Q x H v j = 0 := by
    intro j hj
    rw [q_coordinate x H hp]
    split
    · rfl
    · change (visitBody d x.H initial i x.o) j = 0
      rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => (Nat.ne_of_gt hj) (congrArg Sigma.fst h))]
  change ‖StationaryFirstArrival.upper x H G A F B v (initial + 1)‖ ^ 2 ≤ _
  rw [StationaryFirstArrival.upper_iterate]
  exact cutoff_norm_sq_le x H G A F B (q_past x H hp) initial hb


private theorem zero_contact_basis (m l : ℕ) (i : Fin (dimension d m)) (j : Fin (dimension d l))
    (u : (visitPhysicalSlot x H d G.spacing_pos).rem.E) :
    let V := (visitPhysicalSlot x H d G.spacing_pos).V
    let C := visitContact (gates G A F B) (visitPhysicalSlot x H d G.spacing_pos)
    slotProjection x H d (· ≠ 0) (C (visitBody d x.H l j (V visitVacuumWord u)) ⟨m, i⟩) =
      (gates G A F B).C (m, i.val, 0) (l, j.val, 0) • V visitVacuumWord u := by
  let Slot := visitPhysicalSlot x H d G.spacing_pos
  let V := Slot.V
  let C := visitContact (gates G A F B) Slot
  let Z := visitSlotSpace x H d (· ≠ 0)
  change slotProjection x H d (· ≠ 0) (C (visitBody d x.H l j (V visitVacuumWord u)) ⟨m, i⟩) = _
  apply eqByTotal (slotColumns_total x H d G.spacing_pos)
  rintro ⟨ν, w⟩
  change ⟪V ν w, slotProjection x H d (· ≠ 0) (C (visitBody d x.H l j (V visitVacuumWord u)) ⟨m, i⟩)⟫_ℂ =
    ⟪V ν w, (gates G A F B).C (m, i.val, 0) (l, j.val, 0) • V visitVacuumWord u⟫_ℂ
  rw [← slotProjection_inner, inner_smul_right]
  by_cases hn : ν = visitVacuumWord
  · subst ν
    have hz : slotProjection x H d (· ≠ 0) (V visitVacuumWord w) = V visitVacuumWord w :=
      (slotProjection_fixed x H d _ _).mpr (by
        change V visitVacuumWord w ∈ (Z : Set x.H.E)
        rw [show (Z : Set x.H.E) = Set.range (V visitVacuumWord) from
          (visitSlotSpace_vacuum x H d G.spacing_pos).symm]
        exact Set.mem_range_self w)
    have he := visitContact_matrix (gates G A F B) Slot m l i j visitVacuumWord visitVacuumWord w u
    rw [visitBody_apply d x.H m i, lp.inner_single_left] at he
    rw [hz, (V visitVacuumWord).inner_map_map, he]
  · have hz : slotProjection x H d (· ≠ 0) (V ν w) = 0 := by
      change Z.starProjection (V ν w) = 0
      apply (Z.starProjection_apply_eq_zero_iff).mpr
      apply (Z.mem_orthogonal _).mpr
      intro y hy
      change y ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hy
      rw [← visitSlotSpace_vacuum x H d G.spacing_pos] at hy
      obtain ⟨z, rfl⟩ := hy
      exact Slot.orthogonal _ _ (Ne.symm hn) z w
    rw [hz, inner_zero_left, Slot.orthogonal _ _ hn w u, mul_zero]

private theorem zero_step_basis (m l : ℕ) (i : Fin (dimension d m)) (j : Fin (dimension d l))
    {w : x.H.E} (hw : w ∈ visitSlotSpace x H d (· ≠ 0)) :
    zeroSlot x H 1 (U x H G A F B (visitBody d x.H l j w)) ⟨m, i⟩ =
      (gates G A F B).C (m, i.val, 0) (l, j.val, 0) • visitFree d x w := by
  change w ∈ (visitSlotSpace x H d (· ≠ 0) : Set x.H.E) at hw
  rw [← visitSlotSpace_vacuum x H d G.spacing_pos] at hw
  obtain ⟨u, rfl⟩ := hw
  let V := (visitPhysicalSlot x H d G.spacing_pos).V
  let C := visitContact (gates G A F B) (visitPhysicalSlot x H d G.spacing_pos)
  change slotProjection x H d (· ≠ ((0 : ℤ) + 1))
    (visitFree d x (C (visitBody d x.H l j (V visitVacuumWord u)) ⟨m, i⟩)) = _
  rw [free_zeroSlot x H G.spacing_pos 0, zero_contact_basis x H G A F B, map_smul]

private theorem zero_step_coordinate {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (m : ℕ) (i : Fin (dimension d m)) :
    zeroSlot x H 1 (U x H G A F B v) ⟨m, i⟩ =
      ∑ j : Fin (dimension d m), visitVacuumMatrix d (gates G A F B) m i j • visitFree d x (v ⟨m, j⟩) := by
  let ev := lp.evalCLM ℂ (fun _ : VisitBodyIndex d => x.H.E) 2 ⟨m, i⟩
  let L := ev.comp ((zeroSlot x H 1).comp (unitaryOp (U x H G A F B)))
  let M := visitVacuumMatrix d (gates G A F B) m
  let R := (unitaryOp (visitFree d x)).comp (ev.comp (levelMatrix x d m M))
  have he : L v = R v := by
    have hs := lp.hasSum_single ENNReal.ofNat_ne_top v
    refine (L.hasSum hs).unique ((R.hasSum hs).congr_fun ?_)
    rintro ⟨l, j⟩
    let a := visitBody d x.H l j (v ⟨l, j⟩)
    change L a = R a
    have hz : v ⟨l, j⟩ ∈ visitSlotSpace x H d (· ≠ 0) :=
      visitSlotSpace_mono x H d (fun n hn => by omega) (hv ⟨l, j⟩)
    change zeroSlot x H 1 (U x H G A F B a) ⟨m, i⟩ =
      visitFree d x (levelMatrix x d m M a ⟨m, i⟩)
    rw [zero_step_basis x H G A F B m l i j hz, levelMatrix_same]
    by_cases hl : l = m
    · subst l
      rw [Finset.sum_eq_single j]
      · change _ = visitFree d x (M i j • (visitBody d x.H m j (v ⟨m, j⟩)) ⟨m, j⟩)
        rw [visitBody_apply, lp.single_apply_self, map_smul]
        rfl
      · intro k _ hk
        change M i k • (visitBody d x.H m j (v ⟨m, j⟩)) ⟨m, k⟩ = 0
        have hk' : (⟨m, k⟩ : VisitBodyIndex d) ≠ ⟨m, j⟩ :=
          fun h => hk (eq_of_heq (Sigma.mk.inj_iff.mp h).2)
        rw [visitBody_apply, lp.single_apply_ne _ _ _ hk', smul_zero]
      · simp
    · have hc : (gates G A F B).C (m, i.val, 0) (l, j.val, 0) = 0 := by
        by_contra hn
        have hh := ((gates G A F B).charge l _ (vacuumCharge d l j) _ hn).1
        change m + index 0 = l at hh
        simp [index] at hh
        exact hl hh.symm
      rw [hc, zero_smul, Finset.sum_eq_zero, map_zero]
      intro k _
      change M i k • (visitBody d x.H l j (v ⟨l, j⟩)) ⟨m, k⟩ = 0
      rw [visitBody_apply, lp.single_apply_ne _ _ _ (fun h => hl (congrArg Sigma.fst h).symm), smul_zero]
  change zeroSlot x H 1 (U x H G A F B v) ⟨m, i⟩ = visitFree d x (levelMatrix x d m M v ⟨m, i⟩) at he
  rw [he, levelMatrix_same, map_sum]
  exact Finset.sum_congr rfl fun j _ => map_smul (visitFree d x) (M i j) (v ⟨m, j⟩)

/-- The first-zero column reads the installed same-level vacuum matrix
on the incoming no-zero prefix. The physical free shift acts on the
earlier visit records. -/
theorem firstZero_coordinate {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (n m : ℕ) (i : Fin (dimension d m)) :
    firstZero x H G A F B v n ⟨m, i⟩ = if m = 0 ∨ boundary d m then 0 else
      ∑ j : Fin (dimension d m), visitVacuumMatrix d (gates G A F B) m i j •
        visitFree d x (noZero x H G A F B v n ⟨m, j⟩) := by
  let w := noZero x H G A F B v n
  let a := U x H G A F B w
  have hp : a ∈ Past x H := step_past x H G A F B (noZero_past x H G A F B hv n)
  change zeroSlot x H 1 (Q x H a) ⟨m, i⟩ = _
  rw [q_zeroSlot x H G.spacing_pos 1 hp,
    q_coordinate x H (zeroSlot_past x H G.spacing_pos 1 hp), zero_step_coordinate x H G A F B
      (noZero_past x H G A F B hv n) m i]

private theorem noZero_upper_coordinate {v : (Body (d := d) x).E} (hv : v ∈ Past x H)
    (n : ℕ) (i : VisitBodyIndex d) (hi : i.1 = 0 ∨ boundary d i.1) :
    noZero x H G A F B (Q x H v) n i = 0 := by
  cases n with
  | zero =>
    change Q x H v i = 0
    rw [q_coordinate x H hv, ite_eq_left hi]
  | succ n =>
    let a := U x H G A F B (noZero x H G A F B (Q x H v) n)
    have hp : a ∈ Past x H := step_past x H G A F B
      (noZero_past x H G A F B (q_past x H hv) n)
    have he : Q x H a i = 0 := by rw [q_coordinate x H hp, ite_eq_left hi]
    change Q x H a i - slotProjection x H d (· ≠ 1) (Q x H a i) = 0
    rw [he, map_zero, sub_zero]

/-- A zero word preserves the body index. The physical first-zero record
of an upper prefix is therefore already upper before the next test. -/
theorem firstZero_eq_uncompressed {v : (Body (d := d) x).E} (hv : v ∈ Past x H) (n : ℕ) :
    firstZero x H G A F B (Q x H v) n =
      zeroSlot x H 1 (U x H G A F B (noZero x H G A F B (Q x H v) n)) := by
  apply lp.ext
  funext i
  rcases i with ⟨m, i⟩
  rw [firstZero_coordinate x H G A F B (q_past x H hv),
    zero_step_coordinate x H G A F B (noZero_past x H G A F B (q_past x H hv) n)]
  split
  · rename_i hi
    symm
    apply Finset.sum_eq_zero
    intro j _
    rw [noZero_upper_coordinate x H G A F B hv n ⟨m, j⟩ hi, map_zero, smul_zero]
  · rfl

/-- The canonical cutoff consumer reduces to the first-zero squared
norm budget and the numerical bound on the number of slots. -/
theorem terminalCutoff_of_firstZero (initial : ℕ) {p : ℝ}
    (hslots : Real.sqrt ((initial + 1 : ℕ) + 1) ≤ r s.1 ^ p)
    (hfirst : ∀ i : Fin (dimension d initial),
      (∑ j ∈ Finset.range (initial + 1),
        ‖firstZero x H G A F B (Q x H (visitBody d x.H initial i x.o)) j‖ ^ 2) ≤
          (r s.1 ^ (-Real.log (Real.log (r s.1))) / 2) ^ 2) :
    StationaryTerminalCutoff x H (U x H G A F B) initial (initial + 1) p := by
  apply StationaryFirstArrival.terminalCutoff x H G A F B initial (initial + 1)
    (by simpa only [Nat.cast_add, Nat.cast_one] using hslots)
  intro i
  have hR : 0 ≤ r s.1 := by unfold r; positivity
  exact (sq_le_sq₀ (norm_nonneg _) (div_nonneg (Real.rpow_nonneg hR _) (by norm_num))).mp
    ((installed_upper_le x H G A F B initial i).trans (hfirst i))

end Walk

/-- The exact grid prices give the explicit quadratic-logarithmic
first-zero cutoff bound whenever the opening entry has price at most
twice the total mass. -/
theorem cutoff_count_le (initial : ℕ) (hs : 0 < spacing s)
    (hm : mass s initial ≤ 2 * s.2.1) :
    ((initial + 1 : ℕ) : ℝ) ≤ 1 + s.2.1 ^ 2 * length₂ s / Real.pi := by
  rw [Nat.cast_add, Nat.cast_one, add_comm 1]
  refine add_le_add ?_ le_rfl
  calc
    (initial : ℝ) = mass s initial / spacing s := by rw [IdleLaw.mass, mul_div_cancel_right₀ _ hs.ne']
    _ ≤ (2 * s.2.1) / spacing s := div_le_div_of_nonneg_right hm hs.le
    _ = s.2.1 ^ 2 * length₂ s / Real.pi := by
      rw [spacing, div_div_eq_mul_div]
      ring


/-- The common cutoff on the original rounded entry has the canonical
slot growth, uniformly over live keys and meshes in the given design
bounds. This estimate uses only the grid price and spacing. -/
theorem eventually_entry_cutoff_growth_uniform
    (C a : ℝ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
        (B : QG.Canonical.BH.System w f J F), ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + ε) := by
  have hr : Tendsto r atTop atTop := tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hlog := hr.eventually ((isLittleO_log_rpow_rpow_atTop 2 hε).bound
    (show 0 < Real.pi / 72 by positivity))
  filter_upwards [hr.eventually_ge_atTop 3, hlog, eventually_stationaryOpeningEntry_uniform (x := x) C a ha]
    with j hj hsmall hentry w f J F B l hl d hd ha'
  let R := r j
  let M := l.val.2.1
  have hR : 0 < R := by linarith
  have hR₁ : 1 ≤ R := by linarith
  have hM₁ : 1 ≤ M := by
    have h := l.property.2.1.1
    change 0.45 * r l.val.1 ≤ M at h
    rw [hl] at h
    linarith
  have hMupper : M ≤ 3 * R := by
    have h := l.property.2.1.2
    change M ≤ 2.1 * r l.val.1 at h
    rw [hl] at h
    linarith
  have hM₂ : M ≤ R ^ 2 := hMupper.trans (by nlinarith [mul_nonneg hR.le (sub_nonneg.mpr hj)])
  have hlM : Real.log M ≤ 2 * Real.log R := by
    have h := Real.log_le_log (lt_of_lt_of_le zero_lt_one hM₁) hM₂
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hdev := hentry B l hl d hd ha'
  have hgrid := cutoff_count_le (s := l.val) _ hdev.1.1 hdev.2.1.2
  have hprod : M ^ 2 * length₂ l.val ≤ 36 * (R ^ 2 * Real.log R ^ 2) := calc
    _ ≤ (3 * R) ^ 2 * (2 * Real.log R) ^ 2 := by
      exact mul_le_mul (pow_le_pow_left₀ (by linarith) hMupper 2)
        (pow_le_pow_left₀ (Real.log_nonneg hM₁) hlM 2) (sq_nonneg _) (sq_nonneg _)
    _ = _ := by ring
  have hsmall' : Real.log R ^ 2 ≤ (Real.pi / 72) * R ^ ε := by
    change ‖Real.log R ^ (2 : ℝ)‖ ≤ (Real.pi / 72) * ‖R ^ ε‖ at hsmall
    simpa only [Real.rpow_two, Real.norm_of_nonneg (sq_nonneg (Real.log R)),
      Real.norm_of_nonneg (Real.rpow_nonneg hR.le ε)] using hsmall
  have hcoeff : 36 * Real.log R ^ 2 / Real.pi ≤ R ^ ε / 2 := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith only [mul_le_mul_of_nonneg_left hsmall' (by norm_num : (0 : ℝ) ≤ 36)]
  have hlarge : 2 ≤ R ^ (2 + ε) := calc
    _ ≤ R ^ (2 : ℝ) := by rw [Real.rpow_two]; nlinarith
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hR₁ (by linarith)
  calc
    _ ≤ 1 + M ^ 2 * length₂ l.val / Real.pi := hgrid
    _ ≤ 1 + 36 * (R ^ 2 * Real.log R ^ 2) / Real.pi :=
      add_le_add le_rfl (div_le_div_of_nonneg_right hprod Real.pi_pos.le)
    _ = 1 + R ^ 2 * (36 * Real.log R ^ 2 / Real.pi) := by ring
    _ ≤ 1 + R ^ 2 * (R ^ ε / 2) := add_le_add le_rfl (mul_le_mul_of_nonneg_left hcoeff (sq_nonneg R))
    _ = 1 + R ^ (2 + ε) / 2 := by rw [← mul_div_assoc, ← Real.rpow_two R, ← Real.rpow_add hR]
    _ ≤ _ := by linarith

/-- Entry count on the given physical system. -/
theorem eventually_entry_cutoff_growth {w : Field x} {f : Factors x}
    {J : ℝ} {F : Barrier} {B : QG.Canonical.BH.System w f J F}
    (C a : ℝ) (ha : 0 < a) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j in atTop, ∀ l : QG.Canonical.BH.IdleLaw.Live B, l.val.1 = j →
      ∀ d : Mesh l.val, d.C ≤ C → a ≤ d.x₀ →
      (((QG.Canonical.BH.IdleLaw.entry d B) + 1 : ℕ) : ℝ) ≤ r j ^ (2 + ε) :=
  (eventually_entry_cutoff_growth_uniform x C a ha hε).mono fun _ h => h B

end QG.Scalar.Microscopic.StationaryUpperResidence
