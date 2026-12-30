import QG.Scalar.Scattering.Trees.Expansion.FastTreeVacuum
import QG.Scalar.Scattering.Trees.Expansion.FastTreeMark
import QG.Scalar.Scattering.Trees.Expansion.FastTreeInsert
import QG.Scalar.Scattering.Trees.Expansion.FastTreeCross
import QG.Scalar.Scattering.Trees.Expansion.FastTreeFlight

/-! Recover an ordered walk in each occupation from the exact
vacuum-divided polynomial. The increasing-pair term respects the
order on the original external labels. -/

noncomputable section
open Finset Filter MeasureTheory

namespace QG.Scalar.Scattering
open ScalarModel Boson Fields
open private fastTreeCross_cons_cons fastTreeCross_average_pair fastTreeCross_join_pair
  from QG.Scalar.Scattering.Trees.Expansion.FastTreeCross

variable {c : Constants} {x : Realized c} {S : Sectors x.H} {T : Op x.H} {D : RareGapCut}
    {ι : Type} {n : ℕ}

namespace FastTreeWalk

variable {m d b : ℕ} {u : ℕ → ι → Sector b} {r s v : ℕ → ι → x.H.E}

private theorem average {w : ℕ → ι → Sector (m+2)} (h : FastTreeWalk c D u d w) :
    FastTreeWalk c D u d (fun j a => fastTreeCross_average (w j a)) :=
  (h.add (h.perm (Equiv.swap 0 1))).smul (2 : ℂ)⁻¹

private theorem crossed (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hT : OrderedVertex S (lateShear c) T)
    (h : FastTreeWalk c D u d (fun j a => fastTreeCons (fastTreeSingle S (r j a))
      (S.wave (m+1) (v j a)))) :
    FastTreeWalk c D u (d+1) (fun j a => S.wave (m+1)
      (orderedBlock S 1 1 ((orderedOpening S T).adjoint ∘L orderedInsert (r j a)) m (v j a))) := by
  apply ((h.average.join .shear).symm.smul ((Real.sqrt 2 : ℂ) * (m+1 : ℂ))).congr
  exact fun j a => (fastTreeCross_wave p hT hF D j m (r j a) (v j a)).symm

private theorem double (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hT : OrderedVertex S (lateShear c) T)
    (h : FastTreeWalk c D u d (fun j a => fastTreeCons (fastTreeSingle S (r j a))
      (fastTreeCons (fastTreeSingle S (s j a)) (S.wave m (v j a))))) :
    FastTreeWalk c D u (d+1) (fun j a => S.wave (m+1)
      ((orderedSplit S 1 m).adjoint (orderedPure
        (((orderedOpening S T).adjoint ∘L orderedInsert (r j a)) (s j a)) (v j a)))) := by
  change FastTreeWalk c D u d (fun j a => fastTreeCross_cons (S.wave 1 (r j a))
    (fastTreeCross_cons (S.wave 1 (s j a)) (S.wave m (v j a)))) at h
  apply ((h.average.join .shear).symm.smul
    ((Real.sqrt (m+1 : ℝ) : ℂ) * (Real.sqrt 2 : ℂ))).congr
  intro j a
  rw [fastTreeCross_cons_cons,fastTreeCross_average_pair,fastTreeCross_join_pair]
  exact (fastTreeCross_double_insert_wave p hT hF D j m (r j a) (s j a) (v j a)).symm

end FastTreeWalk

set_option maxHeartbeats 1200000 in
theorem fastTreeRecovery (p : Packets x) (hF : x.F = S.fock c.hbar)
    (hT : OrderedVertex S (lateShear c) T)
    (l : Fin n → MarkKind) (g : ℕ → ι → Fin n → Amp) (hg : ∀ j a i, Amplitude (g j a i))
    (A : Finset (Fin n)) (d m : ℕ) :
    FastTreeLabels c D g A d (fun j a => S.wave m
      (datedFlightWeight S T (2*n+6) (fun i => p.single (g j a i))
        (fun i => markComplex (l i) (orderedShift S) (g j a i)) A d)) := by
  let N := 2*n+6
  let u (j : ℕ) (a : ι) (i : Fin n) := p.single (g j a i)
  let r (j : ℕ) (a : ι) (i : Fin n) := markComplex (l i) (orderedShift S) (g j a i)
  let W (j : ℕ) (a : ι) := datedFlightWeight S T N (u j a) (r j a)
  change FastTreeLabels c D g A d (fun j a => S.wave m (W j a A d))
  induction A using Finset.strongInductionOn generalizing d m with
  | _ A ih =>
    by_cases hA : A = ∅
    · subst A
      simp only [W,datedFlightWeight_empty]
      exact FastTreeLabels.vacuum g S d m
    by_cases hm : (A ≠ ∅ → 0 < m) ∧ m ≤ 2*n
    · have hm' := hm.1 hA
      cases m with
      | zero => omega
      | succ m =>
        intro e
        apply FastTreeWalk.of_count (show ((m+1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.mpr (by omega))
        simp only [W,datedFlightWeight_step S T N _ _ hA,
          fastTreeFlight_step S T N _ _ A _ _ (show m ≤ N by unfold N; omega)]
        apply FastTreeWalk.wave_add
        · apply FastTreeWalk.wave_sum
          intro i hi
          exact ((FastTreeLabels.free (ih _ (erase_ssubset hi) d m) hi p hF hg) e).insert
        · cases d with
          | zero =>
            have hz (a : x.H.E) : orderedPure a (0 : x.H.E) = 0 := by
              rw [← orderedInsert_apply,map_zero]
            simp only [ite_true,hz,map_zero,smul_zero,ite_self,sub_zero,neg_zero,
              sum_const_zero,add_zero]
            exact FastTreeWalk.wave_zero _ _
          | succ d =>
            simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
            apply FastTreeWalk.wave_sum
            intro i hi
            apply FastTreeWalk.wave_add
            · apply FastTreeWalk.wave_smul
              apply FastTreeWalk.wave_sub
              · cases m with
                | zero =>
                  simp only [ite_true]
                  exact FastTreeWalk.wave_zero _ _
                | succ m =>
                  simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
                  apply FastTreeWalk.wave_smul
                  exact ((FastTreeLabels.mark (ih _ (erase_ssubset hi) d m) hi p hF hg (l i)) e).openPair p hF hT
              · exact FastTreeWalk.crossed p hF hT ((FastTreeLabels.mark (ih _ (erase_ssubset hi) d (m+1)) hi p hF hg (l i)) e)
            · apply FastTreeWalk.wave_sum
              intro k hk
              obtain ⟨hk,hki⟩ := mem_filter.mp hk
              have hi' := mem_erase.mpr ⟨hki.ne',hi⟩
              have h' := FastTreeLabels.mark (FastTreeLabels.mark
                (ih _ ((erase_ssubset hi').trans (erase_ssubset hk)) d m)
                hi' p hF hg (l i)) hk p hF hg (l k) e
              rw [erase_right_comm (a := i) (b := k)]
              exact (FastTreeWalk.double p hF hT h').wave_neg
    · intro e
      exact FastTreeWalk.zero.congr fun j a =>
        (fastTreeWeight_outside S T N (u j a) (r j a) A d m hm).symm

end QG.Scalar.Scattering
