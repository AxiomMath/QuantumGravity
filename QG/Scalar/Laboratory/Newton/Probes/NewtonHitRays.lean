import QG.Scalar.Laboratory.Newton.Probes.NewtonHitPeel
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitRaise
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitUniform

/-! A sharp additive spectral cut preserves high selected occupation
up to arbitrarily small operator error, uniformly in its threshold. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1300000

variable {V : Set Space3}

/-- A new supported leg pays one unit of selected occupation. At zero
there is no condition at all on the input to the creator. -/
private theorem hit_insert_uniform {ι : Type} {f : Amp} (hf : Amplitude f)
    (hs : ∀ᵐ p ∂volume, p ∉ V → f p = 0) (n k : ℕ) {X : ι → Op completedHilbert}
    (hX : 0 < k → NewtonHitUniform V (k-1) X) :
    NewtonHitUniform V k (fun i => (newtonHitLower (n+1) hf).adjoint * X i) := by
  intro ε hε
  let T := (newtonHitLower (n+1) hf).adjoint
  have hT : 0 < ‖T‖ + 1 := by positivity
  have low : ∀ᶠ F in newtonHitFrames V,
      ∀ i, ‖(1 - (if k = 0 then 1 else F.high (k-1))) * X i‖ ≤ ε / (‖T‖ + 1) := by
    by_cases hk : k = 0
    · exact Eventually.of_forall fun _ _ => by
        rw [ite_eq_left hk, sub_self, zero_mul, norm_zero]
        exact (div_pos hε hT).le
    · simp only [hk, ite_false]
      exact hX (Nat.pos_of_ne_zero hk) _ (div_pos hε hT)
  filter_upwards [newton_hit_frame_mem hf hs, low] with F hF hLow i
  let P := 1 - F.high k
  let R := if k = 0 then 1 else F.high (k-1)
  have kill : P * T * R = 0 := newton_hit_insert F.e F.valid F.orth n k hf hF
  have bound : ‖P*T‖ ≤ ‖T‖+1 := (norm_mul_le _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (F.selected k).project.one_sub.norm_le).trans
      (le_add_of_nonneg_right zero_le_one))
  calc
    ‖P * (T * X i)‖ = ‖P*T * ((1-R) * X i)‖ := by
      rw [← mul_assoc (P*T), mul_sub, mul_one, kill, sub_zero, mul_assoc]
    _ ≤ (‖T‖ + 1) * (ε / (‖T‖ + 1)) := (norm_mul_le _ _).trans
      (mul_le_mul bound (hLow i) (norm_nonneg _) hT.le)
    _ = ε := mul_div_cancel₀ _ hT.ne'

/-- No continuity of the sharp spectral family is needed. Peel one
selected creation, pass the ray across it in norm, then reinsert the
finitely many resulting supported modes in a common refinement. -/
theorem newton_hit_ray (A : ShellObservable ℝ) (h : Space3 → ℝ) (hh : Measurable h)
    (hA : ∀ n (p : Shell 1) (q : Shell n),
      A.value (1+n) (Fin.append p q) = h (p 0) + A.value n q)
    (hV : (∃ a, ∀ p ∈ V, h p = a) ∨ ∀ t : ℝ, ∀ᵐ p ∂volume, p ∈ V → h p ≠ t)
    (n : ℕ) {k : ℕ} {R : Op completedHilbert} (hR : NewtonHitSelected V k R) :
    NewtonHitUniform V k (fun s : ℝ => (A.spectral completedSectors).P (Iic s) *
      (R * newtonHitQ n)) := by
  let M (s : ℝ) := (A.spectral completedSectors).P (Iic s)
  induction k using Nat.strong_induction_on generalizing R with
  | h k ih =>
    obtain ⟨d,e,he,ho,hs,rfl⟩ := hR
    let R (l : ℕ) := 1 - newton_hit_occupation_cut completedSectors e he ho l
    obtain ⟨X,hPeel,hQ,hPrev⟩ := newton_hit_peel e he ho n k
    let T (i : Fin d) := (newtonHitLower (n+1) (he i)).adjoint
    change NewtonHitUniform V k (fun s => M s * (R k * newtonHitQ n))
    have peel : R k * newtonHitQ n = ∑ i, T i * X i := hPeel
    simp only [peel, Finset.mul_sum]
    refine NewtonHitUniform.sum Finset.univ (fun i s => M s * (T i * X i)) ?_
    intro i _
    apply NewtonHitUniform.approx
    intro ε hε
    have hB : 0 < ‖X i‖ + 1 := by positivity
    obtain ⟨l,u,hu,a,hsu,close⟩ := newton_hit_raise A h hh hA hV (n+1) (he i) (hs i)
      (div_pos hε hB)
    let B (j : Fin l) := (newtonHitLower (n+1) (hu j)).adjoint
    let Y (j : Fin l) (s : ℝ) := B j * (M (s-a j) * X i)
    refine ⟨fun s => ∑ j, Y j s, NewtonHitUniform.sum Finset.univ Y ?_, ?_⟩
    · intro j _
      apply hit_insert_uniform (hu j) (hsu j) n k
      intro hk
      have hSel : NewtonHitSelected V (k-1) (R (k-1)) := ⟨d,e,he,ho,hs,rfl⟩
      have hLower := ih (k-1) (by omega) hSel
      have hFix : R (k-1) * X i = X i := hPrev hk i
      simpa only [mul_assoc, hQ i, hFix, M] using
        (hLower.reindex (fun s => s - a j)).mul_const (X i)
    · intro s
      have bound : ‖M s * T i - ∑ j, B j * M (s-a j)‖ ≤ ε / (‖X i‖+1) := close s
      calc
        _ = ‖(M s * T i - ∑ j, B j * M (s-a j)) * X i‖ := by
          simp only [Y, sub_mul, Finset.sum_mul, mul_assoc]
        _ ≤ ε / (‖X i‖+1) * (‖X i‖+1) := (norm_mul_le _ _).trans
          (mul_le_mul bound (le_add_of_nonneg_right zero_le_one) (norm_nonneg _) (by positivity))
        _ = ε := div_mul_cancel₀ _ hB.ne'

end QG.Scalar.Laboratory
