import QG.Scalar.Laboratory.Communication.Offers.TrialStamp
import QG.Scalar.Laboratory.Controls.LabDatedFlagComparison

/-! Exact nonselective confidence path, lifted to the original joint
output so that the complete returned flag is retained. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Canonical.Timing Recognition Witness QG.Scalar.Records
open MeasureTheory
open scoped Classical

open private labFlagChannel_exists from QG.Scalar.Laboratory.Controls.LabOpeningFlagChannel

private def confidenceChannel {H : Hilbert} (A : Spectrum H) {D : Set ℝ}
    (hD : MeasurableSet D) : Channel H H where
  toOperation := twoBranch (A.P D) (A.P Dᶜ) fun u => (splitNorm A hD u).le
  total := sumUnital (splitNorm A hD)

private theorem confidenceChannel_pull {H : Hilbert} (A : Spectrum H) {D : Set ℝ}
    (hD : MeasurableSet D) (B : Op H) :
    (confidenceChannel A hD).pull B = A.P D * B * A.P D + A.P Dᶜ * B * A.P Dᶜ := by
  change sandwich (A.P D) B + sandwich (A.P Dᶜ) B = _
  have hS {E : Set ℝ} (hE : MeasurableSet E) : sandwich (A.P E) B = A.P E * B * A.P E := by
    change (A.P E).adjoint * (B * A.P E) = _
    rw [(A.symm E hE).adjoint_eq, mul_assoc]
  rw [hS hD, hS hD.compl]

private def clockPathChannel {c : Constants} (x : Realized c) (A : Spectrum x.H) (S : ℝ) (n : ℕ) :
    {m : ℕ} → (Fin m → ℝ) → ℝ → Channel x.H x.H
  | 0, _, _ => rotation (LinearIsometryEquiv.refl ℂ x.H.E)
  | _m + 1, dates, previous =>
      postChannel (rotation (x.wait ((dates 0 - previous) * c.length)))
        (postChannel (confidenceChannel A (measurableSet_confidence S n (dates 0)))
          (clockPathChannel x A S n (dates ∘ Fin.succ) (dates 0)))

private theorem clockPathChannel_pull {c : Constants} (x : Realized c) (A : Spectrum x.H)
    (S : ℝ) (n : ℕ) {m : ℕ} (dates : Fin m → ℝ) (previous : ℝ) (B : Op x.H) :
    (clockPathChannel x A S n dates previous).pull B =
      ∑ outcomes : Fin m → Bool, pathPull x A S n dates outcomes previous B := by
  induction m generalizing previous with
  | zero =>
    simp only [clockPathChannel, rotationPull, pullOp, pathPull, id, Finset.sum_const,
      Finset.card_univ, Fintype.card_pi]
    have hId : unitaryOp (LinearIsometryEquiv.refl ℂ x.H.E) = 1 := rfl
    rw [show (LinearIsometryEquiv.refl ℂ x.H.E).symm =
      LinearIsometryEquiv.refl ℂ x.H.E by rfl, hId, one_mul, mul_one]
    simp
  | succ m ih =>
    rw [clockPathChannel, postChannel_pull, postChannel_pull, confidenceChannel_pull, ih]
    rw [rotationPull]
    let e : (Bool × (Fin m → Bool)) ≃ (Fin (m+1) → Bool) := Fin.consEquiv fun _ => Bool
    rw [← Fintype.sum_equiv e _ _ (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_bool, e, Fin.consEquiv_apply, pathPull, Function.comp_apply,
      Fin.cons_zero, Bool.false_eq_true, ite_false, ite_true]
    simp only [← Finset.mul_sum, ← Finset.sum_mul, waitMap, ← rotationPull, ← map_sum]
    have hTail (b : Bool) (outcomes : Fin m → Bool) :
        (Fin.consEquiv (fun _ : Fin (m+1) => Bool) (b, outcomes)) ∘ Fin.succ = outcomes := by
      funext i
      simp
    simp only [hTail, ← map_add]

/-- A channel on the actual field and flag joint output gives precisely
the sum of all the canonical path pulls on every field and flag test. -/
theorem trial_path_channel {c : Constants} {x : Realized c} {K R : Hilbert}
    {β : Type} [Fintype β] (U : Supply β x.H K) (J : Split x.H R K)
    (A : Spectrum x.H) (S : ℝ) (n : ℕ) (t : ℝ) {m : ℕ} (dates : Fin m → ℝ) :
    ∃ total : Channel (Register β) K, ∀ B F,
      total.pull (J.left.pull B * J.right.pull F) =
        ∑ outcomes : Fin m → Bool,
          U.output.pull (J.left.pull (pathPull x A S n dates outcomes t B) * J.right.pull F) := by
  obtain ⟨C, hC⟩ := labFlagChannel_exists J J (clockPathChannel x A S n dates t)
  refine ⟨postChannel U.output C, fun B F => ?_⟩
  rw [postChannel_pull, hC, clockPathChannel_pull, map_sum, Finset.sum_mul, map_sum]

/-- The unmonitored comparison channel also acts on that same joint
space and has the exact `FullFlags` law. -/
theorem trial_unmonitored_channel {c : Constants} {x : Realized c} {K R : Hilbert}
    {β : Type} [Fintype β] (U : Supply β x.H K) (J : Split x.H R K) (dt : ℝ) :
    ∃ actual : Channel (Register β) K, FullFlags U J J (waitMap x dt) actual.pull := by
  obtain ⟨C, hC⟩ := labFlagChannel_exists J J (rotation (x.wait dt))
  let actual := postChannel U.output C
  exact ⟨actual, ⟨rotation (x.wait dt), fun B => (rotationPull _ B).symm⟩,
    ⟨actual, fun _ => rfl⟩, fun B F => by rw [postChannel_pull, hC, rotationPull]; rfl⟩

end QG.Scalar.Measurements.Laboratory
