import QG.Approximation.Symbols.FieldTest

/-! Evaluate the probe on the transverse tensor and on the scalar entries. Separate sign changes of either momentum preserve the real coefficient. -/

noncomputable section
open NormedSpace Finset
open scoped InnerProductSpace Topology
namespace QG.Approximation
open ScalarModel

theorem amplitude_zero (c : Constants) (j : SourceTensor) (k w : Space3) :
    amplitude c j k w 0 = 0 := by
  cases j <;> simp [amplitude,probeTensor]

theorem amplitude_smul (c : Constants) (j : SourceTensor) (k w : Space3)
    (r : ℝ) (v : Entries) :
    amplitude c j k w (r • v) = ↑r * amplitude c j k w v := by
  simpa only [one_smul,one_pow,one_mul] using amplitude_scale c j k w 1 r zero_le_one v

theorem amplitude_add (c : Constants) (j : SourceTensor) (k w : Space3)
    (u v : Entries) :
    amplitude c j k w (u+v) = amplitude c j k w u + amplitude c j k w v := by
  cases j <;> simp [amplitude,probeTensor,mul_add,sum_add_distrib]

theorem amplitude_sum (c : Constants) (j : SourceTensor) (k w : Space3)
    {ι : Type} (s : Finset ι) (v : ι → Entries) :
    amplitude c j k w (∑ x ∈ s, v x) = ∑ x ∈ s, amplitude c j k w (v x) := by
  classical
  induction s using Finset.induction with
  | empty => rw [sum_empty,sum_empty,amplitude_zero]
  | insert i s hi ih => rw [sum_insert hi,sum_insert hi,amplitude_add,ih]

theorem amplitude_neg (c : Constants) (j : SourceTensor) (k w : Space3) (u : Entries) :
    amplitude c j (-k) w u = amplitude c j k w u ∧
    amplitude c j k (-w) u = amplitude c j k w u := by
  cases j <;> simp [amplitude,probeTensor]

def probeValue (c : Constants) (j : SourceTensor) (k w : Space3) :=
  match j with
  | .ricci => -(c.kappa / 2 * ‖k‖^2) * ‖perpendicular (normalize k) w‖^4
  | .curvature => -(c.kappa / 2) * ‖perpendicular (normalize k) w‖^4
  | .gradient | .velocity => ‖k‖^4

theorem probe_eval (c : Constants) (j : SourceTensor) {k : Space3} (hk : k ≠ 0)
    (w : Space3) :
    amplitude c j k w (polarizationAt j k w) = ↑(probeValue c j k w) := by
  have hp : probeTensor w (fun i t => ↑(screen (normalize k) w i t)) =
      ↑(‖perpendicular (normalize k) w‖^4) := by
    rw [← screen_probe (norm_normalize hk)]
    simp only [probeTensor,Complex.ofReal_sum,Complex.ofReal_mul]
  cases j <;> simp [amplitude,polarizationAt,scalarField,hp,probeValue]

theorem probe_nonzero (c : Constants) (j : SourceTensor) {k w : Space3} (hk : k ≠ 0)
    (hw : ¬OverLine w k) : probeValue c j k w ≠ 0 := by
  have hκ : 0 < c.kappa := by
    have := c.gravity
    unfold Constants.kappa Constants.gamma
    positivity
  have ht : perpendicular (normalize k) w ≠ 0 := by
    intro he
    obtain ⟨r,hr⟩ := (perpendicular_zero (norm_normalize hk)).mp he
    exact hw ⟨r * ‖k‖⁻¹,by rwa [← smul_smul]⟩
  cases j <;> simp only [probeValue,ne_eq,mul_eq_zero,neg_eq_zero,not_or] <;>
    repeat' first | constructor | positivity

end QG.Approximation
