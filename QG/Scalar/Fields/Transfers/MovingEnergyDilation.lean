import QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

/-! Dilation of the normalized energy gates on the original free carrier. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private entry_free_energy_law from QG.Scalar.Fields.Energy.Contact.RelativeEntryEnergy

variable {H : Hilbert}

/-- Dilation of the original free-energy spectral law, for all sectors
and every vector, with the same dilation used in the moving frame. -/
theorem moving_free_energy_dilation_law (c : Constants) (S : Sectors H)
    {L : ℝ} (hL : 0 < L) (v : H.E) :
    ((S.fock c.hbar).energy.law ((S.scaling L).symm v)) =
      ((S.fock c.hbar).energy.law v).map (fun t : ℝ => L * t) := by
  rw [entry_free_energy_law, entry_free_energy_law, ← scaled_charge_law c S hL,
    Measure.map_map measurable_fst (by fun_prop),
    Measure.map_map (by fun_prop) measurable_fst]
  rfl

/-- A bounded physical free-energy gate pulls back by the same unitary
to the gate at reciprocal energy scale. The identity holds on every
column, including all spectators. -/
theorem moving_free_energy_gate_dilation (c : Constants) (S : Sectors H) {L : ℝ} (hL : 0 < L)
    {q : ℝ → ℂ} (hq : IsBoundedBorel q) (v : H.E) :
    let A := (S.fock c.hbar).energy
    let V := S.scaling L
    A.bounded q (V v) = V (A.bounded (fun t => q (t / L)) v) := by
  dsimp only
  let A := (S.fock c.hbar).energy
  let V := S.scaling L
  let k (t : ℝ) := L * t
  let g (t : ℝ) := q (t/L)
  have hk : Measurable k := measurable_const.mul measurable_id
  let B := (marginal A hk).spectral
  have hLaw (u : H.E) : A.law (V.symm u) = B.law u := moving_free_energy_dilation_law c S hL u
  have hg : IsBoundedBorel g := by
    obtain ⟨M, hM⟩ := hq.2
    exact ⟨hq.1.comp (measurable_id.div_const L), M, fun t => hM _⟩
  have he : g ∘ k = q := by
    funext t
    change q (L*t/L) = q t
    rw [mul_comm, mul_div_cancel_right₀ _ hL.ne']
  have hEq := transferBounded hLaw hg (V v)
  rw [V.symm_apply_apply, show B.bounded g = A.bounded (g ∘ k) from marginalBounded A hk hg,
    he] at hEq
  exact V.symm_apply_eq.mp hEq.symm

end QG.Scalar.Fields
