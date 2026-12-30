import QG.Scalar.Fields.Newton.Spin.NewtonCountWindow
import QG.Boson.GraphCore

/-! Stage-uniform displaced column bounds before the physical energy cut. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering

set_option autoImplicit false

/-- A single price, chosen before the realization and radius, on all
displaced first-graph inputs in the physical energy range. -/
def NewtonWickColumn (c : Constants) (j : ℕ) (a : ℝ)
    (T : ∀ x : Realized c, ∀ r : ℝ, 1 ≤ r → Op x.H)
    (t : {f : Amp // Amplitude f} → ℂ) : Prop :=
  ∃ C ≥ (0:ℝ), (∀ (x : Realized c) (r : ℝ) (hr : 1 ≤ r), ‖T x r hr‖ ≤ C) ∧
    ∀ f : {f : Amp // Amplitude f}, Amplitude (toEnergy c f.val) →
      normAmp (toEnergy c f.val)^2 ≤ 4*c.mass*a → ‖t f‖ ≤ C ∧
      ∀ (x : Realized c) (S : Sectors x.H), x.F = S.fock c.hbar →
        ∀ (r : ℝ) (hr : 1 ≤ r) {v y : x.H.E}, Graph ((S.fock c.hbar).energy.power 1) v y →
          let u := S.displacement (r • f.val) v
          let W := newtonCountWindow x.F (trialPhysicalAnnulus_measurable c j 1) j a r 0
          ‖T x r hr u - t f • u‖ ≤ C * (‖y‖/r + ‖u - W u‖)

namespace NewtonWickColumn

variable {c : Constants} {j : ℕ} {a : ℝ}
    {T U : ∀ x : Realized c, ∀ r : ℝ, 1 ≤ r → Op x.H}
    {t s : {f : Amp // Amplitude f} → ℂ}

theorem add (hT : NewtonWickColumn c j a T t) (hU : NewtonWickColumn c j a U s) :
    NewtonWickColumn c j a (fun x r hr => T x r hr + U x r hr) (fun f => t f + s f) := by
  obtain ⟨C,hC,hCT,hT⟩ := hT
  obtain ⟨D,hD,hDU,hU⟩ := hU
  refine ⟨C+D,add_nonneg hC hD,
    fun x r hr => (norm_add_le _ _).trans (add_le_add (hCT x r hr) (hDU x r hr)),?_⟩
  intro f hf hE
  obtain ⟨ht,hT⟩ := hT f hf hE
  obtain ⟨hs,hU⟩ := hU f hf hE
  refine ⟨(norm_add_le _ _).trans (add_le_add ht hs),?_⟩
  intro x S hFree r hr v y hy u W
  rw [add_apply, add_smul, add_sub_add_comm, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hT x S hFree r hr hy) (hU x S hFree r hr hy))

/-- The Taylor list keeps its degree and polarization order. -/
theorem sum {ι : Type} (l : List ι) (F : ι → ∀ x : Realized c, ∀ r : ℝ, 1 ≤ r → Op x.H)
    (g : ι → {f : Amp // Amplitude f} → ℂ)
    (h : ∀ i ∈ l, NewtonWickColumn c j a (F i) (g i)) :
    NewtonWickColumn c j a (fun x r hr => (l.map fun i => F i x r hr).sum)
      (fun f => (l.map fun i => g i f).sum) := by
  induction l with
  | nil =>
    refine ⟨0,le_rfl,fun _ _ _ => by simp,fun _ _ _ => ⟨by simp,?_⟩⟩
    intros
    simp
  | cons i l ih =>
    simpa only [List.map_cons,List.sum_cons] using
      (h i List.mem_cons_self).add (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

end NewtonWickColumn

end QG.Scalar.Fields
