import QG.Scalar.Laboratory.Communication.Probes.ListDom
import QG.Scalar.Laboratory.Communication.Probes.ListConvergence
import QG.Scalar.Laboratory.Communication.Probes.ListAverage
import QG.Scalar.Laboratory.Communication.Probes.SignedCut

/-! Free-graph input to the higher normal form, in the physical momentum
and counting measures with the order-zero removal factors. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Topology

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel ScalarModel.Lab Boson Boson.Removal Fields QG.Spectral

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 4096

variable {m d e : ℕ} {a : Fin m → Bool}

variable {F : ℕ → Shell m → ℂ} {L : Shell m → ℂ}

theorem ListControl.majorant (h : ListControl a F) (R : Smoothing) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ W : Shell m → ℝ, MemLp W 2 volume ∧
      ∀ r n q, shellWeight q * ‖signedAverage R a (F n) ρ r q‖ ≤ W q := by
  obtain ⟨C,hC,hF⟩ := h.average R
  let A := C * (max 1 ρ⁻¹)^5
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨_, (weighted_prod_mem m).const_mul (A * 24^m), ?_⟩
  intro r n q
  have h₁ : ‖signedAverage R a (F n) ρ r q‖ ≤ A * ∏ i, logTail (q i) :=
    (hF ρ hρ r n q).trans (mul_le_mul_of_nonneg_left (listEnvelope_le R a hρ q) hA)
  refine (mul_le_mul_of_nonneg_left h₁ (zero_le_one.trans (shellWeight_ge_one q))).trans ?_
  rw [mul_left_comm, mul_assoc A]
  exact mul_le_mul_of_nonneg_left (removal_prod q) hA

/-- For each width, one constant works for every centre and every cutoff.
The finite symbol and limiting operator use the same spin slice. -/
theorem ListControl.fixed (h : ListControl a F) (R : Smoothing) (P : SignSplit a d e)
    (s : Spins m) (hL : ∀ q, Tendsto (fun n => F n q) atTop (𝓝 (L q)))
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ B ≥ (0 : ℝ), ∀ r : Space3,
      let K := fun n => P.kernel s (signedAverage R a (F n) ρ r)
      let V := P.kernel s (signedAverage R a L ρ r)
      (∀ n, MemLp (K n) 2 ((dm d).prod (dm e))) ∧
        ∃ (hn : ∀ n, MemLp (costly 0 (K n)) 2 ((dm d).prod (dm e)))
          (hl : MemLp (costly 0 V) 2 ((dm d).prod (dm e))),
          Tendsto (fun n => (hn n).toLp _) atTop (𝓝 (hl.toLp _)) ∧
            ∀ n, ‖(hn n).toLp _‖ ≤ B := by
  obtain ⟨W,hW,hDom⟩ := h.majorant R hρ
  refine ⟨‖hW.toLp W‖, norm_nonneg _, ?_⟩
  intro r K V
  obtain ⟨h0,hn,hl,ht,hb⟩ := list_dominated
    (fun n => signedAverage_measurable R a (h.measurable n) hρ r)
    (signedAverage_tendsto R a hL ρ r) hW (hDom r)
  exact ⟨fun n => P.kernel_mem s (h0 n), P.costly_tendsto s hn hl ht hb⟩

end QG.Scalar.Measurements.Laboratory
