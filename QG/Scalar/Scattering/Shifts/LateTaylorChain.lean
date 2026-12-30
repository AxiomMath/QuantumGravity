import QG.Scalar.Scattering.Shifts.LateFlowTaylor
import QG.Scalar.Scattering.Collision.Generators.FullOrderedCore

/-! Taylor control of successive bounded steps on growing energy and count bands. -/

noncomputable section

namespace QG.Scalar.Scattering
open ScalarModel Recognition Canonical RadialGroup LogMass

/-- Successive steps on expanding spectral bands give the ordered Taylor
approximation, with one uniform derivative defect charged at each step. -/
theorem late_taylor_chain {c : Constants} {x : Realized c}
    (F : Flow x) (S : ℕ → Op x.H) (N k : ℕ) {D h : ℝ}
    (hD : 0 ≤ D) (hh : 0 < h) (hsmall : D * h ≤ 1)
    (hstep : ∀ j < k, ∀ u : x.H.E,
      boundedEnergy x ((Real.exp 1) ^ j * h) u →
      finiteCount x (N + j * (k + 2)) u →
      boundedEnergy x ((Real.exp 1) ^ (j + 1) * h) (S j u) ∧
        finiteCount x (N + (j + 1) * (k + 2)) (S j u) ∧
        ‖S j u‖ ≤ D * h * ‖u‖ ∧
        ∃ y, HasDerivAt (fun t => F.run t u) y 0 ∧ ‖y - S j u‖ ≤ D * h ^ k * ‖u‖)
    (u : x.H.E) (hu : boundedEnergy x h u) (hc : finiteCount x N u) :
    ‖F.run 1 u - ∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) •
      (orderedEndProduct id (fun i : Fin j => S i.val) u)‖ ≤
      (D ^ k + (k : ℝ) * D) * h ^ k * ‖u‖ := by
  let v (j : ℕ) := orderedEndProduct id (fun i : Fin j => S i.val) u
  have hv_zero : v 0 = u := rfl
  have hv_succ (j : ℕ) : v (j + 1) = S j (v j) := rfl
  have hscale : 0 ≤ D * h := mul_nonneg hD hh.le
  have hprefix (j : ℕ) (hj : j ≤ k) :
      boundedEnergy x ((Real.exp 1) ^ j * h) (v j) ∧
        finiteCount x (N + j * (k + 2)) (v j) ∧
        ‖v j‖ ≤ (D * h) ^ j * ‖u‖ := by
    induction j with
    | zero =>
      simpa only [hv_zero, pow_zero, one_mul, Nat.zero_mul, Nat.add_zero] using
        (show boundedEnergy x h u ∧ finiteCount x N u ∧ ‖u‖ ≤ ‖u‖ from ⟨hu, hc, le_rfl⟩)
    | succ j ih =>
      have hjk := Nat.lt_of_succ_le hj
      obtain ⟨he, hn, hnorm⟩ := ih hjk.le
      obtain ⟨he', hn', hnorm', _⟩ := hstep j hjk (v j) he hn
      rw [hv_succ]
      refine ⟨he', hn', hnorm'.trans ?_⟩
      rw [pow_succ']
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hnorm hscale
  have hdefect : 0 ≤ D * h ^ k * ‖u‖ := by positivity
  have htaylor := late_flow_taylor F v k hdefect (fun j hj => by
    obtain ⟨he, hn, hnorm⟩ := hprefix j hj.le
    obtain ⟨_, _, _, y, hy, herror⟩ := hstep j hj (v j) he hn
    have hcontract : ‖v j‖ ≤ ‖u‖ :=
      hnorm.trans (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hscale hsmall))
    refine ⟨y, hy, ?_⟩
    rw [hv_succ]
    exact herror.trans (mul_le_mul_of_nonneg_left hcontract (by positivity)))
  rw [hv_zero] at htaylor
  change ‖F.run 1 u - ∑ j ∈ Finset.range k, ((j.factorial : ℝ)⁻¹) • v j‖ ≤ _
  have hlast := (hprefix k le_rfl).2.2
  rw [mul_pow] at hlast
  calc
    _ ≤ ‖v k‖ + (k : ℝ) * (D * h ^ k * ‖u‖) := htaylor
    _ ≤ D ^ k * h ^ k * ‖u‖ + (k : ℝ) * (D * h ^ k * ‖u‖) :=
      add_le_add hlast le_rfl
    _ = _ := by ring

end QG.Scalar.Scattering
