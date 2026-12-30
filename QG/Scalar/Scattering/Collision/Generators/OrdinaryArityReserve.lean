import QG.Scalar.Scattering.Collision.Generators.OrdinaryEnergyBand
import QG.Scalar.Scattering.Collision.Generators.OrdinaryArityMassBudget

/-! A single mass ceiling per degree controls all valence pairs. -/

noncomputable section
open Set
namespace QG.Scalar.Scattering
open ScalarModel

/-- With ceilings below the chosen sequence, each lifted higher-degree
entry consumes at most one of the `d + 1` arity shares. -/
theorem exists_ordinary_arity_reserve (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x) (a b n : ℕ),
        let d := 2+a+(2+b)
        5 ≤ d → ∀ (D : ℝ) (u v : x.H.E), 0 ≤ D →
        boundedEnergy x D u → boundedEnergy x D v →
        ‖lifted p (fun _ _ => ordinaryBlock A c) (2+a) (2+b) n u v‖ ≤
          ordinaryArityBudget (c.vertex * D) d *
            ‖x.F.number.P {((2+a+n : ℕ) : ℝ)} u‖ *
            ‖x.F.number.P {((2+b+n : ℕ) : ℝ)} v‖ := by
  choose K hK hLift using exists_ordinary_lifted_energyBand
  obtain ⟨R, hAnti, hPos, hCap, hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap hcap
  refine ⟨R, hAnti, hPos, hCap, ?_⟩
  intro A hA c x p a b n d hd D u v hD hu hv
  obtain ⟨B, hB, hmass, hnorm⟩ := hBudget a b hd c D hD
  have hb := hLift a b p A n u v D hD hu hv B hB
    (fun m hm hmD hmR => hmass m hm hmD (hmR.trans_le (hA d)))
  exact hb.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
    (norm_nonneg _))

end QG.Scalar.Scattering
