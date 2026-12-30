import QG.Scalar.Scattering.Collision.Generators.OrdinaryBalancedDomination
import QG.Scalar.Scattering.Collision.Generators.OrdinaryCollisionCeilings

/-! Absolute integrability for the ordinary summand on the collision core. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ComplexConjugate

namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem symmetric_higherOrdinaryBlock (A : CollisionData) (c : Constants) (S : Set ℕ) :
    SymmetricBlocks (higherOrdinaryBlock A c S) := by
  intro r s p q i j h
  have hrev : (5 ≤ s+r ∧ s+r ∈ S) = (5 ≤ r+s ∧ r+s ∈ S) := by
    rw [Nat.add_comm s r]
  by_cases hd : 5 ≤ r+s ∧ r+s ∈ S
  · have hd' : 5 ≤ s+r ∧ s+r ∈ S := Eq.mpr hrev hd
    simpa only [higherOrdinaryBlock, ite_eq_left hd, ite_eq_left hd'] using
      ordinaryBlock_adjoint A c p q i j h
  · have hd' : ¬(5 ≤ s+r ∧ s+r ∈ S) := fun h => hd (Eq.mp hrev h)
    simp [higherOrdinaryBlock, hd, hd']

private theorem ordinaryCore_energy_mono {c : Constants} {x : Realized c} {D E : ℝ}
    (h : D ≤ E) {u : x.H.E} (hu : boundedEnergy x D u) : boundedEnergy x E u :=
  (boundedEnergy_iff E u).mpr fun n =>
    ((boundedEnergy_iff D u).mp hu n).mono fun _ hk hE => hk (h.trans_lt hE)

/-- The balanced weighted shell estimate yields absolute integrability of the
ordinary contractions on the conserving measure times spectator volume.
The same ceilings work for every set of retained degrees. -/
theorem exists_higherOrdinaryBlock_liftIntegrable (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, Antitone R ∧ (∀ d, 0 < R d) ∧ (∀ d, R d ≤ cap d) ∧
      ∀ (A : CollisionData), (∀ d, A.R d ≤ R d) →
        ∀ {c : Constants} {x : Realized c} (p : Packets x) (S : Set ℕ),
          CollisionLiftIntegrable p (higherOrdinaryBlock A c S) := by
  choose K hK hkernel using fun a b : ℕ =>
    exists_norm_energyNormalizedOrdinary_bound (2+a) (2+b) (by omega) (by omega)
  obtain ⟨R, hAnti, hPos, hCap, hBudget⟩ := exists_ordinary_arity_mass_budget K hK cap hcap
  refine ⟨R, hAnti, hPos, hCap, ?_⟩
  intro A hR c x p S r s n hr hs u v β
  have : SigmaFinite (p.measure r s) := conservation_sigmaFinite (p.coarea r s hr hs)
  have hi : Integrable (fun z : Shell n × (Shell r × Shell s) =>
      spectatorColumn (x := x) (higherOrdinaryBlock A c S) r s n u v β z.1 z.2)
      ((volume : Measure (Shell n)).prod (p.measure r s)) := by
    by_cases hd : 5 ≤ r+s ∧ r+s ∈ S
    · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_le hr
      obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_le hs
      let d := 2+a+(2+b)
      obtain ⟨_, Du, hu, _⟩ := u.property
      obtain ⟨_, Dv, hv, _⟩ := v.property
      let D := max (max Du Dv) (A.R d / c.vertex)
      have hD : 0 ≤ D := (div_nonneg (A.decreasing.2.1 d).le (vertex_pos c).le).trans
        (le_max_right _ _)
      have huD : boundedEnergy x D u := ordinaryCore_energy_mono
        ((le_max_left Du Dv).trans (le_max_left _ _)) hu
      have hvD : boundedEnergy x D v := ordinaryCore_energy_mono
        ((le_max_right Du Dv).trans (le_max_left _ _)) hv
      obtain ⟨B, hB, hbudget, _⟩ := hBudget a b hd.1 c D hD
      obtain ⟨G, hG, hMeas, hDom⟩ := exists_contraction_dominator_of_balanced_pointwise
        (I := Unit) p a b n u v hD huD hvD hB β
        (fun _ => ordinaryBlock A c) (fun _ => energyNormalizedOrdinary A c)
        (fun _ => measurable_energyNormalizedOrdinary A c)
        (Eventually.of_forall fun z _ i j =>
          ordinaryBlock_eq_energyNormalized_mul A c hr hs z.1 z.2 i j) (by
            intro _ i j q q' hq
            let m := invariantMass (total q)
            by_cases hz : ordinaryWindow A c q q' = 0
            · have h₀ : 0 ≤ activeMassDominator a b B q := by
                simp only [activeMassDominator]
                split <;> positivity
              simpa [energyNormalizedOrdinary, ordinaryBlock, hz] using h₀
            · have hm : 0 < m := ordinaryWindow_mass_pos A c hr hs q q' hz
              have hmass : c.vertex * m < A.R d := ordinaryWindow_mass_scale_lt A c q q' hz
              have hmD : m ≤ D :=
                ((lt_div_iff₀ (vertex_pos c)).mpr (by simpa only [mul_comm] using hmass)).le.trans
                  (le_max_right _ _)
              change _ ≤ (if 0 < m then B / m^(a+b) else 0)
              rw [ite_eq_left hm]
              apply (le_div_iff₀ (pow_pos hm _)).mpr
              exact (mul_le_mul_of_nonneg_right (hkernel a b A c q q' i j hq)
                (pow_nonneg hm.le _)).trans (hbudget m hm hmD (hmass.trans_le (hR d))))
      have hf := hG.mono' (hMeas ()) (hDom.mono fun _ hz => hz ())
      simpa only [spectatorColumn, higherOrdinaryBlock, ite_eq_left hd] using hf
    · simp [spectatorColumn, higherOrdinaryBlock, hd, contraction]
  exact ⟨hi.prod_right_ae, hi.integral_prod_left⟩

/-- Choose ceilings once for the differentiated degree reserve, the ordinary
absolute summability bound, and the needed integrability on the same data. -/
theorem exists_collisionData_with_integrable_ordinary_lift (A : CollisionData) (c : Constants)
    (hsep : WindowSeparation A c) (cap : ℕ → ℝ) (hcap : ∀ d, 0 < cap d) :
    ∃ R : ℕ → ℝ, ∃ hAnti : Antitone R, ∃ hPos : ∀ d, 0 < R d,
      (∀ d, R d ≤ A.R d ∧ R d ≤ cap d) ∧
      let A' := withOrdinaryCeilings A R hAnti hPos
      WindowSeparation A' c ∧ ∀ {x : Realized c} (p : Packets x), Ceilings p A' ∧
        ∀ S : Set ℕ, CollisionLiftIntegrable p (higherOrdinaryBlock A' c S) ∧
        ∀ (N : ℕ) (D : ℝ) (u v : x.H.E), 0 ≤ D →
          boundedEnergy x D u → boundedEnergy x D v →
          let L := higherOrdinaryBlock A' c S
          let reserve := (∑' d, ordinaryDegreeBudget (c.vertex*D) 0 S d) * ‖u‖ * ‖v‖
          (∑ a ∈ Finset.range (N+1), ∑ b ∈ Finset.range (N+1),
            ∑ n ∈ Finset.range (min a b+1), ‖lifted p L (a-n) (b-n) n u v‖) ≤ reserve ∧
          ‖liftElement p L N u v‖ ≤ reserve := by
  obtain ⟨Q, _, hQpos, hQcap, hQ⟩ := exists_higherOrdinaryBlock_liftIntegrable cap hcap
  obtain ⟨R, hAnti, hPos, hR, hSep, hBounds⟩ :=
    exists_collisionData_with_ordinary_bounds A c hsep Q hQpos
  let A' := withOrdinaryCeilings A R hAnti hPos
  refine ⟨R, hAnti, hPos, fun d => ⟨(hR d).1, (hR d).2.trans (hQcap d)⟩, hSep, ?_⟩
  intro x p
  obtain ⟨hCeil, hAbs⟩ := hBounds p
  exact ⟨hCeil, fun S => ⟨hQ A' (fun d => (hR d).2) p S, hAbs S⟩⟩

end QG.Scalar.Scattering
