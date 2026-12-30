import QG.Scalar.Scattering.PhaseSpace.Fractions
import QG.Scalar.Scattering.SoftLimits.Packets.Marks
import QG.Scalar.Scattering.Collision.Generators.Support

/-! Separation on the closed supports of the original and added collision windows. -/

noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel Canonical

theorem two_fractions (u : FiveShell) (a b : Fin 3) (hab : a ≠ b) :
    1/2 ≤ rho u a + rho u b := by
  have hs := rho_sum u
  let s := (Finset.univ.erase a).erase b
  have hb : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩
  have hcard : s.card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
    rfl
  have hrest : ∑ i ∈ s, rho u i ≤ 1/2 := by
    have h := Finset.sum_le_sum (s := s) (fun i _ => rho_half u i)
    simpa [hcard] using h
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a), ← Finset.sum_erase_add _ _ hb] at hs
  change (∑ i ∈ s, rho u i) + rho u b + rho u a = 1 at hs
  linarith

theorem marked_disjoint (A : CollisionData) (c : Constants) (M : ℝ)
    (hceil : ∀ m ≥ M, A.ceiling (m / c.mass) = 0) (hRs : A.Rs ≤ c.vertex * M)
    (hsmall : SmallMass c M) :
    (∀ a, Disjoint (marks A c a)
      (tsupport (fun u : FiveShell => ordinaryWindow A c u.val.1 u.val.2))) ∧
    Pairwise (fun a b => Disjoint (marks A c a) (marks A c b)) := by
  have bounds := marks_bounds A c M hceil hRs
  constructor
  · intro a
    refine Set.disjoint_left.mpr fun u ha ho => ?_
    obtain ⟨hm, hr⟩ := bounds a u ha
    obtain ⟨_, hz, _, he⟩ := hsmall _ ⟨mass_pos u, hm⟩
    have hlog : 0 ≤ Real.log (1 / (c.vertex * mass u)) :=
      Real.log_nonneg ((one_le_div (mul_pos (vertex_pos c) (mass_pos u))).mpr hz.le)
    obtain ⟨b, hb⟩ := exists_ne a
    apply he.not_ge
    apply (ordinary_bound A c a b hb.symm u ho).trans
    rw [mul_comm (2 * envelope c (mass u))]
    exact mul_le_mul_of_nonneg_left
      ((virtuality_le u a b hb.symm).trans (mul_le_mul_of_nonneg_left hr (by norm_num)))
      (by linarith)
  · intro a b hab
    refine Set.disjoint_left.mpr fun u ha hb => ?_
    obtain ⟨hm, hra⟩ := bounds a u ha
    have hrb := (bounds b u hb).2
    have he := (hsmall _ ⟨mass_pos u, hm⟩).2.2.1
    linarith [two_fractions u a b hab]

/-- The two added ceilings lie below the adjustment threshold in the
dimensionless squared mass. The reference ceiling cuts the original mark. -/
theorem windows (A : CollisionData) (c : Constants) (M T : ℝ)
    (hM : 0 < M) (hceil : ∀ m ≥ M, A.ceiling (m / c.mass) = 0)
    (hR : max (A.R 5) A.Rs ≤ c.vertex * M) (hsmall : SmallMass c M)
    (hT : T ∈ Set.Ioo (0 : ℝ) 1) (hξ : c.G * M ^ 2 / c.hbar < T)
    (hadj : ∀ s ≥ T, A.adjust s = 0) :
    WindowSeparation A c := by
  obtain ⟨ho, hp⟩ := marked_disjoint A c M hceil ((le_max_right _ _).trans hR) hsmall
  refine ⟨ho, hp, T, hT, hadj, ?_⟩
  intro m hm h
  have hle := le_of_mul_le_mul_left (h.trans hR) (vertex_pos c)
  apply lt_of_le_of_lt _ hξ
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sq_le_sq' (by linarith) hle) c.gravity.le) c.quantum.le

end QG.Scalar.Scattering
