import QG.Scalar.Laboratory.Resets.FockRawLp
import QG.Boson.White

/-! The one-body Gram and tensor-product integrals for weighted removal. -/

noncomputable section

open Filter MeasureTheory
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel Boson Boson.Removal Recognition

variable {n : ℕ} {H : Hilbert}

def energyMode (b : WhiteBasis) (hbar : ℝ) (i : Fin n) (p : Modes 1) : ℂ :=
  (Real.sqrt (hbar * ‖p.1 0‖) : ℂ) * modeProd (configuration (b i.val)) p

/-- The one-body energy Gram on the retained white coordinates. -/
def cylinderEnergyGram (b : WhiteBasis) (hbar : ℝ) (i j : Fin n) : ℂ :=
  ∫ p : Modes 1, conj (energyMode b hbar i p) * energyMode b hbar j p ∂dm 1

private theorem energyMode_pair (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (i j : Fin n) (p : Modes 1) :
    conj (energyMode b hbar i p) * energyMode b hbar j p =
      (hbar * ‖p.1 0‖ : ℝ) * conj (configuration (b i.val) (p.1 0) (p.2 0)) *
        configuration (b j.val) (p.1 0) (p.2 0) := by
  have hs : (Real.sqrt (hbar * ‖p.1 0‖) : ℂ) ^ 2 = (hbar * ‖p.1 0‖ : ℝ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (mul_nonneg hh (norm_nonneg _))]
  simp only [energyMode, modeProd, Fin.prod_univ_one, map_mul, Complex.conj_ofReal]
  rw [← hs]
  ring

/-- The Gram in the one-particle coordinates is the physical momentum
integral with the sum over polarizations. -/
theorem cylinderEnergyGram_eq_integral (b : WhiteBasis) {hbar : ℝ} (hh : 0 ≤ hbar)
    (i j : Fin n) (hi : MemLp (energyMode b hbar i) 2 (dm 1))
    (hj : MemLp (energyMode b hbar j) 2 (dm 1)) :
    cylinderEnergyGram b hbar i j =
      ∫ p : Space3, (hbar * ‖p‖ : ℝ) *
        ∑ a : Component, conj (configuration (b i.val) p a) * configuration (b j.val) p a := by
  have h := hi.star.integrable_mul hj
  change Integrable (fun p : Modes 1 => conj (energyMode b hbar i p) *
    energyMode b hbar j p) (dm 1) at h
  rw [cylinderEnergyGram, dm, integral_prod _ h]
  simp_rw [energyMode_pair b hh, integral_count]
  let g (p : Space3) (a : Component) :=
    (hbar * ‖p‖ : ℝ) * conj (configuration (b i.val) p a) * configuration (b j.val) p a
  have hs (p : Shell 1) : (∑ a : Spins 1, g (p 0) (a 0)) = ∑ a, g (p 0) a :=
    Equiv.sum_comp (Equiv.funUnique (Fin 1) Component) (g (p 0))
  simp_rw [show ∀ p : Shell 1, (∑ a : Spins 1, (hbar * ‖p 0‖ : ℝ) *
    conj (configuration (b i.val) (p 0) (a 0)) * configuration (b j.val) (p 0) (a 0)) =
      ∑ a : Component, g (p 0) a from hs]
  have hvol : (∫ x : Shell 1, ∑ a, g (x 0) a) = ∫ p : Space3, ∑ a, g p a :=
    (volume_preserving_funUnique (Fin 1) Space3).integral_comp' (fun p => ∑ a, g p a)
  rw [hvol]
  apply integral_congr_ae
  refine ae_of_all _ fun p => ?_
  dsimp only
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => mul_assoc _ _ _

private theorem survivingPair_integral (S : Sectors H) (k : ℕ) (u v : H.E) :
    (∫ p : Modes k, conj (S.wave k u p.1 p.2) * S.wave k v p.1 p.2 ∂dm k) =
      sectorInner (S.wave k u) (S.wave k v) := by
  have h := ((sector_memLp (S.valid k u)).star).integrable_mul (sector_memLp (S.valid k v))
  change Integrable (fun p : Modes k => conj (S.wave k u p.1 p.2) * S.wave k v p.1 p.2) (dm k) at h
  rw [dm, integral_prod _ h]
  simp only [integral_count, sectorInner]

private theorem weighted_row_mass {e : Fin n → Modes 1 → ℂ}
    (he : ∀ i, MemLp (e i) 2 (dm 1)) (S : Sectors H) (k : ℕ) (u : Fin n → H.E) :
    let F (p : Modes 1 × Modes k) := ∑ i, e i p.1 * S.wave k (u i) p.2.1 p.2.2
    Integrable (fun p => ‖F p‖ ^ 2) ((dm 1).prod (dm k)) ∧
      ((∫ p, ‖F p‖ ^ 2 ∂(dm 1).prod (dm k) : ℝ) : ℂ) =
      ∑ i, ∑ j, (∫ x, conj (e i x) * e j x ∂dm 1) *
        sectorInner (S.wave k (u i)) (S.wave k (u j)) := by
  let F (i : Fin n) (p : Modes 1 × Modes k) := e i p.1 * S.wave k (u i) p.2.1 p.2.2
  let A (i j : Fin n) (x : Modes 1) := conj (e i x) * e j x
  let C (i j : Fin n) (x : Modes k) := conj (S.wave k (u i) x.1 x.2) * S.wave k (u j) x.1 x.2
  have hA (i j : Fin n) : Integrable (A i j) (dm 1) := (he i).star.integrable_mul (he j)
  have hC (i j : Fin n) : Integrable (C i j) (dm k) :=
    ((sector_memLp (S.valid k (u i))).star).integrable_mul (sector_memLp (S.valid k (u j)))
  have hpair (i j : Fin n) :
      Integrable (fun p : Modes 1 × Modes k => A i j p.1 * C i j p.2) ((dm 1).prod (dm k)) :=
    (hA i j).mul_prod (hC i j)
  let M := (dm 1).prod (dm k)
  have hsum : Integrable (fun p : Modes 1 × Modes k => ∑ i, ∑ j, A i j p.1 * C i j p.2) M :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hpair i j
  have hpoint (p : Modes 1 × Modes k) :
      ((‖∑ i, F i p‖ ^ 2 : ℝ) : ℂ) = ∑ i, ∑ j, A i j p.1 * C i j p.2 := by
    rw [Complex.ofReal_pow, ← Complex.conj_mul', map_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    simp only [F, A, C, map_mul]
    ring
  have hexp (p : Modes 1 × Modes k) :
      (‖∑ i, F i p‖ ^ 2 : ℝ) = ((∑ i, ∑ j, A i j p.1 * C i j p.2 : ℂ)).re := by
    simpa only [Complex.ofReal_re] using congrArg Complex.re (hpoint p)
  refine ⟨hsum.re.congr (ae_of_all _ fun p => (hexp p).symm), ?_⟩
  change ((∫ p, ‖∑ i, F i p‖ ^ 2 ∂M : ℝ) : ℂ) = _
  rw [← integral_complex_ofReal]
  simp_rw [hpoint]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hpair i j)]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hpair i j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [integral_prod_mul (A i j) (C i j), show (∫ p, C i j p ∂dm k) = _ from
    survivingPair_integral S k (u i) (u j)]

end QG.Scalar.Laboratory
