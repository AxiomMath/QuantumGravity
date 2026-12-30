import QG.Boson.GraphCore
import QG.Boson.LabelBounds

/-! The ordinary energy's matrix elements on the coherent graph core. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Boson

open ScalarModel Recognition QG.Spectral

private theorem coherent_sector_energy (n : ℕ) (h : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp (fun k => h * ‖k‖) g)) :
    sectorInner (exponentialSector f (n+1))
      (fun k i => ((freeTotal h k).1 : ℂ) * exponentialSector g (n+1) k i) =
        pairAmp f (weightAmp (fun k => h * ‖k‖) g) *
          sectorInner (exponentialSector f n) (exponentialSector g n) := by
  classical
  let w := weightAmp (fun k => h * ‖k‖) g
  let b := (Real.sqrt (n+1).factorial : ℂ)⁻¹
  let F : Fin (n+1) → Amp := fun _ => f
  let G (j : Fin (n+1)) : Fin (n+1) → Amp := fun i => if i = j then w else g
  have hG (j : Fin (n+1)) (i : Fin (n+1)) : Amplitude (G j i) := by
    by_cases hi : i = j <;> simp [G, hi, hg, hw, w]
  have he : (fun k i => ((freeTotal h k).1 : ℂ) * exponentialSector g (n+1) k i) =
      b • ∑ j, productSector (G j) := by
    funext k i
    rw [freeTotal_time, Complex.ofReal_sum, Finset.sum_mul]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    have hp : productSector (G j) k i =
        (h * ‖k j‖ : ℝ) * productSector (fun _ : Fin (n+1) => g) k i := by
      rw [productSector, productSector,
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      have hOthers : (∏ l ∈ Finset.univ.erase j, G j l (k l) (i l)) =
          ∏ l ∈ Finset.univ.erase j, g (k l) (i l) :=
        Finset.prod_congr rfl fun l hl => by simp [G, Finset.ne_of_mem_erase hl]
      rw [hOthers]
      simp only [G, ite_true, w, weightAmp, Pi.smul_apply, smul_eq_mul]
      ring
    rw [hp, exponential_factor]
    change _ * (b * _) = b * (_ * _)
    ring
  rw [he, exponential_factor, sector_smul_left, sector_smul_right]
  change conj b * (b * sectorInner (productSector F) (∑ j, productSector (G j))) = _
  have hsum : sectorInner (productSector F) (∑ j, productSector (G j)) =
      ∑ j, sectorInner (productSector F) (productSector (G j)) := by
    unfold sectorInner
    simp only [Finset.sum_apply, Finset.mul_sum]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Spins (n+1))))]
    exact integral_finsetSum _ fun j _ => sector_integrable
      (product_mem fun _ => hf) (product_mem (hG j))
  have hpair (j : Fin (n+1)) :
      sectorInner (productSector F) (productSector (G j)) =
        pairAmp f w * (pairAmp f g)^n := by
    rw [product_inner, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
    have hOther : (∏ i ∈ Finset.univ.erase j, pairAmp (F i) (G j i)) =
        ∏ _i ∈ Finset.univ.erase j, pairAmp f g :=
      Finset.prod_congr rfl fun i hi => by
        simp only [F, G, ite_eq_right (Finset.ne_of_mem_erase hi)]
    rw [hOther, Finset.prod_const]
    simp [Finset.card_erase_of_mem, F, G, mul_comm]
  have hb : conj b * b = ((n+1).factorial : ℂ)⁻¹ := by
    dsimp only [b]
    rw [map_inv₀, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hsum, ← mul_assoc, hb, exponential_inner]
  simp_rw [hpair]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
    Nat.cast_mul]
  have hn : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hp : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  exact mul_comm _ _

set_option maxHeartbeats 1000000 in
theorem coherent_energy_pair {H : Hilbert} (S : Sectors H) (h : ℝ)
    {f g : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hw : Amplitude (weightAmp (fun k => h * ‖k‖) g))
    {y : H.E} (hy : Graph (S.fock h).energy.operator (S.expVec g) y) :
    ⟪S.expVec f, y⟫_ℂ = pairAmp f (weightAmp (fun k => h * ‖k‖) g) *
      Complex.exp (pairAmp f g) := by
  let term (n : ℕ) := sectorInner (S.wave n (S.expVec f)) (S.wave n y)
  have hs : HasSum term ⟪S.expVec f, y⟫_ℂ := S.inner _ _
  have hpair (n : ℕ) : term n =
      sectorInner (exponentialSector f n)
        (fun k i => ((freeTotal h k).1 : ℂ) * exponentialSector g n k i) := by
    apply sectorInner_congr (S.exponential hf n)
    filter_upwards [(S.energy_graph freqMeas _ _).mp hy n, S.exponential hg n] with k hk hk'
    rw [hk, hk']
    rfl
  have h₀ : term 0 = 0 := by
    rw [hpair]
    simp [freeTotal_time, sectorInner]
  have hsum (n : ℕ) := (hpair (n+1)).trans (coherent_sector_energy n h hf hg hw)
  have ht := (exponential_sum f g).mul_left (pairAmp f (weightAmp (fun k => h * ‖k‖) g))
  have hTail : Summable (fun n => term (n+1)) := ht.summable.congr (fun n => (hsum n).symm)
  rw [← hs.tsum_eq, tsum_eq_zero_add' hTail, h₀, zero_add]
  exact (tsum_congr hsum).trans ht.tsum_eq

end QG.Boson
