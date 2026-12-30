import QG.Canonical.Scattering
import QG.Boson.Sectors

/-! Compactly supported products of one-leg packets. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology
namespace QG.Scalar.Scattering
open ScalarModel Canonical

def productPacket {n : ℕ} (A : Shell n → ℝ) (f : Fin n → Amp) : Sector n :=
  fun p i => (A p : ℂ) * ∏ l, f l (p l) (i l)

private theorem productPacket_zero_off {n : ℕ} (A : Shell n → ℝ) (f : Fin n → Amp)
    {P : Set (Shell n)} (hs : ∀ p ∉ P, A p = 0) (p : Shell n) (hp : p ∉ P) :
    productPacket A f p = 0 := by
  funext i
  simp [productPacket, hs p hp]

theorem productPacket_smooth {n : ℕ} (A : Shell n → ℝ) (f : Fin n → Amp)
    {P : Set (Shell n)} (hc : IsCompact P) (hP : ∀ p ∈ P, ∀ i, p i ≠ 0)
    (hA : ∀ m : ℕ, ContDiff ℝ m A) (hs : ∀ p ∉ P, A p = 0)
    (hf : ∀ l k, k ≠ 0 → ∀ a (m : ℕ), ContDiffAt ℝ m (fun v => f l v a) k) :
    ∀ i (m : ℕ), ContDiff ℝ m (fun p => productPacket A f p i) := by
  intro i m
  apply contDiff_iff_contDiffAt.mpr
  intro p
  by_cases hp : p ∈ P
  · have ha : ContDiffAt ℝ m (fun q : Shell n => (A q : ℂ)) p :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp p (hA m).contDiffAt
    exact ha.mul (contDiffAt_prod fun l _ =>
      (hf l (p l) (hP p hp l) (i l) m).comp p (contDiffAt_apply ℝ Space3 l p))
  · have hzero : ContDiffAt ℝ m (fun _ : Shell n => (0 : ℂ)) p := contDiffAt_const
    refine hzero.congr_of_eventuallyEq ?_
    filter_upwards [hc.isClosed.isOpen_compl.mem_nhds hp] with q hq
    exact congrFun (productPacket_zero_off A f hs q hq) i

theorem productPacket_supported {n : ℕ} (A : Shell n → ℝ) (f : Fin n → Amp)
    {P : Set (Shell n)} (hc : IsCompact P) (hP : ∀ p ∈ P, ∀ i, p i ≠ 0)
    (hA : ∀ m : ℕ, ContDiff ℝ m A) (hs : ∀ p ∉ P, A p = 0)
    (hf : ∀ l k, k ≠ 0 → ∀ a (m : ℕ), ContDiffAt ℝ m (fun v => f l v a) k)
    (hsc : ∀ l k, k ≠ 0 → Screen k (f l k)) : supported P (productPacket A f) := by
  have hzero := productPacket_zero_off A f hs
  refine ⟨⟨fun i => ?_, Eventually.of_forall fun p i j => ?_⟩, Eventually.of_forall hzero⟩
  · have hcompact : HasCompactSupport (fun p => productPacket A f p i) := by
      refine hc.of_isClosed_subset isClosed_closure (closure_minimal ?_ hc.isClosed)
      intro p hne
      by_contra hp
      exact hne (congrFun (hzero p hp) i)
    exact (productPacket_smooth A f hc hP hA hs hf i 0).continuous.memLp_of_hasCompactSupport hcompact
  · by_cases hp : p ∈ P
    · let c := (A p : ℂ) * ∏ l ∈ Finset.univ.erase j, f l (p l) (i l)
      have hsection : (fun a => productPacket A f p (Function.update i j a)) = c • f j (p j) := by
        funext a
        rw [productPacket, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
          Function.update_self, Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        have hprod : (∏ l ∈ Finset.univ.erase j, f l (p l) (Function.update i j a l)) =
            ∏ l ∈ Finset.univ.erase j, f l (p l) (i l) :=
          Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
        rw [hprod]
      rw [hsection]
      exact Boson.screen_smul _ (hsc j (p j) (hP p hp j))
    · rw [hzero p hp]
      exact Boson.screen_zero _

end QG.Scalar.Scattering
