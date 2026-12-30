import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns
import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
import QG.Boson.Removal.Linear

/-! The middle finite-mode ladder and the original one-leg removal on coherent tests. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Oscillator Removal QG.Scalar.Microscopic

open private countContract_ae from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountContract
open private countAnnihilation_other from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountPhysical
open private countNumberSector from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickCountNumberBlock
open private one_mode_pair from QG.Boson.Removal.Linear
open private occupationCoefficient occupationProduct from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private wickOccupationIndex from QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickOccupationColumns

/-- At zero translation the physical removal on an exponential vector
equals the ordinary one-mode contraction times its surviving sector. -/
theorem relativeEntry_wickAnnihilation_coherent {H : Hilbert} (S : Sectors H)
    (n : ℕ) {f g : Amp} (hf : Amplitude f) (hg : Amplitude g) :
    relativeEntry_countAnnihilation S n (relativeEntry_countProbe_memLp hf 0) (S.expVec g) =
      pairAmp f g • countNumberSector S n (S.expVec g) := by
  let u := S.expVec g
  let P := countNumberSector S n
  apply S.ext
  intro m
  have hP := ShellObservable.number.spectral_event S {(n : ℝ)}
    (measurableSet_singleton _) m u
  change (∀ᵐ k ∂volume, S.wave m (P u) k =
    if ShellObservable.number.value m k ∈ ({(n : ℝ)} : Set ℝ) then S.wave m u k else 0) at hP
  have hs := S.wave_smul m (pairAmp f g) (P u)
  by_cases hmn : m = n
  · subst m
    have hraw := countContract_ae (P := fun (a : Modes 1) (x : Modes n) =>
      raw (S.wave (1+n) u) a x = modeProd g a * exponentialSector g n x.1 x.2)
      (raw_coherent_ae S (d := 1) (n := n) hg)
    filter_upwards [hP, hs, hraw, S.exponential hg n,
      relativeEntry_countAnnihilation_wave S n (relativeEntry_countProbe_memLp hf 0) u]
      with q hp hs hraw hgq hb
    rw [hb, hs, Pi.smul_apply, hp, ite_eq_left (show
      ShellObservable.number.value n q ∈ ({(n : ℝ)} : Set ℝ) from rfl),
      show S.wave n u q = _ from hgq]
    funext s
    change (∫ a, relativeEntry_countProbe f 0 a * raw (S.wave (1+n) u) a (q,s) ∂dm 1) =
      pairAmp f g * exponentialSector g n q s
    rw [← one_mode_pair hf hg, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards [hraw s] with a ha
    simp only [ha, relativeEntry_countProbe, inner_zero_right, neg_zero,
      show cis 0 = 1 by simp [cis], one_mul, modeProd, Fin.prod_univ_one]
    ring
  · filter_upwards [hP, hs,
      countAnnihilation_other S n m hmn (relativeEntry_countProbe_memLp hf 0) u]
      with q hp hs hb
    have hmn' : ShellObservable.number.value m q ∉ ({(n : ℝ)} : Set ℝ) := by
      simpa only [ShellObservable.number, Set.mem_singleton_iff, Nat.cast_inj] using hmn
    rw [hb, hs, Pi.smul_apply, hp, ite_eq_right hmn', smul_zero]
    rfl

private theorem wickOccupation_coefficient_step {d : ℕ} (z : Fin d → ℂ)
    (a : Occupation d) (j : Fin d) :
    (Real.sqrt ((a j : ℝ) + 1) : ℂ) *
        visitOccupationCoefficient z (wickOccupationIndex (a + step j)) =
      z j * visitOccupationCoefficient z (wickOccupationIndex a) := by
  have hf (b : Occupation d) : visitOccupationCoefficient z (wickOccupationIndex b) =
      ∏ i, occupationCoefficient (z i) (b i) := by
    rw [visitOccupationCoefficient, occupationProduct, Finsupp.prod_fintype]
    · rfl
    · intro i
      simp [occupationCoefficient]
  have hother (i : Fin d) (hi : i ≠ j) : (a + step j) i = a i := by
    simp [step, hi]
  have hs : (a + step j) j = a j + 1 := by simp [step]
  have hterm : (Real.sqrt ((a j : ℝ) + 1) : ℂ) * occupationCoefficient (z j) (a j + 1) =
      z j * occupationCoefficient (z j) (a j) := by
    have hpos : (Real.sqrt ((a j : ℝ) + 1) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    have hfact : (Real.sqrt ((a j).factorial : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by positivity)).ne'
    simp only [occupationCoefficient, pow_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    rw [Real.sqrt_mul (by positivity : 0 ≤ (a j : ℝ) + 1), Complex.ofReal_mul]
    field_simp
  rw [hf, hf, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ _ (Finset.mem_univ j), hs]
  have hp : (∏ i ∈ Finset.univ.erase j, occupationCoefficient (z i) ((a + step j) i)) =
      ∏ i ∈ Finset.univ.erase j, occupationCoefficient (z i) (a i) :=
    Finset.prod_congr rfl fun i hi => by rw [hother i (Finset.ne_of_mem_erase hi)]
  rw [hp, mul_left_comm, hterm]
  ring

/-- On coherent tests the square-root ladder weight gives the exact physical
mode coefficient, for arbitrary vectors in the common spectator factor. -/
theorem relativeEntry_wickOccupation_ladder_pair {H : Hilbert} (S : Sectors H) {d : ℕ}
    (e : Fin d → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (a : Occupation d) (j : Fin d)
    (v : (relativeEntry_wickOccupationColumns S e he ho).rem.E)
    {f : Amp} (hf : Amplitude f) :
    let T := relativeEntry_wickOccupationColumns S e he ho
    (Real.sqrt ((a j : ℝ) + 1) : ℂ) * ⟪T.V (a + step j) v, S.expVec f⟫_ℂ =
      pairAmp (e j) f * ⟪T.V a v, S.expVec f⟫_ℂ := by
  intro T
  have h₁ := visitOccupation_allocation S e he ho f hf (wickOccupationIndex (a + step j)) v
  have h₀ := visitOccupation_allocation S e he ho f hf (wickOccupationIndex a) v
  change (Real.sqrt ((a j : ℝ) + 1) : ℂ) *
    ⟪(visitOccupationColumns S e he ho).V (wickOccupationIndex (a + step j)) v, S.expVec f⟫_ℂ =
    pairAmp (e j) f * ⟪(visitOccupationColumns S e he ho).V (wickOccupationIndex a) v, S.expVec f⟫_ℂ
  rw [h₁, h₀, ← mul_assoc, wickOccupation_coefficient_step, mul_assoc]

end QG.Scalar.Fields
