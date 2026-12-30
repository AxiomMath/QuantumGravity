import QG.Scalar.Measurements.NullFaces.WhiteCoordinates.FaceOneDateCappedCoherentRow
import QG.Scalar.Scattering.Clustering.ClusterCoherentDense
import QG.Scalar.Scattering.DatedPackets.FieldWindowJoin
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! Finite polynomials in physical coherent pairings and their Stone graphs. -/

noncomputable section

open QG.ScalarModel QG.Boson QG.Recognition QG.Spectral QG.Scalar.Fields QG.Scalar.Scattering
open MeasureTheory
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open private fieldWindowJoin_split_pair fieldWindowJoin_count_pair
  from QG.Scalar.Scattering.DatedPackets.FieldWindowJoin
open private orderedCount_wave_same from QG.Scalar.Scattering.Products.OrderedPower

/-- Finite polynomial expressions in the pairings with valid physical labels. -/
inductive CoherentPolynomial
  | const (z : ℂ)
  | pairing (g : {g : Amp // Amplitude g})
  | add (P Q : CoherentPolynomial)
  | mul (P Q : CoherentPolynomial)

namespace CoherentPolynomial

/-- Evaluate a polynomial with an arbitrary assignment of the pairings. -/
def evalAt (l : {g : Amp // Amplitude g} → ℂ) : CoherentPolynomial → ℂ
  | .const z => z
  | .pairing g => l g
  | .add P Q => P.evalAt l + Q.evalAt l
  | .mul P Q => P.evalAt l * Q.evalAt l

/-- Evaluate against a physical coherent test label. -/
def eval (P : CoherentPolynomial) (h : Amp) : ℂ :=
  P.evalAt (fun g => pairAmp h g.val)

/-- Differentiation in the direction with pairing values `pairAmp f g`. -/
def contraction (f : Amp) : CoherentPolynomial → CoherentPolynomial
  | .const _ => .const 0
  | .pairing g => .const (pairAmp f g.val)
  | .add P Q => .add (P.contraction f) (Q.contraction f)
  | .mul P Q => .add (.mul (P.contraction f) Q) (.mul P (Q.contraction f))

/-- Coherent symbol of the physical annihilator on the spectator (r). -/
def annihilate (f r : Amp) (P : CoherentPolynomial) : CoherentPolynomial :=
  .add (.mul (.const (pairAmp f r)) P) (P.contraction f)

/-- Coherent symbol of the physical creator. -/
def create (f : {f : Amp // Amplitude f}) (P : CoherentPolynomial) : CoherentPolynomial :=
  .mul (.pairing f) P

/-- The vector has the finite polynomial times the exact spectator exponential. -/
def Represents {H : Hilbert} (S : Sectors H) (r : Amp) (P : CoherentPolynomial) (b : H.E) : Prop :=
  ∀ {h : Amp}, Amplitude h →
    ⟪S.expVec h, b⟫_ℂ = P.eval h * Complex.exp (pairAmp h r)

private theorem countEntire_one {H : Hilbert} (S : Sectors H) (v : H.E) :
    CountEntire S (orderedCount S 1 v) := by
  intro B _
  apply summable_of_ne_finset_zero (s := {1})
  intro n hn
  rw [Finset.mem_singleton] at hn
  rw [orderedCount_count, ite_eq_right hn, norm_zero, mul_zero]

private theorem countEntire_add' {H : Hilbert} (S : Sectors H) {u v : H.E}
    (hu : CountEntire S u) (hv : CountEntire S v) :
    CountEntire S (u + v) := by
  intro B hB
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  apply Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hB₀ n) (norm_nonneg _)) _
    ((hu B hB).add (hv B hB))
  intro n
  rw [map_add, ← mul_add]
  exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (pow_nonneg hB₀ n)

private theorem countEntire_smul' {H : Hilbert} (S : Sectors H) (z : ℂ) {v : H.E}
    (hv : CountEntire S v) : CountEntire S (z • v) := by
  intro B hB
  simpa only [map_smul, norm_smul, mul_left_comm (B ^ _)] using (hv B hB).mul_left ‖z‖

private theorem countEntire_symbol_mul {H : Hilbert} (S : Sectors H)
    {u v : H.E} (hu : CountEntire S u) (hv : CountEntire S v) :
    ∃ w : H.E, CountEntire S w ∧ ∀ {h : Amp}, Amplitude h →
      ⟪S.expVec h, w⟫_ℂ = ⟪S.expVec h, u⟫_ℂ * ⟪S.expVec h, v⟫_ℂ := by
  obtain ⟨w, hw, hwE, _⟩ := exists_multiplies_countEntire S 0 hu hv
  refine ⟨w, hwE, fun {h} hh => ?_⟩
  let A := innerSL ℂ (S.expVec h)
  have hAbs {b : H.E} (hb : CountEntire S b) :
      Summable (fun n : ℕ => ‖A (orderedCount S n b)‖) := by
    have hNorm : Summable (fun n : ℕ => ‖orderedCount S n b‖) := by
      simpa only [one_pow, one_mul] using hb 1 le_rfl
    exact Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => A.le_opNorm (orderedCount S n b)) (hNorm.mul_left ‖A‖)
  have hSum (b : H.E) : HasSum (fun n => A (orderedCount S n b)) (A b) :=
    A.hasSum (wickVertexDyadic_numberSector_sum S b)
  have hConvolution : HasSum (fun n : ℕ => ∑ i ∈ Finset.range (n+1),
      A (orderedCount S i u) * A (orderedCount S (n-i) v)) (A w) := by
    refine (hSum w).congr_fun fun n => ?_
    symm
    rw [(multiplies_iff_orderedCount S 0 u v w).mp hw n, map_sum]
    exact Finset.sum_congr rfl fun i _ => fieldWindowJoin_split_pair S hh i (n-i) u v
  have hProduct := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm (hAbs hu) (hAbs hv)
  rw [(hSum u).tsum_eq, (hSum v).tsum_eq, hConvolution.tsum_eq] at hProduct
  exact hProduct.symm

/-- Every finite polynomial symbol is carried by a count-entire vector,
with the original coherent spectator and the original Fock scalar product. -/
theorem exists_represents {H : Hilbert} (S : Sectors H) {r : Amp} (hr : Amplitude r)
    (P : CoherentPolynomial) : ∃ b : H.E, CountEntire S b ∧ P.Represents S r b := by
  have hPolynomial (Q : CoherentPolynomial) :
      ∃ v : H.E, CountEntire S v ∧ ∀ {h : Amp}, Amplitude h →
        ⟪S.expVec h, v⟫_ℂ = Q.eval h := by
    induction Q with
    | const z =>
      refine ⟨z • S.expVec 0, countEntire_smul' S z (countEntire_expVec S zero_amplitude),
        fun {h} hh => ?_⟩
      rw [inner_smul_right, S.coherent_pair hh zero_amplitude]
      simp [eval, evalAt, pairAmp]
    | pairing g =>
      refine ⟨orderedCount S 1 (S.expVec g.val), countEntire_one S _, fun {h} hh => ?_⟩
      rw [fieldWindowJoin_count_pair S hh,
        sectorInner_congr (Filter.EventuallyEq.rfl) (S.exponential g.property 1),
        exponential_inner]
      simp [eval, evalAt]
    | add P Q ihP ihQ =>
      obtain ⟨u, hu, hU⟩ := ihP
      obtain ⟨v, hv, hV⟩ := ihQ
      exact ⟨u + v, countEntire_add' S hu hv, fun {h} hh => by
        rw [inner_add_right, hU hh, hV hh]; rfl⟩
    | mul P Q ihP ihQ =>
      obtain ⟨u, hu, hU⟩ := ihP
      obtain ⟨v, hv, hV⟩ := ihQ
      obtain ⟨w, hw, hW⟩ := countEntire_symbol_mul S hu hv
      exact ⟨w, hw, fun {h} hh => by rw [hW hh, hU hh, hV hh]; rfl⟩
  obtain ⟨u, hu, hU⟩ := hPolynomial P
  obtain ⟨w, hw, hW⟩ := countEntire_symbol_mul S hu (countEntire_expVec S hr)
  exact ⟨w, hw, fun {h} hh => by rw [hW hh, hU hh, S.coherent_pair hh hr]⟩

end CoherentPolynomial

end QG.Scalar.Laboratory
