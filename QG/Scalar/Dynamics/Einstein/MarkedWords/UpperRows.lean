import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperHigh
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperSeries
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperInverse
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperAbsorb
import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperReturns

/-! `sp:II:letters`. In the exact split of the reached spectral entrance only the two high
projections require a price. The zero-date estimate pays for the low projection by
symmetry. -/

noncomputable section
open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical QG.Scalar.Scattering
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private ResponseCutMixedBound.mono from QG.Scalar.Fields.Probes.Moments.ResponseRegisteredSlopeWord

set_option autoImplicit false
set_option maxHeartbeats 1400000

variable {c : Constants} {x : Realized c}
    {p : Packets x} {collision : CollisionData} {f : Factors x}

/-- The uncovered projection is priced in the ordinary incoming graph.
The retained projection is summed after returning from the signed wait. -/
def ResponseHighProjection (S : Sectors x.H) (R : RadialProduct.Data p collision f)
    (A t : ℝ) (u : x.H.E) (P : ℝ) : Prop :=
  ∃ (C R₀ : ℝ) (patch : SpinShellObservable (ResponseRetainedRow → Prop))
      (order : ResponseRetainedRow ≃ ℕ),
    let W := (x.J.trans x.energyMap).symm.trans (response_wait_without_lower R t)
    let v := x.energyMap u
    x.F.energy.graphBound (23/15) (responseUncoveredVector S C R₀ patch A v) P ∧
      ResponseReturnSeries x S (∑' i, W (responseRetainedVector S C R₀ patch A order v i)) P

/-- The error from dropping the low projection depends only on the
Hilbert norm of the entering column. -/
theorem response_upper_of_projection (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    (hInv : ResponseInverseMixed x S) {A : ℝ} (hA : 0 ≤ A) :
    ∃ D ≥ (0 : ℝ), ∀ (t : ℝ) (u : x.H.E) {P : ℝ}, ResponseHighProjection S R A t u P →
      ResponseCutMixedBound x S (x.J (response_wait_without_lower R t (x.J.symm u)))
        (D * (‖u‖ + P)) := by
  obtain ⟨C, hC, low⟩ := response_upper_high S hF h R hEnd hA
  obtain ⟨B, hB, inverse⟩ := response_upper_inverse_mixed S hF h R hEnd hInv
  obtain ⟨K, hK, series⟩ := response_retained_upper_mixed S hF
  let D := B + K
  have hD : 1 ≤ D := hK.trans (le_add_of_nonneg_left hB)
  refine ⟨C * D, mul_nonneg hC (zero_le_one.trans hD), ?_⟩
  intro t u P hp
  obtain ⟨a,b,patch,order,high,retained⟩ := hp
  have hP : 0 ≤ P := by
    obtain ⟨y,_,hy⟩ := high
    exact (norm_nonneg _).trans hy
  have hpD : P ≤ ‖u‖ + P := le_add_of_nonneg_left (norm_nonneg _)
  have hd := zero_le_one.trans hD
  rw [mul_assoc]
  refine low a b patch order t u ?_ ?_ ?_
  · exact (le_add_of_nonneg_right hP).trans (le_mul_of_one_le_left (by positivity) hD)
  · exact ResponseCutMixedBound.mono (inverse t _ high)
      (mul_le_mul (le_add_of_nonneg_right (zero_le_one.trans hK)) hpD hP hd)
  · exact ResponseCutMixedBound.mono (series retained)
      (mul_le_mul (le_add_of_nonneg_left hB) hpD hP hd)

/-- The two high projections on a first generator column and on the
subsequent literal probe increments. The spectral floor applies only
to the original laboratory input. -/
def ResponseUpperRows (w : Field x) (S : Sectors x.H) (s : TestsAtMarks)
    (R : RadialProduct.Data p collision f) (δ : ℝ) : Prop :=
  ∀ T ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ), ∃ K ≥ (0 : ℝ), ∀ L : ℝ, 1 ≤ L →
    ∀ v ∈ responseFiniteBands x.F.energy, (∀ᵐ r ∂x.F.energy.law v, L^δ ≤ r) →
    ∀ y, Graph (x.F.energy.power (46/15)) v y →
      let letters := s.flatMap (responseActualMarkLetters w L)
      let P := K * L^(23/15 : ℝ) * ‖y‖
      ∀ (front rear : List (ResponseLetter x)) (g : Amp),
        letters = front ++ Sum.inr g :: rear → ∀ z,
        Graph (w.Φ g).operator (responseWordUnitary w 0 rear v) z →
        (∀ t : ℝ, |t| ≤ T * L → ResponseHighProjection S R A t z P) ∧
          (∀ (pre suffix : List (ResponseLetter x)) (U : Unitary x.H x.H),
            front = pre ++ Sum.inl U :: suffix →
            (∃ b ∈ s.map Prod.snd, U = w.W (responseProbe L (amplitude c.hbar b))) →
            ∀ t : ℝ, |t| ≤ T * L → ResponseHighProjection S R A t
              (U (responseWordUnitary w 0 suffix z) - responseWordUnitary w 0 suffix z) P)

theorem response_upper_of_rows (w : Field x) (a : Shear c) (S : Sectors x.H)
    (B : WhiteBasis) (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    (h : Assigned x f) (R : RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    (hInv : ResponseInverseMixed x S) (s : TestsAtMarks) {δ : ℝ}
    (hRows : ResponseUpperRows w S s R δ) : ResponseUpperReturns w S s R δ := by
  intro T hT
  obtain ⟨A,hA,K,hK,rows⟩ := hRows T hT
  obtain ⟨D,hD,high⟩ := response_upper_of_projection S hF h R hEnd hInv hA
  obtain ⟨C,hC,absorb⟩ := response_upper_absorb w a S B hx hF h R hEnd s hD hK
  refine ⟨D * (2*C + K), by positivity, ?_⟩
  intro L hL v hv hSupport y hy letters M wait front rear g hSplit z hz
  obtain ⟨gen,inc⟩ := rows L hL v hv hSupport y hy front rear g hSplit z hz
  have hL₀ := zero_le_one.trans hL
  have hvN : ‖responseWordUnitary w 0 rear v‖ ≤ ‖y‖ := by
    rw [LinearIsometryEquiv.norm_map]
    exact powerExpansive (freeOrbit x.F c.quantum).positive (by norm_num) hy
  have hg : Sum.inr g ∈ letters := by
    rw [hSplit]
    exact List.mem_append_right _ List.mem_cons_self
  have hZero : |(0 : ℝ)| ≤ T * L := by rw [abs_zero]; positivity
  have hzN := absorb hL g hg hvN hz (high 0 z (gen 0 hZero))
  have price (t : ℝ) (u : x.H.E) (hu : ‖u‖ ≤ 2 * ‖z‖)
      (hp : ResponseHighProjection S R A t u (K * L^(23/15 : ℝ) * ‖y‖)) :
      ResponseCutMixedBound x S (x.J (response_wait_without_lower R t (x.J.symm u))) M := by
    refine ResponseCutMixedBound.mono (high t u hp) ?_
    calc
      _ ≤ D * (2 * (C * L^(23/15 : ℝ) * ‖y‖) + K * L^(23/15 : ℝ) * ‖y‖) :=
        mul_le_mul_of_nonneg_left (add_le_add (hu.trans
          (mul_le_mul_of_nonneg_left hzN (by norm_num))) le_rfl) hD
      _ = M := by dsimp only [M]; ring
  refine ⟨fun t ht => price t z (by linarith only [norm_nonneg z]) (gen t ht), ?_⟩
  intro pre suffix U hFront hProbe t ht
  refine price t _ ?_ (inc pre suffix U hFront hProbe t ht)
  exact (norm_sub_le _ _).trans_eq (by simp only [LinearIsometryEquiv.norm_map, two_mul])

end QG.Scalar.Fields
