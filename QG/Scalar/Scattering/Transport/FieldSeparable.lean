import QG.Scalar.Scattering.Transport.FieldFamilies
import QG.Scalar.Scattering.Transport.FieldRadialAction
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! A countable family of uniform approximants to finite field phase families. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Scattering

open ScalarModel Boson

open private fieldSectorCoordinates from QG.Scalar.Scattering.Transport.FieldSectorPhase

private abbrev FieldCoefficients (N : ℕ) :=
  (k : Fin (N + 1)) → Spins k.val → SignedPhasePartition k.val → Fields.SpinWave k.val

private def fieldSynthesis {c : Constants} (x : Realized c) {N : ℕ}
    (a : FieldCoefficients N) (t : ℝ) : x.H.E :=
  ∑ k : Fin (N + 1), ∑ i : Spins k.val, ∑ π : SignedPhasePartition k.val,
    (Fields.spinCoord (fieldSectorCoordinates x) k.val i).adjoint
      (fieldPacketPhase volume c measurable_id π t (a k i π))

private theorem fieldSynthesis_exists {c : Constants} (x : Realized c) (u : fieldFamilies x) :
    ∃ (N : ℕ) (a : FieldCoefficients N), fieldSynthesis x a = u.val := by
  classical
  obtain ⟨⟨N, hN⟩, hphase⟩ := fieldFamilies_wave u.property
  choose f hf hs hw using hphase
  let a : FieldCoefficients N := fun k i π => (hf k.val π i).toLp (fun q => f k.val π q i)
  let S := fieldSectorCoordinates x
  let U (k : Fin (N + 1)) (i : Spins k.val) (π : SignedPhasePartition k.val) (t : ℝ) :=
    fieldPacketPhase volume c measurable_id π t (a k i π)
  have hcoord (k : Fin (N + 1)) (i : Spins k.val) (t : ℝ) :
      Fields.spinCoord S k.val i (u.val t) = ∑ π, U k i π t := by
    have hterm (π : SignedPhasePartition k.val) :
        ⇑(U k i π t) =ᵐ[volume] fun q => signedPhaseFactor c π t q * f k.val π q i := by
      refine (fieldPacketPhase_ae volume c measurable_id π t (a k i π)).trans ?_
      exact (hf k.val π i).coeFn_toLp.mono fun q hq =>
        congrArg (signedPhaseFactor c π t q * ·) hq
    apply Lp.ext
    filter_upwards [Fields.spinCoord_ae S (u.val t) i, hw k.val t,
      Lp.coeFn_fun_finsetSum Finset.univ (fun π => U k i π t), ae_all_iff.mpr hterm]
      with q hc hq hsum hterms
    change _ = x.F.wave k.val (u.val t) q i at hc
    rw [hc, congrFun hq i, hsum]
    exact Finset.sum_congr rfl (fun π _ => (hterms π).symm)
  refine ⟨N, a, ?_⟩
  funext t
  apply ext_inner_left ℂ
  intro v
  have hfinite :
      ⟪v, u.val t⟫_ℂ = ∑ k : Fin (N + 1), sectorInner (S.wave k.val v) (S.wave k.val (u.val t)) := by
    rw [Fin.sum_univ_eq_sum_range (fun k => sectorInner (S.wave k v) (S.wave k (u.val t))),
      ← (S.inner v (u.val t)).tsum_eq, tsum_eq_sum (s := Finset.range (N + 1))]
    intro k hk
    have hNk : N < k := by simpa only [Finset.mem_range, not_lt, Nat.succ_le_iff] using hk
    rw [sectorInner_congr EventuallyEq.rfl (show S.wave k (u.val t) =ᵐ[volume] 0 from hN k hNk t)]
    simp [sectorInner]
  rw [hfinite]
  simp only [fieldSynthesis, inner_sum, ContinuousLinearMap.adjoint_inner_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fields.sector_pairing]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hcoord, inner_sum]

private def fieldSynthesisBound {c : Constants} (x : Realized c) (N : ℕ) : ℝ :=
  ∑ k : Fin (N + 1), ∑ i : Spins k.val, ∑ _ : SignedPhasePartition k.val,
    ‖(Fields.spinCoord (fieldSectorCoordinates x) k.val i).adjoint‖

private theorem fieldSynthesisBound_nonneg {c : Constants} (x : Realized c) (N : ℕ) :
    0 ≤ fieldSynthesisBound x N :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => norm_nonneg _

private theorem fieldSynthesis_dist {c : Constants} (x : Realized c) {N : ℕ}
    (a b : FieldCoefficients N) (t : ℝ) :
    ‖fieldSynthesis x a t - fieldSynthesis x b t‖ ≤ fieldSynthesisBound x N * dist a b := by
  let S := fieldSectorCoordinates x
  let T (k : Fin (N + 1)) (i : Spins k.val) := (Fields.spinCoord S k.val i).adjoint
  let U (k : Fin (N + 1)) (π : SignedPhasePartition k.val) :=
    fieldPacketPhase volume c measurable_id π t
  have hentry (k : Fin (N + 1)) (i : Spins k.val) (π : SignedPhasePartition k.val) :
      ‖T k i (U k π (a k i π - b k i π))‖ ≤ ‖T k i‖ * ‖a - b‖ := by
    apply (ContinuousLinearMap.le_opNorm (T k i) _).trans
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    simpa only [LinearIsometryEquiv.norm_map, Pi.sub_apply] using
      (norm_le_pi_norm ((a - b) k i) π).trans
        ((norm_le_pi_norm ((a - b) k) i).trans (norm_le_pi_norm (a - b) k))
  change ‖(∑ k, ∑ i, ∑ π, T k i (U k π (a k i π))) -
    (∑ k, ∑ i, ∑ π, T k i (U k π (b k i π)))‖ ≤ _
  simp only [← Finset.sum_sub_distrib, ← map_sub]
  calc
    _ ≤ ∑ k, ∑ i, ∑ π, ‖T k i‖ * ‖a - b‖ :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun π _ => hentry k i π)))
    _ = _ := by simp only [fieldSynthesisBound, T, S, dist_eq_norm, Finset.sum_mul]

private abbrev FieldFamilyCoefficients {c : Constants} (x : Realized c) (N : ℕ) :=
  {a : FieldCoefficients N // fieldSynthesis x a ∈ fieldFamilies x}

/-- A single countable subset approximates each finite field family in
physical Hilbert norm, uniformly over every real date. -/
theorem fieldFamilies_separable {c : Constants} (x : Realized c) :
    ∃ S : Set (fieldFamilies x), S.Countable ∧ ∀ u : fieldFamilies x, ∀ ε : ℝ, 0 < ε →
      ∃ v ∈ S, ∀ t, ‖u.val t - v.val t‖ ≤ ε := by
  classical
  let : ∀ k : ℕ, SecondCountableTopology (Fields.SpinWave k) := fun k => by
    let : IsSeparable (volume : Measure (Shell k)) := isSeparable_of_sigmaFinite _
    let : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨by simp⟩
    exact Lp.SecondCountableTopology
  let A (N : ℕ) := FieldFamilyCoefficients x N
  have hA (N : ℕ) : TopologicalSpace.SeparableSpace (A N) := by
    change TopologicalSpace.SeparableSpace
      {a : FieldCoefficients N // fieldSynthesis x a ∈ fieldFamilies x}
    exact Topology.IsEmbedding.subtypeVal.separableSpace
  have hsets (N : ℕ) : ∃ D : Set (A N), D.Countable ∧ Dense D := by
    let := hA N
    exact TopologicalSpace.exists_countable_dense _
  choose D hD hd using hsets
  let lift (N : ℕ) (a : A N) : fieldFamilies x := ⟨fieldSynthesis x a.val, a.property⟩
  let S := ⋃ N, lift N '' D N
  refine ⟨S, Set.countable_iUnion fun N => (hD N).image _, ?_⟩
  intro u ε hε
  obtain ⟨N, a, ha⟩ := fieldSynthesis_exists x u
  let a' : A N := ⟨a, ha.symm ▸ u.property⟩
  let C := fieldSynthesisBound x N
  have hC : 0 ≤ C := fieldSynthesisBound_nonneg x N
  have hden : 0 < C + 1 := by linarith
  obtain ⟨b, hb, hdist⟩ := (hd N).exists_dist_lt a' (div_pos hε hden)
  have hd' : dist a b.val < ε / (C + 1) := hdist
  refine ⟨lift N b, Set.mem_iUnion.mpr ⟨N, b, hb, rfl⟩, fun t => ?_⟩
  change ‖u.val t - fieldSynthesis x b.val t‖ ≤ ε
  rw [← ha]
  calc
    _ ≤ C * dist a b.val := fieldSynthesis_dist x a b.val t
    _ ≤ (C + 1) * dist a b.val :=
      mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg
    _ ≤ ε := by
      have h := (lt_div_iff₀ hden).mp hd'
      simpa only [mul_comm] using h.le

end QG.Scalar.Scattering
