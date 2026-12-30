import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialBlockResolution
import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointSpectrum

/-! Borel endpoint moves on the coarse rows and the canonical inactive summand. -/

noncomputable section
open Set MeasureTheory QG.ScalarModel QG.Recognition QG.Spectral QG.Canonical
open scoped Classical

namespace QG.Scalar.Scattering

open QG.Scalar.Binding
open FixedSpectrumAssembly (restrictOp restrictOp_projection coordinates_restrictOp)
open SpectralBlockSum (blockSpectrum blockSpectrum_cut)
open BoundedBlockSpectrum (boundedSpectrum)
open private exists_splicedSpectrum from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialJointSpectrum
open private active_commutes_charge from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialReserveDecision

private def raiseTrialEnergy (b : ℝ) (p : Four) : ℝ :=
  if p.1 < b ∧ ‖p.2‖ < b then b else p.1

/-- For an initial block use `none` for the lower boundary. Keep spatial
momentum fixed, move the upper tail to `d - exp (-d)` and, on later rows,
raise low energy only where the momentum norm is below the lower endpoint.
The fitted event takes the maximum after these two moves. -/
def roundedTrialCharge (lower : Option ℝ) (d : ℝ) (p : Four) : Four :=
  (if d ≤ p.1 then d - Real.exp (-d)
    else lower.elim p.1 (fun b => raiseTrialEnergy b p), p.2)

theorem measurable_roundedTrialCharge (lower : Option ℝ) (d : ℝ) :
    Measurable (roundedTrialCharge lower d) := by
  apply Measurable.prodMk _ measurable_snd
  apply Measurable.ite (measurableSet_le measurable_const measurable_fst) measurable_const
  cases lower with
  | none => exact measurable_fst
  | some b =>
    exact Measurable.ite
      ((measurableSet_lt measurable_fst measurable_const).inter
        (measurableSet_lt measurable_snd.norm measurable_const))
      measurable_const measurable_fst

/-- The fitted maximum stays in the initial block whenever the spatial
momentum lies below its upper boundary. -/
theorem roundedTrialCharge_initial_band {d : ℝ} {p : Four} (hp : ‖p.2‖ < d) :
    max (roundedTrialCharge none d p).1 ‖p.2‖ ∈ Ico 0 d := by
  refine ⟨(norm_nonneg _).trans (le_max_right _ _), max_lt_iff.mpr ⟨?_, hp⟩⟩
  change (if d ≤ p.1 then d - Real.exp (-d) else p.1) < d
  split_ifs with h
  · exact sub_lt_self _ (Real.exp_pos _)
  · exact lt_of_not_ge h

/-- On a later block the lower repair and the momentum maximum place
the fitted value in the intended half-open coarse band. -/
theorem roundedTrialCharge_later_band {b d : ℝ} {p : Four} (hp : ‖p.2‖ < d)
    (hb : b ≤ d - Real.exp (-d)) :
    max (roundedTrialCharge (some b) d p).1 ‖p.2‖ ∈ Ico b d := by
  have hcap : d - Real.exp (-d) < d := sub_lt_self _ (Real.exp_pos _)
  change max (if d ≤ p.1 then d - Real.exp (-d)
    else if p.1 < b ∧ ‖p.2‖ < b then b else p.1) ‖p.2‖ ∈ Ico b d
  split_ifs with hd hl
  · exact ⟨hb.trans (le_max_left _ _), max_lt_iff.mpr ⟨hcap, hp⟩⟩
  · exact ⟨le_max_left _ _, max_lt_iff.mpr ⟨hb.trans_lt hcap, hp⟩⟩
  · exact ⟨le_of_not_gt fun h => hl (max_lt_iff.mp h), max_lt_iff.mpr ⟨lt_of_not_ge hd, hp⟩⟩

/-- The clipping on row zero and the adjacent coarse cells, indexed by
their upper endpoints `d`. -/
def coarseRowTrialCharge (d : ℕ → ℝ) : ℕ → Four → Four
  | 0 => roundedTrialCharge none (d 0)
  | n + 1 => roundedTrialCharge (some (d n)) (d (n + 1))

theorem measurable_coarseRowTrialCharge (d : ℕ → ℝ) (i : ℕ) :
    Measurable (coarseRowTrialCharge d i) := by
  cases i <;> exact measurable_roundedTrialCharge _ _

private theorem coarseRowTrialCharge_snd (d : ℕ → ℝ) (i : ℕ) (p : Four) :
    (coarseRowTrialCharge d i p).2 = p.2 := by
  cases i <;> rfl

private def rowCharge (d : ℕ → ℝ) : Option ℕ → Four → Four
  | none => id
  | some i => coarseRowTrialCharge d i

private theorem rowCharge_measurable (d : ℕ → ℝ) (i : Option ℕ) :
    Measurable (rowCharge d i) := by
  cases i with
  | none => exact measurable_id
  | some i => exact measurable_coarseRowTrialCharge d i

private theorem rowCharge_snd (d : ℕ → ℝ) (i : Option ℕ) (p : Four) :
    (rowCharge d i p).2 = p.2 := by
  cases i with
  | none => rfl
  | some i => exact coarseRowTrialCharge_snd d i p

variable {c : Constants} (x : Realized c)
variable {W : RadialDelay.Windows} {a : ℝ} {m : ℕ} (A : CellRegion.Data x W a m)

set_option maxHeartbeats 900000 in
/-- Assemble bounded second-block energy operators on the specified coarse rows.
The installed four-charge keeps the exact free spatial marginal and agrees
with the full free four-charge on the inactive summand. On every active row,
a measurable decision is the corresponding preimage under the exact endpoint
moves in the joint resolution of the *unclipped* energy and momentum. -/
theorem exists_roundedTrialSpectrum (D : FixedRowHilbertSum x.H) (d : ℕ → ℝ)
    (T : ∀ i : Option ℕ, Op (D.block i)) (hT : ∀ i, IsSelfAdjoint (T i))
    (hRowA : ∀ i, Commute (D.projection i) A.active)
    (hRowP : ∀ i B, MeasurableSet B →
      Commute (D.projection i) (x.F.charge.P (Prod.snd ⁻¹' B)))
    (hTA : ∀ i, Commute (T i) (restrictOp D A.active i (hRowA i)))
    (hTP : ∀ i B (hB : MeasurableSet B),
      Commute (T i) (restrictOp D (x.F.charge.P (Prod.snd ⁻¹' B)) i (hRowP i B hB))) :
    ∃ J : Spectral x.H Four, ∃ R : ∀ i : Option ℕ, Spectral (D.block i) Four,
      (∀ B : Set Space3, MeasurableSet B →
        J.P (Prod.snd ⁻¹' B) = x.F.charge.P (Prod.snd ⁻¹' B)) ∧
      (∀ B, MeasurableSet B → Commute A.active (J.P B)) ∧
      (∀ B, MeasurableSet B →
        J.P B * (1 - A.active) = x.F.charge.P B * (1 - A.active)) ∧
      (∀ i U, MeasurableSet U → (R i).P (Prod.fst ⁻¹' U) = (boundedSpectrum (T i) (hT i)).P U) ∧
      (∀ i B (hB : MeasurableSet B), (R i).P (Prod.snd ⁻¹' B) =
        restrictOp D (x.F.charge.P (Prod.snd ⁻¹' B)) i (hRowP i B hB)) ∧
      (∀ i : ℕ, ∀ B, MeasurableSet B → ∀ v,
        D.coordinates (J.P B (A.active v)) (some i) =
          (R (some i)).P (coarseRowTrialCharge d i ⁻¹' B) (D.coordinates (A.active v) (some i))) := by
  let M := (marginal x.F.charge measurable_snd).spectral
  let Q := A.active
  have hQ : IsStarProjection Q := ⟨A.projection.2, A.projection.1⟩
  have hFree (B : Set Four) (hB : MeasurableSet B) : Commute Q (x.F.charge.P B) :=
    active_commutes_charge x A hB
  have hRows (i : Option ℕ) := exists_trialRowJoint D M i (hRowP i) (T i) (hT i) (hTP i)
  choose R hRE hRP hReduce using hRows
  let C (i : Option ℕ) := (marginal (R i) (rowCharge_measurable d i)).spectral
  let S := blockSpectrum D.coordinates C
  have hSM (B : Set Space3) (hB : MeasurableSet B) : S.P (Prod.snd ⁻¹' B) = M.P B := by
    apply ContinuousLinearMap.ext
    intro v
    apply D.coordinates.injective
    apply lp.ext
    funext i
    have he : rowCharge d i ⁻¹' (Prod.snd ⁻¹' B) = Prod.snd ⁻¹' B := by
      ext p
      simp only [mem_preimage, rowCharge_snd]
    change D.coordinates (S.P (Prod.snd ⁻¹' B) v) i = D.coordinates (M.P B v) i
    rw [blockSpectrum_cut D.coordinates C (measurable_snd hB), coordinates_restrictOp D (M.P B) i (hRowP i B hB)]
    change (R i).P (rowCharge d i ⁻¹' (Prod.snd ⁻¹' B)) (D.coordinates v i) = _
    rw [he, hRP i B hB]
  have hSR (B : Set Four) (hB : MeasurableSet B) : Commute Q (S.P B) := by
    show Q * S.P B = S.P B * Q
    apply ContinuousLinearMap.ext
    intro v
    apply D.coordinates.injective
    apply lp.ext
    funext i
    change D.coordinates (Q (S.P B v)) i = D.coordinates (S.P B (Q v)) i
    rw [coordinates_restrictOp _ _ _ (hRowA i), blockSpectrum_cut D.coordinates C hB,
      blockSpectrum_cut D.coordinates C hB, coordinates_restrictOp _ _ _ (hRowA i)]
    have h := hReduce i (restrictOp D Q i (hRowA i))
      (restrictOp_projection D Q hQ i (hRowA i)) (hTA i) (fun U hU => by
        apply ContinuousLinearMap.ext
        intro u
        apply Subtype.ext
        exact DFunLike.congr_fun (hFree _ (measurable_snd hU)).eq u.val)
      _ (rowCharge_measurable d i hB)
    exact DFunLike.congr_fun h.eq (D.coordinates v i)
  obtain ⟨J, hJ⟩ := exists_splicedSpectrum S x.F.charge Q hQ hSR hFree
  have hQA : Q * (1 - Q) = 0 := by
    rw [mul_sub, mul_one, hQ.isIdempotentElem.eq, sub_self]
  have hAQ : (1 - Q) * Q = 0 := by
    rw [sub_mul, one_mul, hQ.isIdempotentElem.eq, sub_self]
  refine ⟨J, R, ?_, ?_, ?_, hRE, hRP, ?_⟩
  · intro B hB
    rw [hJ, hSM B hB]
    change M.P B * Q + M.P B * (1 - Q) = M.P B
    rw [← mul_add, add_sub_cancel, mul_one]
  · intro B hB
    rw [hJ]
    exact ((hSR B hB).mul_right (Commute.refl Q)).add_right
      ((hFree B hB).mul_right ((Commute.one_right Q).sub_right (Commute.refl Q)))
  · intro B _
    rw [hJ, add_mul, mul_assoc, mul_assoc, hQA, hQ.one_sub.isIdempotentElem.eq, mul_zero, zero_add]
  · intro i B hB v
    have he : J.P B * Q = S.P B * Q := by
      rw [hJ, add_mul, mul_assoc, mul_assoc, hAQ, hQ.isIdempotentElem.eq, mul_zero, add_zero]
    change D.coordinates ((J.P B * Q) v) (some i) = _
    rw [he]
    exact blockSpectrum_cut D.coordinates C hB (Q v) (some i)

end QG.Scalar.Scattering
