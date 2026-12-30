import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredCollisionSize
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight

/-! The full signed collision graph loses one order between ordinary
inverse occupation norms on a fixed physical energy band. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Classical Topology

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

open private boundedSmul from QG.Spectral.Continuous
open private inverseClipSymbol_norm_le
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredNegativeWeight
open private number_sector_norm_sq_hasSum from QG.Scalar.Scattering.Collision.Occupation.PairEnergyCountBound
open private radialClipDecay from QG.Scalar.Scattering.Radial.RadialClipSumPointwise
open private radialClipRowBound radialClipRowBound_nonneg radialClipDecay_schur
  from QG.Scalar.Scattering.Radial.RadialClipSum
open private installedBounds from QG.Scalar.Scattering.Collision.Generators.FullSignedComparison

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem radialNegativeWeight_number_slice_norm (q n : ℕ) (v : x.H.E) :
    ‖(radialNumber x).P {n} (radialNegativeWeight (radialNumber x) 0 q v)‖ =
      (((n : ℝ)+1)^q)⁻¹ * ‖(radialNumber x).P {n} v‖ := by
  let F := radialNumber x
  let f (i : ℕ) := (((1+i : ℕ) : ℂ)^q)⁻¹
  have hb : IsBoundedBorel f := by
    refine ⟨measurable_of_countable _, 1, fun i => ?_⟩
    simpa only [f, radialClipSymbol, min_self, zero_max] using inverseClipSymbol_norm_le 0 i q i
  have hn := measurableSet_singleton n
  have hf : ind ({n} : Set ℕ) * f = f n • ind ({n} : Set ℕ) := by
    funext k
    by_cases hk : k = n <;> simp [ind, hk, mul_comm]
  change ‖F.P {n} (F.bounded f v)‖ = _
  rw [← boundedInd F hn, boundedMul F (indBB hn) hb, hf, boundedSmul F _ (indBB hn),
    boundedInd F hn, norm_smul]
  simp only [f, norm_inv, norm_pow, Complex.norm_natCast]
  simp only [Nat.cast_add, Nat.cast_one, add_comm]

private theorem inverse_number_jump (q n m : ℕ) :
    (((m : ℝ)+1)^(q+1))⁻¹ * ((n : ℝ)+1) * Real.exp (-((q : ℝ)+2) * |(n : ℝ)-m|) ≤
      (((n : ℝ)+1)^q)⁻¹ * radialClipDecay n m := by
  let a := (n : ℝ)+1
  let b := (m : ℝ)+1
  let δ := |(n : ℝ)-m|
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  have hδ : 0 ≤ δ := abs_nonneg _
  have hratio : a / b ≤ Real.exp δ := by
    calc
      _ ≤ 1 + δ := (div_le_iff₀ hb).2 (by
        have h := le_abs_self ((n : ℝ)-m)
        have hprod := mul_nonneg hδ (Nat.cast_nonneg (α := ℝ) m)
        dsimp only [a, b, δ] at *
        nlinarith only [h, hprod])
      _ ≤ _ := by simpa only [add_comm] using Real.add_one_le_exp δ
  have hp := pow_le_pow_left₀ (div_nonneg ha.le hb.le) hratio (q+1)
  rw [← Real.exp_nat_mul, Nat.cast_add, Nat.cast_one] at hp
  change (b^(q+1))⁻¹ * a * Real.exp (-((q : ℝ)+2)*δ) ≤
    (a^q)⁻¹ * Real.exp (-δ/2)
  calc
    _ = (a/b)^(q+1) * (a^q)⁻¹ * Real.exp (-((q : ℝ)+2)*δ) := by
      rw [div_pow, pow_succ a q]
      field_simp [ha.ne', hb.ne']
    _ ≤ Real.exp (((q : ℝ)+1)*δ) * (a^q)⁻¹ * Real.exp (-((q : ℝ)+2)*δ) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hp (inv_nonneg.mpr (pow_nonneg ha.le _))) (Real.exp_nonneg _)
    _ = (a^q)⁻¹ * Real.exp (-δ) := by
      rw [mul_right_comm, ← Real.exp_add, show ((q : ℝ)+1)*δ + -((q : ℝ)+2)*δ = -δ by ring,
        mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
      (inv_nonneg.mpr (pow_nonneg ha.le _))

/-- A bounded-energy column of the original collision graph has one
inverse-count order of loss, estimated by the Schur constant for the
ordinary number entries. -/
theorem FullCollisionNumberEntryBound.inverse_number (g : GeneratorLaw p A true)
    {D B : ℝ} (hB : 0 ≤ B) (q : ℕ)
    (hMatrix : FullCollisionNumberEntryBound x D ((q : ℝ)+2) B)
    (N : ℕ) {v y : x.H.E} (hV : boundedEnergy x D v) (hN : finiteCount x N v)
    (hGraph : Graph x.K.operator v y) :
    ‖radialNegativeWeight (radialNumber x) 0 (q+1) y‖ ≤
      (B * (2 * (1 - Real.exp (-(1 / 2 : ℝ)))⁻¹)) *
        ‖radialNegativeWeight (radialNumber x) 0 q v‖ := by
  have hBL := mul_nonneg hB radialClipRowBound_nonneg
  let F := radialNumber x
  let W := radialNegativeWeight F 0 q
  let Y := radialNegativeWeight F 0 (q+1) y
  let s := Finset.range (N+1)
  let u (n : ℕ) := F.P {n} v
  let a (n : ℕ) := ‖F.P {n} (W v)‖
  let b (m : ℕ) := ‖F.P {m} Y‖
  have hSupport (n : ℕ) : boundedEnergy x D (u n) ∧ finiteCount x n (u n) :=
    radialNumber_singleton_support x n hV
  have hDomain (n : ℕ) : u n ∈ x.K.operator.domain :=
    g.1 ⟨n, D, hSupport n⟩
  let z (n : ℕ) := x.K.operator ⟨u n, hDomain n⟩
  have hz (n : ℕ) : Graph x.K.operator (u n) (z n) := ⟨hDomain n, rfl⟩
  have hvSum : v = ∑ n ∈ s, u n :=
    radialNat_eq_sum_singletons F N v (by rw [radialNumber_P_Iic]; exact hN)
  have hySum : y = ∑ n ∈ s, z n := by
    have hh := x.K.operator.graph.sum_mem (t := s) (fun n _ => graphMem.mp (hz n))
    have he : (∑ n ∈ s, (u n, z n)) = (∑ n ∈ s, u n, ∑ n ∈ s, z n) := by
      ext <;> simp only [Prod.fst_sum, Prod.snd_sum]
    rw [he, ← hvSum] at hh
    exact graphUnique hGraph (graphMem.mpr hh)
  have hEntry (n m : ℕ) : (((m : ℝ)+1)^(q+1))⁻¹ * ‖F.P {m} (z n)‖ ≤
      B * (radialClipDecay n m * a n) := by
    have hProj : x.F.number.P {(n : ℝ)} (u n) = u n := by
      rw [← radialNumber_singleton]
      change (F.P {n} * F.P {n}) v = _
      rw [← F.inter _ _ (measurableSet_singleton _) (measurableSet_singleton _), inter_self]
    have h := hMatrix.output_slice g hB n m (hSupport n).1 hProj (hz n)
    rw [← radialNumber_singleton] at h
    have hwm : 0 ≤ (((m : ℝ)+1)^(q+1))⁻¹ := by positivity
    rw [show a n = (((n : ℝ)+1)^q)⁻¹ * ‖u n‖ from radialNegativeWeight_number_slice_norm q n v]
    calc
      _ ≤ (((m : ℝ)+1)^(q+1))⁻¹ *
          (B * ((n : ℝ)+1) * Real.exp (-((q : ℝ)+2) * |(n : ℝ)-m|) * ‖u n‖) :=
        mul_le_mul_of_nonneg_left h hwm
      _ = B * ((((m : ℝ)+1)^(q+1))⁻¹ * ((n : ℝ)+1) *
          Real.exp (-((q : ℝ)+2) * |(n : ℝ)-m|) * ‖u n‖) := by ring
      _ ≤ _ := by
        rw [← mul_assoc (radialClipDecay n m)]
        rw [mul_comm (radialClipDecay n m)]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (inverse_number_jump q n m) (norm_nonneg _)) hB
  have hRow (m : ℕ) : b m ≤ B * ∑ n ∈ s, radialClipDecay n m * a n := by
    rw [show b m = (((m : ℝ)+1)^(q+1))⁻¹ * ‖F.P {m} y‖ from
      radialNegativeWeight_number_slice_norm (q+1) m y, hySum, map_sum]
    exact (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)).trans
      (by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_le_sum (fun n _ => hEntry n m))
  have hA : HasSum (fun n => (a n)^2) (‖W v‖^2) := by
    simpa only [a, F, radialNumber_singleton] using number_sector_norm_sq_hasSum (W v)
  have hASqrt : Real.sqrt (∑ n ∈ s, (a n)^2) ≤ ‖W v‖ := by
    rw [← Real.sqrt_sq (norm_nonneg (W v)), ← hA.tsum_eq]
    exact Real.sqrt_le_sqrt (hA.summable.sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have hFin (t : Finset ℕ) : (∑ m ∈ t, b m ^ 2) ≤
      (B * radialClipRowBound * ‖W v‖) * Real.sqrt (∑ m ∈ t, b m ^ 2) := by
    calc
      _ ≤ ∑ m ∈ t, (B * ∑ n ∈ s, radialClipDecay n m * a n) * b m := by
        exact Finset.sum_le_sum fun m _ => by
          rw [pow_two]
          exact mul_le_mul_of_nonneg_right (hRow m) (norm_nonneg _)
      _ = B * (∑ n ∈ s, ∑ m ∈ t, radialClipDecay n m * a n * b m) := by
        rw [Finset.sum_comm (s := s) (t := t)]
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ ≤ B * (radialClipRowBound * Real.sqrt (∑ n ∈ s, a n ^ 2) *
          Real.sqrt (∑ m ∈ t, b m ^ 2)) :=
        mul_le_mul_of_nonneg_left (radialClipDecay_schur s t a b) hB
      _ = (B * radialClipRowBound) * Real.sqrt (∑ n ∈ s, a n ^ 2) *
          Real.sqrt (∑ m ∈ t, b m ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hASqrt hBL)
        (Real.sqrt_nonneg _)
  have hY : HasSum (fun m => (b m)^2) (‖Y‖^2) := by
    simpa only [b, F, radialNumber_singleton] using number_sector_norm_sq_hasSum Y
  have hSq : ‖Y‖^2 ≤ (B * radialClipRowBound * ‖W v‖) * Real.sqrt (‖Y‖^2) :=
    le_of_tendsto_of_tendsto hY (tendsto_const_nhds.mul hY.sqrt) (Eventually.of_forall hFin)
  rw [Real.sqrt_sq (norm_nonneg Y), pow_two] at hSq
  change ‖Y‖ ≤ (B * radialClipRowBound) * ‖W v‖
  rcases (norm_nonneg Y).eq_or_lt with he | he
  · rw [← he]
    positivity
  · simpa only [mul_assoc] using le_of_mul_le_mul_right hSq he

/-- On every bounded laboratory energy band, the installed full collision
graph loses at most one ordinary inverse-count power. The band coefficient
has a quadratic-exponential majorant uniform in the energy cap. -/
theorem exists_installed_fullCollision_inverse_number (h : FullCollisionCoreBounds p A)
    (hr : OrdinaryBandReserve p A) (q : ℕ) :
    ∃ C > (0 : ℝ), ∃ B : ℝ → ℝ, ∀ D ≥ (0 : ℝ),
      0 ≤ B D ∧ B D ≤ C * Real.exp (C * (1+D)^2) ∧
      ∀ (N : ℕ) (v y : h.fullSignedRealization.H.E),
        boundedEnergy h.fullSignedRealization D v → finiteCount h.fullSignedRealization N v →
        Graph h.fullSignedRealization.K.operator v y →
        ‖radialNegativeWeight (radialNumber h.fullSignedRealization) 0 (q+1) y‖ ≤
          B D * ‖radialNegativeWeight (radialNumber h.fullSignedRealization) 0 q v‖ := by
  obtain ⟨C, hC, B, hB⟩ := exists_installed_fullCollisionNumberEntryBound h hr (q+1)
  let E := C * (1 + radialClipRowBound)
  have hL := radialClipRowBound_nonneg
  have hEC : C ≤ E := le_mul_of_one_le_right hC.le (by linarith)
  have hE : 0 < E := hC.trans_le hEC
  refine ⟨E, hE, fun D => B D * radialClipRowBound, fun D hD => ?_⟩
  obtain ⟨hB₀, hGrowth, hMatrix⟩ := hB D hD
  have he : B D * radialClipRowBound ≤ E * Real.exp (E * (1+D)^2) := by
    calc
      _ ≤ (C * Real.exp (C * (1+D)^2)) * radialClipRowBound :=
        mul_le_mul_of_nonneg_right hGrowth hL
      _ = (C * radialClipRowBound) * Real.exp (C * (1+D)^2) := by ring
      _ ≤ _ := by
        apply mul_le_mul
        · dsimp only [E]
          gcongr
          linarith
        · exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hEC (sq_nonneg _))
        · exact Real.exp_nonneg _
        · exact hE.le
  refine ⟨mul_nonneg hB₀ hL, he, fun N v y hv hn hy => ?_⟩
  have hθ : (((q+1 : ℕ) : ℝ) + 1) = (q : ℝ) + 2 := by push_cast; ring
  rw [hθ] at hMatrix
  exact hMatrix.inverse_number h.fullSignedRealization_generator hB₀ q N hv hn hy

end QG.Scalar.Scattering
