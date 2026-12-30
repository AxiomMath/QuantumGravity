import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingRegisteredCollisionWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCoreDefect
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperInverseWeight
import QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth

/-! The dual band estimate for the actual full collision generator. -/

noncomputable section

open Set MeasureTheory QG.Spectral
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical
open private upperNegativeSymbol_borel from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperInverseWeight
open private energy_number_commute from QG.Scalar.Scattering.UpperClock.Operators.UpperCellCompression
open private upper_count_weight_of_sectors inverseNumber_on_numberAt numberAt_norm_le_one
  from QG.Scalar.Fields.Returns.Outgoing.RareReturnOutgoingUpperCompressionWidth

variable {c : Constants} {x : Realized c} {p : Packets x} {A : CollisionData}

private theorem upper_negative_number_one_selfAdjoint (x : Realized c) :
    IsSelfAdjoint (radialNegativeWeight (radialNumber x) 0 1) := by
  change (radialNegativeWeight (radialNumber x) 0 1).adjoint = _
  rw [radialNegativeWeight, boundedAdj (radialNumber x) (upperNegativeSymbol_borel 0 1)]
  congr 1
  funext k
  simp [Pi.star_apply]

private theorem upper_negative_number_zero (x : Realized c) (v : x.H.E) :
    radialNegativeWeight (radialNumber x) 0 0 v = v := by
  change (radialNumber x).bounded _ v = v
  simp only [pow_zero, inv_one]
  exact boundedOne (radialNumber x) v

private theorem upper_negative_one_cancel (x : Realized c) {N : ℕ} {v : x.H.E}
    (hN : finiteCount x N v) :
    radialNegativeWeight (radialNumber x) 0 1 (radialClip (radialNumber x) 0 N 1 v) = v := by
  let F := radialNumber x
  let U := Set.Iic N
  have hU : MeasurableSet U := measurableSet_Iic
  have hP : F.P U v = v := by
    change (radialNumber x).P (Iic N) v = v
    rwa [radialNumber_P_Iic]
  have hmem : ∀ᵐ n ∂F.law v, n ∈ U := by
    have he : ∀ᵐ n ∂F.law (F.P U v), n ∈ U := by
      rw [projLaw F hU]
      exact ae_restrict_mem hU
    rwa [hP] at he
  let w (n : ℕ) : ℂ := (((1 + max 0 n : ℕ) : ℂ)^1)⁻¹
  have hw := upperNegativeSymbol_borel 0 1
  have hclip := radialClipSymbol_bb 0 N 1
  have he : (w * radialClipSymbol 0 N 1) =ᵐ[F.law v] (1 : ℕ → ℂ) := by
    filter_upwards [hmem] with n hn
    change n ≤ N at hn
    change w n * radialClipSymbol 0 N 1 n = 1
    simp only [w, radialClipSymbol, min_eq_right hn, zero_max, pow_one]
    apply inv_mul_cancel₀
    exact_mod_cast (show (1+n : ℕ) ≠ 0 by omega)
  change F.bounded w (F.bounded (radialClipSymbol 0 N 1) v) = v
  rw [boundedMul F hw hclip]
  exact graphUnique (graphBounded F (bbMul hw hclip) v)
    ((graphCongr F (g := (1 : ℕ → ℂ)) (bbMul hw hclip).1 measurable_const he).mpr
      (by simpa only [boundedOne] using graphBounded F (bbOne : IsBoundedBorel (1 : ℕ → ℂ)) v))

/-- The ordinary order-one band bound is the dual of the zeroth-to-first
inverse-occupation estimate. The number cutoff affects only the bounded
symbol used to express the incident positive order. -/
theorem exists_installed_fullCollision_clipped_number (h : FullCollisionCoreBounds p A)
    (hr : OrdinaryBandReserve p A) :
    ∃ C > (0 : ℝ), ∃ B : ℝ → ℝ, ∀ D ≥ (0 : ℝ),
      0 ≤ B D ∧ B D ≤ C * Real.exp (C * (1+D)^2) ∧
      ∀ (N : ℕ) (v y : h.fullSignedRealization.H.E),
        boundedEnergy h.fullSignedRealization D v → finiteCount h.fullSignedRealization N v →
        Graph h.fullSignedRealization.K.operator v y →
        ‖y‖ ≤ B D * ‖radialClip (radialNumber h.fullSignedRealization) 0 N 1 v‖ := by
  obtain ⟨C, hC, B, hB⟩ := exists_installed_fullCollision_inverse_number h hr 0
  refine ⟨C, hC, B, fun D hD => ?_⟩
  obtain ⟨hB₀, hGrowth, hInv⟩ := hB D hD
  refine ⟨hB₀, hGrowth, fun N v y hv hn hy => ?_⟩
  let a := h.fullSignedRealization
  let P := a.F.energy.P (Iic D)
  let W := radialNegativeWeight (radialNumber a) 0 1
  let v₁ := radialClip (radialNumber a) 0 N 1 v
  have hI : MeasurableSet (Iic D) := measurableSet_Iic
  have hp : IsStarProjection P := ⟨(a.F.energy.inter _ _ hI hI).symm.trans
    (congrArg a.F.energy.P (inter_self _)), a.F.energy.symm _ hI⟩
  have hgv {u z : a.H.E} (hu : Graph a.K.operator u z) : Graph a.K.operator (P u) (P z) := by
    change Graph a.K.operator (a.F.energy.P (Iic D) u) (a.F.energy.P (Iic D) z)
    rw [a.F.totalEnergy _ hI]
    exact generator_charge h.fullSignedRealization_generator (measurable_fst hI) hu
  have hPy : P y = y := graphUnique (show Graph a.K.operator v (P y) from
    (show P v = v from hv) ▸ hgv hy) hy
  have hCore (w : a.H.E) (hw : w ∈ collisionCore a) :
      ‖⟪w, y⟫_ℂ‖ ≤ (B D * ‖v₁‖) * ‖w‖ := by
    obtain ⟨M, E, hE, hN⟩ := hw
    have hPW : boundedEnergy a D (P w) :=
      DFunLike.congr_fun hp.isIdempotentElem.eq w
    have hPN : finiteCount a M (P w) := by
      have hc := energy_number_commute a hI (measurableSet_Iic (a := (M : ℝ)))
      exact (DFunLike.congr_fun hc.symm.eq w).trans (congrArg P hN)
    let q : a.K.operator.domain := ⟨P w, h.fullSignedRealization_generator.1 ⟨M, D, hPW, hPN⟩⟩
    let z := a.K.operator q
    have hz : Graph a.K.operator (P w) z := ⟨q.property, rfl⟩
    have hzw := hInv M (P w) z hPW hPN hz
    rw [upper_negative_number_zero a (P w)] at hzw
    have hNorm : ‖P w‖ ≤ ‖w‖ :=
      (P.le_opNorm w).trans ((mul_le_mul_of_nonneg_right hp.norm_le (norm_nonneg _)).trans_eq (one_mul _))
    have hWv : W v₁ = v := upper_negative_one_cancel a hn
    have h₁ : ⟪w, y⟫_ℂ = ⟪P w, y⟫_ℂ := by
      have hpair := P.adjoint_inner_right w y
      rw [hp.isSelfAdjoint.adjoint_eq, hPy] at hpair
      exact hpair
    have h₂ : ⟪P w, y⟫_ℂ = ⟪z, v⟫_ℂ :=
      (symmetricPair (realSymmetric a.K measurable_id) hz hy).symm
    have h₃ : ⟪z, v⟫_ℂ = ⟪W z, v₁⟫_ℂ := by
      have hpair := W.adjoint_inner_right z v₁
      have hAdj : W.adjoint = W := (upper_negative_number_one_selfAdjoint a).adjoint_eq
      rw [hAdj, hWv] at hpair
      exact hpair
    rw [h₁, h₂, h₃]
    calc
      _ ≤ ‖W z‖ * ‖v₁‖ := norm_inner_le_norm _ _
      _ ≤ (B D * ‖P w‖) * ‖v₁‖ := mul_le_mul_of_nonneg_right hzw (norm_nonneg _)
      _ ≤ (B D * ‖w‖) * ‖v₁‖ := by gcongr
      _ = _ := by ring
  let U : Set a.H.E := {w | ‖⟪w, y⟫_ℂ‖ ≤ (B D * ‖v₁‖) * ‖w‖}
  have hU : IsClosed U :=
    isClosed_le (continuous_id.inner continuous_const).norm (continuous_const.mul continuous_norm)
  have h := closure_minimal hCore hU (dense_collisionCore a y)
  change ‖⟪y, y⟫_ℂ‖ ≤ (B D * ‖v₁‖) * ‖y‖ at h
  rw [inner_self_eq_norm_sq_to_K, norm_pow] at h
  change ‖((‖y‖ : ℝ) : ℂ)‖ ^ 2 ≤ _ at h
  rw [Complex.norm_real, Real.norm_of_nonneg (norm_nonneg y), pow_two] at h
  rcases (norm_nonneg y).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg hB₀ (norm_nonneg _)
  · exact le_of_mul_le_mul_right h he

private theorem upper_weighted_clip_of_count_commutation
    (T : Op x.H) (a : ℝ) (ha : 0 ≤ a) (q N : ℕ)
    (ht : ∀ n, Commute T (CellFrame.numberAt x n))
    (hT : ∀ v, ‖T v‖ ≤ a * ‖x.F.number.bounded (closingInverseNumberSymbol (q+1)) v‖)
    (v : x.H.E) :
    ‖radialClip (radialNumber x) 0 N 1 (T v)‖ ≤
      a * ‖x.F.number.bounded (closingInverseNumberSymbol q) v‖ := by
  let C := radialClip (radialNumber x) 0 N 1
  let W := x.F.number.bounded (closingInverseNumberSymbol (q+1))
  have hC (n : ℕ) : Commute C (CellFrame.numberAt x n) := by
    change Commute C (x.F.number.P {(n : ℝ)})
    rw [← radialNumber_singleton]
    exact radialClip_commute_event _ 0 N 1 _
  change ‖(C*T) v‖ ≤ _
  refine upper_count_weight_of_sectors (C*T) q ha
    (fun n => (hC n).mul_left (ht n)) (fun n => ?_) v
  let Q := CellFrame.numberAt x n
  let b := 1 + (n : ℝ)
  have hb : 0 < b := by dsimp [b]; positivity
  have hbq : 0 < b^q := pow_pos hb _
  have hmult : ‖radialClipSymbol 0 N 1 n‖ ≤ b := by
    rw [radialClipSymbol_norm]
    simp only [zero_max, pow_one]
    dsimp only [b]
    exact_mod_cast (Nat.add_le_add_left (min_le_right N n) 1)
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg ha (inv_nonneg.mpr hbq.le))
    (fun w => ?_)
  have hEval (w : x.H.E) : C (Q w) = radialClipSymbol 0 N 1 n • Q w := by
    change C (x.F.number.P {(n : ℝ)} w) = radialClipSymbol 0 N 1 n • x.F.number.P {(n : ℝ)} w
    rw [← radialNumber_singleton]
    exact radialClip_singleton _ 0 N 1 n w
  have hW : Commute Q W :=
    bounded_commutes_of_events x.F.number Q
      (fun _ hs => projectionsCommute x.F.number (measurableSet_singleton (n : ℝ)) hs)
      (closingInverseNumberSymbol_borel (q+1))
  have hWeight : ‖W (Q w)‖ = (b^(q+1))⁻¹ * ‖Q w‖ := by
    rw [show W (Q w) = Q (W w) from DFunLike.congr_fun hW.symm.eq w]
    exact inverseNumber_on_numberAt x (q+1) n w
  have hQnorm : ‖Q w‖ ≤ ‖w‖ :=
    (Q.le_opNorm w).trans ((mul_le_mul_of_nonneg_right (numberAt_norm_le_one x n)
      (norm_nonneg _)).trans_eq (one_mul _))
  have he : T (Q w) = Q (T w) := DFunLike.congr_fun (ht n).eq w
  calc
    ‖((C*T)*Q) w‖ = ‖C (Q (T w))‖ := by change ‖C (T (Q w))‖ = _; rw [he]
    _ = ‖radialClipSymbol 0 N 1 n‖ * ‖T (Q w)‖ := by rw [hEval, norm_smul, ← he]
    _ ≤ b * (a * ((b^(q+1))⁻¹ * ‖Q w‖)) := by
      apply mul_le_mul hmult _ (norm_nonneg _) hb.le
      have h := hT (Q w)
      change ‖T (Q w)‖ ≤ a * ‖W (Q w)‖ at h
      rwa [hWeight] at h
    _ = a * (b^q)⁻¹ * ‖Q w‖ := by
      rw [pow_succ, mul_inv]
      field_simp [hb.ne', hbq.ne']
    _ ≤ a * (b^q)⁻¹ * ‖w‖ :=
      mul_le_mul_of_nonneg_left hQnorm (mul_nonneg ha (inv_nonneg.mpr hbq.le))

end QG.Scalar.Fields
