import QG.Scalar.Scattering.LowerClock.LiftCoreForm
import QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
import QG.Scalar.Fields.Occupation.LocalizerSum
import QG.Boson.Diagonal
import QG.Spectral.Powers

/-! Bounded occupation weights with a constant low-count region, and their
exact decomposition on the physical Fock occupation sectors. -/

noncomputable section
open Filter MeasureTheory Set ContinuousLinearMap
open scoped InnerProductSpace ComplexConjugate Classical

namespace QG.Scalar.Scattering
open ScalarModel Recognition QG.Spectral

open private liftSectors from QG.Scalar.Scattering.LowerClock.LiftCoreForm
open private jointEvent_empty from QG.Scalar.Scattering.UpperClock.Operators.UpperJointSpectralEvents
open private boundedSmul from QG.Spectral.Continuous

variable {H : Hilbert}

def radialClipSymbol (K L r k : ℕ) : ℂ :=
  ((1 + max K (min L k) : ℕ) : ℂ)^r

/-- An occupation power made constant below K and above the upper clip. -/
def radialClip (F : Spectral H ℕ) (K L r : ℕ) : Op H :=
  F.bounded (radialClipSymbol K L r)

theorem radialClipSymbol_norm (K L r k : ℕ) :
    ‖radialClipSymbol K L r k‖ = ((1 + max K (min L k) : ℕ) : ℝ)^r := by
  simp only [radialClipSymbol, norm_pow, Complex.norm_natCast]

theorem radialClipSymbol_bb (K L r : ℕ) : IsBoundedBorel (radialClipSymbol K L r) := by
  refine ⟨measurable_of_countable _, ((1 + max K L : ℕ) : ℝ)^r, fun k => ?_⟩
  rw [radialClipSymbol_norm]
  apply pow_le_pow_left₀ (Nat.cast_nonneg _)
  exact_mod_cast Nat.add_le_add_left (max_le_max_left K (min_le_left L k)) 1

theorem radialClip_selfAdjoint (F : Spectral H ℕ) (K L r : ℕ) :
    IsSelfAdjoint (radialClip F K L r) := by
  change (radialClip F K L r).adjoint = radialClip F K L r
  rw [radialClip, boundedAdj F (radialClipSymbol_bb K L r)]
  congr 1
  funext k
  simp [radialClipSymbol, Pi.star_apply]

theorem radialClip_norm_le (F : Spectral H ℕ) (K L r : ℕ) (v : H.E) :
    ‖v‖ ≤ ‖radialClip F K L r v‖ := by
  have hb := radialClipSymbol_bb K L r
  have hdom : ∀ a : ℕ, ‖(1 : ℕ → ℂ) a‖ ≤ 1 * ‖radialClipSymbol K L r a‖ := by
    intro a
    rw [Pi.one_apply, norm_one, one_mul, radialClipSymbol_norm]
    apply one_le_pow₀
    exact_mod_cast (Nat.le_add_right 1 (max K (min L a)))
  obtain ⟨w, hw, hnorm⟩ := graphOfDomination bbOne.1 hb.1 (graphBounded F hb v)
    zero_le_one (ae_of_all _ hdom)
  simpa only [graphUnique hw (graphOne F v), one_mul, radialClip] using hnorm

/-- The clipped multiplier only reads events whose membership is constant
throughout the low-count region. -/
theorem radialClip_commute (F : Spectral H ℕ) (K L r : ℕ) (T : Op H)
    (hT : ∀ B : Set ℕ, (∀ n ≤ K, n ∈ B ↔ 0 ∈ B) → Commute T (F.P B)) :
    Commute T (radialClip F K L r) := by
  let q (k : ℕ) : ℝ := (max K (min L k) : ℕ)
  have hq : Measurable q := measurable_of_countable _
  let f (e : ℝ) := radialClipSymbol 0 (max K L) r ⌊e⌋₊
  have hf : IsBoundedBorel f := by
    have hb := radialClipSymbol_bb 0 (max K L) r
    obtain ⟨C, hC⟩ := hb.2
    exact ⟨hb.1.comp Nat.measurable_floor, C, fun e => hC ⌊e⌋₊⟩
  have h := QG.Scalar.Fields.bounded_commutes_of_events (marginal F hq).spectral T
    (fun E _ => hT (q ⁻¹' E) (fun n hn => by
      change q n ∈ E ↔ q 0 ∈ E
      simp only [q, min_zero, max_zero, max_eq_left ((min_le_right L n).trans hn)])) hf
  have he : f ∘ q = radialClipSymbol K L r := by
    funext k
    have hk : max K (min L k) ≤ max K L := max_le_max_left K (min_le_left L k)
    simp only [Function.comp_apply, f, q, Nat.floor_natCast, radialClipSymbol,
      zero_max, min_eq_right hk]
  rwa [marginalBounded F hq hf, he] at h

/-- Every occupation projection commutes with the clipped multiplier. -/
theorem radialClip_commute_event (F : Spectral H ℕ) (K L r : ℕ) (B : Set ℕ) :
    Commute (radialClip F K L r) (F.P B) := by
  have hb : MeasurableSet B := (Set.to_countable B).measurableSet
  apply ContinuousLinearMap.ext
  intro v
  change radialClip F K L r (F.P B v) = F.P B (radialClip F K L r v)
  simp only [radialClip, ← boundedInd F hb]
  rw [boundedMul F (radialClipSymbol_bb K L r) (indBB hb),
    boundedMul F (indBB hb) (radialClipSymbol_bb K L r), mul_comm]

theorem radialClip_singleton (F : Spectral H ℕ) (K L r k : ℕ) (v : H.E) :
    radialClip F K L r (F.P {k} v) = radialClipSymbol K L r k • F.P {k} v := by
  have hk := measurableSet_singleton k
  unfold radialClip
  rw [← boundedInd F hk, boundedMul F (radialClipSymbol_bb K L r) (indBB hk)]
  have he : radialClipSymbol K L r * ind ({k} : Set ℕ) =
      radialClipSymbol K L r k • ind ({k} : Set ℕ) := by
    funext j
    by_cases hj : j = k <;> simp [ind, hj]
  rw [he, boundedSmul F _ (indBB hk)]

private theorem radialNat_singleton_inner (F : Spectral H ℕ) (v : H.E)
    {i j : ℕ} (hij : i ≠ j) : ⟪F.P {i} v,F.P {j} v⟫_ℂ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right, (F.symm _ (measurableSet_singleton i)).adjoint_eq]
  change ⟪v,(F.P {i} * F.P {j}) v⟫_ℂ = 0
  rw [← F.inter _ _ (measurableSet_singleton i) (measurableSet_singleton j)]
  have he : ({i} : Set ℕ) ∩ {j} = ∅ := by
    ext n
    simp only [mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
    exact fun ⟨hi,hj⟩ => hij (hi.symm.trans hj)
  rw [he, jointEvent_empty, zero_apply, inner_zero_right]

/-- A vector supported through occupation N is the finite sum of its
occupation slices. -/
theorem radialNat_eq_sum_singletons (F : Spectral H ℕ) (N : ℕ) (v : H.E)
    (hv : F.P (Iic N) v = v) : v = ∑ k ∈ Finset.range (N+1), F.P {k} v := by
  let D (k : ℕ) : Set ℕ := if k ≤ N then {k} else ∅
  have hD (k : ℕ) : MeasurableSet (D k) := (Set.to_countable _).measurableSet
  have hdisj : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    by_cases hi : i ≤ N <;> by_cases hj : j ≤ N <;> simp [D, hi, hj, hij]
  have hU : (⋃ k, D k) = Iic N := by
    ext j
    constructor
    · intro h
      obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases hk' : k ≤ N
      · have hjk : j = k := by simpa [D, hk'] using hk
        exact mem_Iic.mpr (hjk.symm ▸ hk')
      · simp [D, hk'] at hk
    · intro hj
      exact mem_iUnion.mpr ⟨j, by simp [D, mem_Iic.mp hj]⟩
  have hs := F.add D hD hdisj v
  rw [hU, hv] at hs
  calc
    v = ∑' k, F.P (D k) v := hs.tsum_eq.symm
    _ = ∑ k ∈ Finset.range (N+1), F.P {k} v := by
      rw [tsum_eq_sum (s := Finset.range (N+1))]
      · apply Finset.sum_congr rfl
        intro k hk
        change F.P (if k ≤ N then {k} else ∅) v = _
        rw [ite_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
      · intro k hk
        have hn : ¬ k ≤ N := fun h => hk (Finset.mem_range.mpr (Nat.lt_succ_iff.mpr h))
        change F.P (if k ≤ N then {k} else ∅) v = 0
        rw [ite_eq_right hn, jointEvent_empty, zero_apply]

theorem radialClip_sum (F : Spectral H ℕ) (K L r N : ℕ) (v : H.E)
    (hv : F.P (Iic N) v = v) :
    radialClip F K L r v =
      ∑ k ∈ Finset.range (N+1), radialClipSymbol K L r k • F.P {k} v := by
  conv_lhs => rw [radialNat_eq_sum_singletons F N v hv]
  simp only [map_sum, radialClip_singleton]

theorem radialNat_norm_sq_sum (F : Spectral H ℕ) (N : ℕ) (v : H.E)
    (hv : F.P (Iic N) v = v) : ‖v‖^2 = ∑ k ∈ Finset.range (N+1), ‖F.P {k} v‖^2 := by
  conv_lhs => rw [radialNat_eq_sum_singletons F N v hv]
  simp only [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ), sum_inner, inner_sum, map_sum]
  exact Finset.sum_congr rfl fun j hj =>
    Finset.sum_eq_single_of_mem j hj fun i _ hij => by
      rw [radialNat_singleton_inner F v hij, map_zero]

theorem radialClip_norm_sq_sum (F : Spectral H ℕ) (K L r N : ℕ) (v : H.E)
    (hv : F.P (Iic N) v = v) :
    ‖radialClip F K L r v‖^2 =
      ∑ k ∈ Finset.range (N+1), ((1 + max K (min L k) : ℕ) : ℝ)^(2*r) * ‖F.P {k} v‖^2 := by
  have hcomm (B : Set ℕ) : F.P B (radialClip F K L r v) = radialClip F K L r (F.P B v) :=
    DFunLike.congr_fun (radialClip_commute_event F K L r B).symm.eq v
  rw [radialNat_norm_sq_sum F N _ (by rw [hcomm, hv])]
  apply Finset.sum_congr rfl
  intro k _
  rw [hcomm, radialClip_singleton, norm_smul, mul_pow, radialClipSymbol_norm, ← pow_mul, Nat.mul_comm r]

private def radialNumberObservable : Boson.ShellObservable ℕ where
  value n := fun _ => n
  measurable _ := measurable_const
  perm _ _ _ := rfl

/-- The physical Fock occupation resolution with natural-valued labels. -/
def radialNumber {c : Constants} (x : Realized c) : Spectral x.H ℕ :=
  radialNumberObservable.spectral (liftSectors x)

theorem radialNumber_P_wave {c : Constants} (x : Realized c) (B : Set ℕ)
    (n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n ((radialNumber x).P B v) k =
      if n ∈ B then x.F.wave n v k else 0 :=
  radialNumberObservable.spectral_event (liftSectors x) B (Set.to_countable B).measurableSet n v

theorem radialClip_wave {c : Constants} (x : Realized c) (K L r n : ℕ) (v : x.H.E) :
    ∀ᵐ k ∂volume, x.F.wave n (radialClip (radialNumber x) K L r v) k =
      radialClipSymbol K L r n • x.F.wave n v k :=
  radialNumberObservable.spectral_bounded (liftSectors x) (radialClipSymbol_bb K L r) n v

theorem radialNumber_P_preimage {c : Constants} (x : Realized c) {B : Set ℝ}
    (hB : MeasurableSet B) :
    (radialNumber x).P ((fun n : ℕ => (n : ℝ)) ⁻¹' B) = x.F.number.P B := by
  apply ContinuousLinearMap.ext
  intro v
  apply wave_extensionality x.F
  intro n
  filter_upwards [radialNumber_P_wave x ((fun n : ℕ => (n : ℝ)) ⁻¹' B) n v,
    x.F.count B hB n v] with k h₁ h₂
  exact h₁.trans h₂.symm

theorem radialNumber_P_eq {c : Constants} (x : Realized c) (B : Set ℕ) :
    (radialNumber x).P B = x.F.number.P ((fun n : ℕ => (n : ℝ)) '' B) := by
  have hm : MeasurableSet ((fun n : ℕ => (n : ℝ)) '' B) :=
    ((Set.to_countable B).image _).measurableSet
  have h := radialNumber_P_preimage x hm
  rwa [Set.preimage_image_eq _ (Nat.cast_injective (R := ℝ))] at h

theorem radialNumber_P_Iic {c : Constants} (x : Realized c) (N : ℕ) :
    (radialNumber x).P (Iic N) = x.F.number.P (Iic (N : ℝ)) := by
  have h := radialNumber_P_preimage x (measurableSet_Iic (a := (N : ℝ)))
  have he : (fun n : ℕ => (n : ℝ)) ⁻¹' Iic (N : ℝ) = Iic N := by
    ext n
    simp
  rwa [he] at h

end QG.Scalar.Scattering
