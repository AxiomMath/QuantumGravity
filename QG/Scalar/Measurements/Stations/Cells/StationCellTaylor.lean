import QG.Scalar.Measurements.Stations.Cells.StationCellCore
import QG.Scalar.Measurements.NullFaces.MasterFields.SeedMasterAnnularCutoff

/-! Compactly supported Taylor extension at the physical face. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- The finite Taylor polynomial also works when additional jets persist
at large radius. A compact cutoff can be applied to the residual later. -/
theorem stationCellTaylorPolynomial (b : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ)
    (hf : ∀ j ≤ d, ContDiff ℝ ∞ (F j)) :
    ∃ P : ℝ × ℝ → ℝ, ContDiff ℝ ∞ P ∧
      (∀ z : ℝ × ℝ, (∀ j ≤ d, F j z.2 = 0) → P z = 0) ∧
      ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => P (t,x)) b = F j x := by
  let P (z : ℝ × ℝ) : ℝ :=
    ∑ i ∈ Finset.range (d+1), (F i z.2 / (i.factorial:ℝ)) * (z.1-b)^i
  have hPolynomial : ContDiff ℝ ∞ P := by
    refine ContDiff.sum fun i hi => ?_
    have hiD := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    exact (((hf i hiD).comp contDiff_snd).div_const _).mul
      ((contDiff_fst.sub contDiff_const).pow i)
  refine ⟨P,hPolynomial,?_,?_⟩
  · intro z hz
    refine Finset.sum_eq_zero fun i hi => ?_
    simp [hz i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  intro j hj x
  have hTerm (i : ℕ) :
      iteratedDeriv j (fun t : ℝ => (F i x / (i.factorial:ℝ)) * (t-b)^i) b =
        if j = i then F i x else 0 := by
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const (f := fun t : ℝ => t^i)]
    simp only [sub_self, iteratedDeriv_fun_pow_zero]
    split_ifs with hji
    · exact div_mul_cancel₀ _ (by positivity)
    · simp
  change iteratedDeriv j (fun t : ℝ => ∑ i ∈ Finset.range (d+1),
    (F i x / (i.factorial:ℝ)) * (t-b)^i) b = F j x
  rw [iteratedDeriv_fun_sum (fun i _ =>
    (contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).pow i)))]
  simp_rw [hTerm]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij
    simp [Ne.symm hij]
  · intro hMissing
    exact (hMissing (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))).elim

/-- Extend a finite list of smooth, compactly supported time jets at
the physical face while keeping the extension in the open patch. -/
theorem stationCellTaylor (b : ℝ) (d : ℕ) (F : ℕ → ℝ → ℝ)
    {K : Set ℝ} (hK : IsCompact K) (hf : ∀ j ≤ d, ContDiff ℝ ∞ (F j))
    (hs : ∀ j ≤ d, tsupport (F j) ⊆ K)
    {Ω : Set (ℝ × ℝ)} (ho : IsOpen Ω) (hu : ∀ x ∈ K, (b,x) ∈ Ω) :
    ∃ w : ℝ × ℝ → ℝ, ContDiff ℝ ∞ w ∧ HasCompactSupport w ∧ tsupport w ⊆ Ω ∧
      ∀ j ≤ d, ∀ x, iteratedDeriv j (fun t => w (t,x)) b = F j x := by
  classical
  obtain ⟨P,hPolynomial,hZero,hTaylor⟩ := stationCellTaylorPolynomial b d F hf
  let f := K.indicator (fun _ => (1:ℝ))
  have hSupport : tsupport f ⊆ K := closure_minimal support_indicator_subset hK.isClosed
  have hCompact : HasCompactSupport f := hK.of_isClosed_subset (isClosed_tsupport f) hSupport
  have hPolynomialZero (z : ℝ × ℝ) (hz : z.2 ∉ K) : P z = 0 :=
    hZero z fun i hi => image_eq_zero_of_notMem_tsupport fun h => hz (hs i hi h)
  have hPolynomialGerm (x : ℝ) (_ : (b,x) ∈ Ω) (hx : f =ᶠ[𝓝 x] 0) :
      P =ᶠ[𝓝 (b,x)] 0 := by
    have hOff : x ∉ K := by
      intro hxK
      have hValue : f x = 0 := hx.eq_of_nhds
      simp [f, hxK] at hValue
    have hProjection : Tendsto (Prod.snd : ℝ × ℝ → ℝ) (𝓝 (b,x)) (𝓝 x) :=
      continuous_snd.continuousAt
    have hNear : {z : ℝ × ℝ | z.2 ∉ K} ∈ 𝓝 (b,x) :=
      hProjection (hK.isClosed.isOpen_compl.mem_nhds (show x ∈ Kᶜ from hOff))
    filter_upwards [hNear] with z hz
    exact hPolynomialZero z hz
  obtain ⟨w, hw, hwCompact, hwSupport, hGerm⟩ := QG.Scalar.Laboratory.seedMasterAnnularCutoff
    (γ := fun x => (b,x)) (continuous_const.prodMk continuous_id) ho hCompact
    (fun x hx => hu x (hSupport hx)) hPolynomial.contDiffOn hPolynomialGerm
  refine ⟨w, hw, hwCompact, hwSupport, ?_⟩
  intro j hj x
  have hVertical : Tendsto (fun t : ℝ => (t,x)) (𝓝 b) (𝓝 (b,x)) :=
    (continuous_id.prodMk continuous_const).continuousAt
  have hNear : (fun t => w (t,x)) =ᶠ[𝓝 b] (fun t => P (t,x)) := by
    by_cases hx : x ∈ K
    · exact ((hGerm x).1 (hu x hx)).comp_tendsto hVertical
    · have hfZero : f =ᶠ[𝓝 x] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (hSupport h))
      filter_upwards [((hGerm x).2.2 hfZero).comp_tendsto hVertical] with t ht
      exact ht.trans (hPolynomialZero (t,x) hx).symm
  rw [hNear.iteratedDeriv_eq j]
  exact hTaylor j hj x

end QG.Scalar.Measurements.Stations
