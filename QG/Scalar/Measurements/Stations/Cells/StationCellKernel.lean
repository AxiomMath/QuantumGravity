import QG.Scalar.Measurements.Stations.Cells.StationCellAnalytic
import QG.Scalar.Measurements.Stations.Cells.StationCellCofactor
import QG.Scalar.Measurements.Stations.Cells.StationCellDet
import QG.Scalar.Measurements.Stations.Cells.StationCellDivision
import QG.Scalar.Measurements.Stations.Cells.StationCellOrder
import QG.Scalar.Measurements.Stations.Cells.StationCellUnit

/-! A smooth kernel section through zero cell width, including rank zero. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false
set_option maxHeartbeats 800000

variable {P ρ ι : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [Fintype ι] {U : Set P} {R : ℝ}

private theorem stationCellCancel (hR : 0 < R) {m : ℕ} (f : ℝ → ℝ)
    (hf : ContinuousAt f 0) (h : ∀ t ∈ Ioo (-R) R, t ^ m * f t = 0) :
    ∀ t ∈ Ioo (-R) R, f t = 0 := by
  have he (t : ℝ) (ht : t ∈ Ioo (-R) R) (hne : t ≠ 0) : f t = 0 :=
    (mul_eq_zero.mp (h t ht)).resolve_left (pow_ne_zero _ hne)
  intro t ht
  by_cases h0 : t = 0
  · subst t
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      hf.tendsto.mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hR] with s hs
    exact (he s ⟨(neg_lt_zero.mpr hR).trans hs.1, hs.2⟩ hs.1.ne').symm
  exact he t ht h0

/-- Divide all cofactors by the same power before normalizing. The added
column reads out the leading coefficient even when the rank drops at zero. -/
private theorem stationCellSection [ProperSpace P] (hU : IsOpen U) (hR : 0 < R)
    (A : P × ℝ → Matrix ρ ι ℝ)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun p => A p i j) (U ×ˢ Ioo (-R) R))
    {d : ℕ} (r : Fin d → ρ) (c : Fin d → ι) (j : ι) (hj : j ∉ Set.range c) (m : ℕ)
    (hLarge : ∀ p ∈ U, ∀ t ∈ Ioo (-R) R, ∀ (r' : Fin (d+1) → ρ) (c' : Fin (d+1) → ι),
      ((A (p,t)).submatrix r' c').det = 0)
    (hSmall : ∀ c' : Fin d → ι, ∀ p ∈ U, ∀ k < m,
      iteratedDeriv k (fun t => ((A (p,t)).submatrix r c').det) 0 = 0) :
    ∃ v : P × ℝ → ι → ℝ,
      (∀ i, ContDiffOn ℝ ∞ (fun p => v p i) (U ×ˢ Ioo (-R) R)) ∧
      (∀ p ∈ U ×ˢ Ioo (-R) R, (A p).mulVec (v p) = 0) ∧
      ∀ p ∈ U, iteratedDeriv m (fun t => ((A (p,t)).submatrix r c).det) 0 =
        (Nat.factorial m : ℝ) * v (p,0) j := by
  classical
  let W := U ×ˢ Ioo (-R) R
  have hW : IsOpen W := hU.prod isOpen_Ioo
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  choose q hq hDiv hJet using fun c' : Fin d → ι =>
    stationCellDivision hU hR (fun p => ((A p).submatrix r c').det)
      (stationCellDet A hA d r c').contDiffOn_of_completeSpace m (hSmall c')
  let b : Fin (d+1) → ι := Fin.cons j c
  let v (p : P × ℝ) (i : ι) := ∑ k : Fin (d+1),
    if b k = i then (-1 : ℝ) ^ k.val * q (b ∘ k.succAbove) p else 0
  have hv (i : ι) : ContDiffOn ℝ ∞ (fun p => v p i) W := by
    refine ContDiffOn.sum fun k _ => ?_
    by_cases hk : b k = i
    · simp only [ite_eq_left hk]
      exact contDiffOn_const.mul (hq _)
    simp only [ite_eq_right hk]
    exact contDiffOn_const
  refine ⟨v,hv,?_,?_⟩
  · rintro ⟨p,t⟩ ⟨hp,ht⟩
    funext a
    let f (s : ℝ) := (A (p,s)).mulVec (v (p,s)) a
    have hf : ContinuousAt f 0 := by
      have hCont : ContDiffOn ℝ ∞ (fun z => (A z).mulVec (v z) a) W := by
        simp only [Matrix.mulVec_apply_eq_sum]
        exact ContDiffOn.sum fun i _ => (hA a i).contDiffOn_of_completeSpace.mul (hv i)
      have hAt := hCont.continuousOn.continuousAt
        (hW.mem_nhds (show (p,0) ∈ W from ⟨hp,h0⟩))
      exact hAt.comp (continuousAt_const.prodMk continuousAt_id)
    refine stationCellCancel hR (m := m) f hf ?_ t ht
    intro s hs
    have h := (stationCellCofactor (A (p,s)) r c j hj (hLarge p hp s hs)).1
    have hEq : s ^ m • v (p,s) = fun i => ∑ k : Fin (d+1), if b k = i then
        (-1 : ℝ) ^ k.val * ((A (p,s)).submatrix r (b ∘ k.succAbove)).det else 0 := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, v, Finset.mul_sum, mul_ite, mul_zero]
      apply Finset.sum_congr rfl
      intro k _
      rw [hDiv _ p hp s hs, mul_left_comm]
    change (s ^ m • (A (p,s)).mulVec (v (p,s))) a = 0
    rw [← Matrix.mulVec_smul, hEq]
    exact congrFun h a
  · intro p hp
    rw [hJet c p hp]
    have hNe (k : Fin d) : b k.succ ≠ j := by
      intro hk
      exact hj ⟨k, by simpa only [b,Fin.cons_succ] using hk⟩
    have hHead : b 0 = j := by simp [b]
    have hTail : b ∘ Fin.succ = c := by simp [b]
    simp [v,Fin.sum_univ_succ,hNe,hHead,hTail]

/-- One analytic scalar test, on the full extension of the parameter
set, suffices to choose a jointly smooth unit kernel vector through
width zero. No lower bound on any prescribed minor is required. -/
theorem stationCellKernel [ProperSpace P] [Fintype ρ]
    {U' : Set P} (hU : IsOpen U) (hne : U.Nonempty) (hSub : U ⊆ U') (hR : 0 < R)
    (A : P × ℝ → Matrix ρ ι ℝ) (hDim : Fintype.card ρ < Fintype.card ι)
    (hA : ∀ i j, AnalyticOnNhd ℝ (fun p => A p i j) (U' ×ˢ Ioo (-R) R)) :
    ∃ g : P → ℝ, AnalyticOnNhd ℝ g U' ∧ (∃ p ∈ U, g p ≠ 0) ∧
      ∀ p ∈ U, g p ≠ 0 → ∃ V : Set (P × ℝ), IsOpen V ∧ (p,0) ∈ V ∧
        V ⊆ U ×ˢ Ioo (-R) R ∧ ∃ w : P × ℝ → ι → ℝ,
          (∀ i, ContDiffOn ℝ ∞ (fun z => w z i) V) ∧
          ∀ z ∈ V, (A z).mulVec (w z) = 0 ∧ ∑ i, (w z i)^2 = 1 := by
  have h0 : (0 : ℝ) ∈ Ioo (-R) R := ⟨neg_lt_zero.mpr hR,hR⟩
  have hMinor (d : ℕ) (r : Fin d → ρ) (c : Fin d → ι) (p : P) (hp : p ∈ U) :
      AnalyticOnNhd ℝ (fun t => ((A (p,t)).submatrix r c).det) (Ioo (-R) R) := by
    intro t ht
    exact (stationCellDet A hA d r c (p,t) ⟨hSub hp,ht⟩).fun_comp
      (f := fun s : ℝ => (p,s)) (analyticAt_const.prod analyticAt_id)
  obtain ⟨d,hd,r,c,m,hLarge,hSmall,hJet⟩ := stationCellOrder hne hR A hMinor
  obtain ⟨j,hj⟩ : ∃ j, j ∉ Set.range c := by
    by_contra! h
    have hCard := Fintype.card_le_of_surjective c (show Function.Surjective c from h)
    rw [Fintype.card_fin] at hCard
    exact hDim.not_ge (hCard.trans hd)
  obtain ⟨v,hv,hKer,hVal⟩ := stationCellSection hU hR A
    (fun i j z hz => hA i j z ⟨hSub hz.1,hz.2⟩) r c j hj m hLarge (hSmall r)
  refine ⟨_,stationCellAnalytic (f := fun z => ((A z).submatrix r c).det)
    (fun p hp => stationCellDet A hA d r c _ ⟨hp,h0⟩) m,hJet,?_⟩
  intro p hp hg
  refine stationCellUnit (hU.prod isOpen_Ioo) A v hv hKer (p,0) ⟨hp,h0⟩ ⟨j,?_⟩
  intro hj'
  exact hg ((hVal p hp).trans (by rw [hj',mul_zero]))

end QG.Scalar.Measurements.Stations
