import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorComposition

/-! Actual Taylor coefficients on the near-flat metric and scalar chart. -/

noncomputable section
open Filter Metric Set QG.ScalarModel
open scoped ContDiff Topology

namespace QG.Scalar.Geometry.AuxiliaryPrice

/-- On a fixed small chart, every coefficient derivative through order
n is bounded in terms of the low field jets and linearly in the high
field jets. The bound is uniform over the exterior balls. -/
theorem exists_carrierExterior_analytic_word_bounds_uniform {ι : Type*} [Fintype ι]
    (g : ι → (ReducedComponent → ℝ) → ℝ) (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∃ ε > 0, ∀ n : ℕ, ∀ B ≥ 0, ∃ C ≥ 0,
      ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ j, ContDiffOn ℝ n (carrierField Z j) O) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      let z (p : Four) (j : ReducedComponent) := carrierField Z j p
      (∀ i, ContDiffOn ℝ n (g i ∘ z) O) ∧
      ∀ p ∈ O, ∀ H ≥ 0,
        (∀ j (L : List Index), L ≠ [] → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) →
        (∀ j (L : List Index), L ≠ [] → L.length ≤ n →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ H) →
        (∀ i (L : List Index), L.length ≤ n → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (g i ∘ z) p‖ ≤ C) ∧
        (∀ i (L : List Index), L ≠ [] → L.length ≤ n →
          ‖exteriorD4Word L (g i ∘ z) p‖ ≤ C * H) := by
  have hEvent : ∀ᶠ z : ReducedComponent → ℝ in 𝓝 0, ∀ i, AnalyticAt ℝ (g i) z :=
    eventually_all.mpr fun i => (hg i).eventually_analyticAt
  obtain ⟨r,hr,hChart⟩ := Metric.mem_nhds_iff.mp hEvent
  let K := closedBall (0 : ReducedComponent → ℝ) (r/2)
  have hK : IsCompact K := isCompact_closedBall _ _
  have hAnalytic (z : ReducedComponent → ℝ) (hz : z ∈ K) (i : ι) : AnalyticAt ℝ (g i) z :=
    hChart (closedBall_subset_ball (half_lt_self hr) hz) i
  refine ⟨r/2,by positivity,?_⟩
  intro n B hB
  have hBounds (i : ι) (k : Fin (n+1)) :
      ∃ D : ℝ, ∀ z ∈ K, ‖iteratedFDeriv ℝ k.val (g i) z‖ ≤ D := by
    have hCont : ContinuousOn (fun z => ‖iteratedFDeriv ℝ k.val (g i) z‖) K := by
      intro z hz
      exact (((hAnalytic z hz i).contDiffAt (n := n)).continuousAt_iteratedFDeriv
        (k := k.val) (by exact_mod_cast (Nat.le_of_lt_succ k.isLt))).norm.continuousWithinAt
    obtain ⟨D,hD⟩ := (hK.image_of_continuousOn hCont).bddAbove
    exact ⟨D,fun z hz => hD (mem_image_of_mem _ hz)⟩
  choose bound hBound using hBounds
  let D := 1 + ∑ i : ι, ∑ k : Fin (n+1), max 0 (bound i k)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hOuterBound (i : ι) (k : Fin (n+1)) (z : ReducedComponent → ℝ) (hz : z ∈ K) :
      ‖iteratedFDeriv ℝ k.val (g i) z‖ ≤ D := by
    have h₁ := Finset.single_le_sum (f := fun l : Fin (n+1) => max 0 (bound i l))
      (fun l _ => le_max_left ..) (Finset.mem_univ k)
    have h₂ := Finset.single_le_sum (f := fun j : ι => ∑ l : Fin (n+1), max 0 (bound j l))
      (fun j _ => Finset.sum_nonneg fun l _ => le_max_left ..) (Finset.mem_univ i)
    calc
      _ ≤ max 0 (bound i k) := (hBound i k z hz).trans (le_max_right ..)
      _ ≤ D := by dsimp only [D]; linarith [h₁.trans h₂]
  let W := max 1 ((4 : ℝ)^n * B)
  let J := ∑ k : Fin (n+1), (Fintype.card (OrderedFinpartition k.val) : ℝ)
  let C₁ := J * (D * W^n * (4 : ℝ)^n)
  let C := max D (C₁ * max 1 B)
  have hW : 1 ≤ W := le_max_left ..
  have hJ : 0 ≤ J := by dsimp [J]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  have hC : 0 ≤ C := hD.trans (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro Z O hO hReg hSmall z
  have hz : ContDiffOn ℝ n z O := contDiffOn_pi.mpr hReg
  have hMem (p : Four) (hp : p ∈ O) : z p ∈ K :=
    ball_subset_closedBall (mem_ball_zero_iff.mpr (hSmall p hp))
  have hA (p : Four) (hp : p ∈ O) (i : ι) := hAnalytic (z p) (hMem p hp) i
  have hCont (i : ι) : ContDiffOn ℝ n (g i ∘ z) O :=
    fun p hp => ((hA p hp i).contDiffAt (n := n)).comp p
      (hz.contDiffAt (hO.mem_nhds hp)) |>.contDiffWithinAt
  refine ⟨hCont,?_⟩
  intro p hp H hH hLow hHigh
  have hOuter (i : ι) (k : ℕ) (hk : k ≤ n) : ‖iteratedFDeriv ℝ k (g i) (z p)‖ ≤ D :=
    hOuterBound i ⟨k,Nat.lt_succ_of_le hk⟩ (z p) (hMem p hp)
  have hReg' (k : ℕ) (hk : k ≤ n) (j : ReducedComponent) : ContDiffOn ℝ k (carrierField Z j) O :=
    (hReg j).of_le (by exact_mod_cast hk)
  have hTame (i : ι) (L : List Index) (hL : L ≠ []) (hn : L.length ≤ n)
      {M : ℝ} (hM : 0 ≤ M)
      (hBounds : ∀ j (K : List Index), K ≠ [] → K.length ≤ L.length →
        ‖exteriorD4Word K (carrierField Z j) p‖ ≤ M) :
      ‖exteriorD4Word L (g i ∘ z) p‖ ≤ C₁ * M := by
    let m := L.length
    have hm : 0 < m := List.length_pos_iff.mpr hL
    have hm₀ : (m : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hn
    have hh : ContDiffAt ℝ m z p := (hz.contDiffAt (hO.mem_nhds hp)).of_le hm₀
    have hi : ContDiffAt ℝ m (g i) (z p) := (hA p hp i).contDiffAt
    have h4 (k : ℕ) (hk : k ≤ m) : (4 : ℝ)^k ≤ (4 : ℝ)^n :=
      pow_le_pow_right₀ (by norm_num) (hk.trans hn)
    have hLi (k : ℕ) (hk : 0 < k) (hk₂ : k ≤ (m+2)/2) (hkM : k ≤ m) :
        ‖iteratedFDeriv ℝ k z p‖ ≤ W := by
      refine (exterior_configuration_iteratedFDeriv_le hO hp k (hReg' k (hkM.trans hn)) hB
        (fun j K hK => ?_)).trans ?_
      · exact hLow j K (List.length_pos_iff.mp (hK ▸ hk)) (by rw [hK]; omega)
      · exact (mul_le_mul_of_nonneg_right (h4 k hkM) hB).trans (le_max_right ..)
    have hHi (k : ℕ) (hk : 0 < k) (hkM : k ≤ m) : ‖iteratedFDeriv ℝ k z p‖ ≤ (4 : ℝ)^n * M := by
      refine (exterior_configuration_iteratedFDeriv_le hO hp k (hReg' k (hkM.trans hn)) hM
        (fun j K hK => ?_)).trans (mul_le_mul_of_nonneg_right (h4 k hkM) hM)
      exact hBounds j K (List.length_pos_iff.mp (hK ▸ hk)) (hK.trans_le hkM)
    have hJm : (Fintype.card (OrderedFinpartition m) : ℝ) ≤ J :=
      Finset.single_le_sum (f := fun j : Fin (n+1) =>
        (Fintype.card (OrderedFinpartition j.val) : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ ⟨m,Nat.lt_succ_of_le hn⟩)
    refine (exteriorD4Word_norm_le hO L ((hCont i).of_le hm₀) hp).trans ?_
    calc
      _ ≤ (Fintype.card (OrderedFinpartition m) : ℝ) * (D * W^m * ((4 : ℝ)^n * M)) :=
        exterior_iteratedFDeriv_comp_tame hm hh hi hD hW (by positivity)
          (fun k hk => hOuter i k (hk.trans hn)) hLi hHi
      _ ≤ J * (D * W^n * ((4 : ℝ)^n * M)) :=
        mul_le_mul hJm
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hW hn) hD)
            (by positivity)) (by positivity) hJ
      _ = _ := by dsimp [C₁]; ring
  constructor
  · intro i L hn hL
    by_cases he : L = []
    · subst L
      have h0 := hOuter i 0 (Nat.zero_le _)
      have he : ‖g i (z p)‖ ≤ D := by simpa using h0
      exact he.trans (le_max_left ..)
    · exact (hTame i L he hn hB (fun j K hK hKL => hLow j K hK (hKL.trans hL))).trans
        ((mul_le_mul_of_nonneg_left (le_max_right 1 B) hC₁).trans (le_max_right ..))
  · intro i L hL hn
    have hC' : C₁ ≤ C := by
      simpa only [mul_one] using ((mul_le_mul_of_nonneg_left (le_max_left 1 B) hC₁).trans
        (le_max_right D (C₁ * max 1 B)))
    exact (hTame i L hL hn hH (fun j K hK hKL => hHigh j K hK (hKL.trans hn))).trans
      (mul_le_mul_of_nonneg_right hC' hH)

theorem exists_carrierExterior_analytic_word_bounds {ι : Type*} [Fintype ι]
    (g : ι → (ReducedComponent → ℝ) → ℝ) (hg : ∀ i, AnalyticAt ℝ (g i) 0) (n : ℕ) :
    ∃ ε > 0, ∀ B ≥ 0, ∃ C ≥ 0,
      ∀ {Z : Development} {O : Set Four}, IsOpen O →
      (∀ j, ContDiffOn ℝ n (carrierField Z j) O) →
      (∀ p ∈ O, ‖fun j => carrierField Z j p‖ < ε) →
      let z (p : Four) (j : ReducedComponent) := carrierField Z j p
      (∀ i, ContDiffOn ℝ n (g i ∘ z) O) ∧
      ∀ p ∈ O, ∀ H ≥ 0,
        (∀ j (L : List Index), L ≠ [] → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ B) →
        (∀ j (L : List Index), L ≠ [] → L.length ≤ n →
          ‖exteriorD4Word L (carrierField Z j) p‖ ≤ H) →
        (∀ i (L : List Index), L.length ≤ n → L.length ≤ (n+2)/2 →
          ‖exteriorD4Word L (g i ∘ z) p‖ ≤ C) ∧
        (∀ i (L : List Index), L ≠ [] → L.length ≤ n →
          ‖exteriorD4Word L (g i ∘ z) p‖ ≤ C * H) := by
  obtain ⟨ε,hε,h⟩ := exists_carrierExterior_analytic_word_bounds_uniform g hg
  exact ⟨ε,hε,h n⟩

end QG.Scalar.Geometry.AuxiliaryPrice
