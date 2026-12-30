import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierEndMomentumCoefficients
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorAllOrders
import QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierFlightDecay

/-! Sharp derivative weights for the canonical ADM and scalar momenta. -/

noncomputable section
open Filter Metric Set QG.ScalarModel QG.Canonical
open scoped ContDiff Topology Matrix.Norms.Frobenius

namespace QG.Scalar.Geometry.AuxiliaryPrice
open Gauge Lab

open private exteriorD4Word_sum carrierExteriorField_contDiffOn from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorCommuted
open private norm_exteriorDerivativeSplits_sum_le from
  QG.Scalar.Geometry.AuxiliaryEstimates.Exterior.AuxCarrierExteriorWordForce

private theorem exists_endCoefficient_words {ι : Type*} [Fintype ι]
    (g : ι → (ReducedComponent → ℝ) → ℝ) (hg : ∀ i, AnalyticAt ℝ (g i) 0) :
    ∃ ε > 0, ∀ n : ℕ, ∀ B ≥ 0, ∃ C ≥ 0, ∀ {F : Development} {O : Set Four},
      IsOpen O →
      (∀ j, ContDiffOn ℝ ((n+1 : ℕ) : ℕ∞ω) (carrierField F j) O) →
      (∀ p ∈ O, ‖fun j => carrierField F j p‖ < ε) →
      (∀ i, ContDiffOn ℝ n (fun p => g i (fun j => carrierField F j p)) O) ∧
      ∀ p ∈ O,
        (∀ j (L : List Index), L ≠ [] → L.length ≤ n+1 →
          ‖exteriorD4Word L (carrierField F j) p‖ ≤ B * endRateWeight p.2 ^ (L.length + 1)) →
        ∀ i (L : List Index), L.length ≤ n →
          ‖exteriorD4Word L (fun q => g i (fun j => carrierField F j q)) p‖ ≤
            C * endRateWeight p.2 ^ L.length := by
  obtain ⟨ε,hε,hPrice⟩ := exists_carrierExterior_analytic_word_bounds_uniform g hg
  refine ⟨ε,hε,?_⟩
  intro n B hB
  obtain ⟨C,hC,hCost⟩ := hPrice (n+1) B hB
  refine ⟨C * max 1 B,by positivity,?_⟩
  intro F O hO hF hSmall
  refine ⟨fun i => ((hCost hO hF hSmall).1 i).of_le (by exact_mod_cast Nat.le_succ n),?_⟩
  intro p hp hWeights i L hLen
  let r := 1 + ‖p.2‖
  have hr : 1 ≤ r := by dsimp [r]; linarith [norm_nonneg p.2]
  have hrp : 0 < r := zero_lt_one.trans_le hr
  let A (q : Four) := p + r • q
  let U := A ⁻¹' O
  let Y : Development := (F.1 ∘ A,F.2 ∘ A)
  have hA : ContDiff ℝ ((n+1 : ℕ) : ℕ∞ω) A := by
    change ContDiff ℝ ((n+1 : ℕ) : ℕ∞ω) (fun q : Four => p + r • q)
    fun_prop
  have hU : IsOpen U := hO.preimage hA.continuous
  have h0 : A 0 = p := by simp [A]
  have hIn : (0 : Four) ∈ U := by change A 0 ∈ O; rwa [h0]
  have hField (j : ReducedComponent) :
      carrierField Y j = carrierField F j ∘ A := by cases j <;> rfl
  have hY (j : ReducedComponent) : ContDiffOn ℝ ((n+1 : ℕ) : ℕ∞ω) (carrierField Y j) U := by
    rw [hField]
    exact (hF j).comp hA.contDiffOn fun _ h => h
  have hSmallY (q : Four) (hq : q ∈ U) : ‖fun j => carrierField Y j q‖ < ε :=
    hSmall (A q) hq
  have hScaled (j : ReducedComponent) (W : List Index) (hW : W ≠ []) (hn : W.length ≤ n+1) :
      ‖exteriorD4Word W (carrierField Y j) 0‖ ≤ B := by
    rw [hField,show carrierField F j ∘ A = (fun q => carrierField F j (p+r • q)) from rfl,
      exteriorD4Word_affine _ hrp.ne',smul_zero,add_zero,norm_mul,Real.norm_of_nonneg (pow_nonneg hrp.le _)]
    calc
      _ ≤ r ^ W.length * (B * endRateWeight p.2 ^ (W.length+1)) :=
        mul_le_mul_of_nonneg_left (hWeights j W hW hn) (pow_nonneg hrp.le _)
      _ = B * r⁻¹ := by
        rw [show endRateWeight p.2 = r⁻¹ from rfl,pow_succ]
        calc
          _ = B * r⁻¹ * (r * r⁻¹)^W.length := by rw [mul_pow]; ring
          _ = _ := by rw [mul_inv_cancel₀ hrp.ne',one_pow,mul_one]
      _ ≤ B := mul_le_of_le_one_right hB (inv_le_one_of_one_le₀ hr)
  let G (q : Four) := g i (fun j => carrierField F j q)
  have hAffine : (fun q => g i (fun j => carrierField Y j q)) = fun q => G (p+r • q) := by
    funext q
    simp only [hField,Function.comp_apply]
    rfl
  obtain ⟨hLow,hHigh⟩ := (hCost hU hY hSmallY).2 0 hIn B hB
    (fun j W hW hw => hScaled j W hW (by omega)) hScaled
  have hZoom : ‖exteriorD4Word L (fun q => G (p+r • q)) 0‖ ≤ C * max 1 B := by
    rw [← hAffine]
    by_cases hL : L = []
    · exact (hLow i L (by omega) (by simp [hL])).trans (le_mul_of_one_le_right hC (le_max_left ..))
    · exact (hHigh i L hL (by omega)).trans (mul_le_mul_of_nonneg_left (le_max_right ..) hC)
  rw [exteriorD4Word_affine _ hrp.ne',smul_zero,add_zero,norm_mul,
    Real.norm_of_nonneg (pow_nonneg hrp.le _)] at hZoom
  apply (mul_le_mul_iff_right₀ (pow_pos hrp L.length)).mp
  calc
    _ ≤ C * max 1 B := hZoom
    _ = _ := by
      rw [show endRateWeight p.2 = r⁻¹ from rfl,mul_left_comm,← mul_pow,mul_inv_cancel₀ hrp.ne',
        one_pow,mul_one]

private def carrierMomentumField (c : Constants) (F : Development) (s : (Axis × Axis) ⊕ Unit) :
    Function4 :=
  fun p => Sum.elim (fun ij : Axis × Axis => densitized c F.1 p ij.1 ij.2)
    (fun _ => scalarPi F p) s

/-- The momenta spend one actual spacetime derivative of the field.
The same interval and spatial end are used for both momentum laws. -/
theorem exists_carrierMomenta_decays (c : Constants) :
    ∃ ε > 0, ∀ {F : Development} {I J : Set ℝ}, IsOpen I → J ⊆ I →
      (∀ (n : ℕ) i j, ContDiffOn ℝ (n : ℕ∞ω) (fun p => F.1 p i j) (I ×ˢ (univ : Set Space3))) →
      (∀ n : ℕ, ContDiffOn ℝ (n : ℕ∞ω) F.2 (I ×ˢ (univ : Set Space3))) →
      (∀ p : Four, p.1 ∈ I → ‖fun j => carrierField F j p‖ < ε) →
      (∀ n : ℕ, ∃ A ≥ 0, ∀ t ∈ J, ∀ x j (L : List Index), L.length ≤ n →
        ‖exteriorD4Word L (carrierField F j) (t,x)‖ ≤ A * endRateWeight x ^ (L.length+1)) →
      ∀ t ∈ J, (∀ i j, decays 2 (fun x => sliceMomentum c F t x i j)) ∧
        decays 2 (fun x => scalarPi F (t,x)) := by
  classical
  let g := fun i : ((Axis × Axis) ⊕ Unit) × ReducedRate => carrierMomentumCoefficient c i.1 i.2
  obtain ⟨ε₀,hε₀,hCoeff⟩ := exists_endCoefficient_words g
    (fun i => analyticAt_carrierMomentumCoefficient c i.1 i.2)
  obtain ⟨ε₁,hε₁,hMomentum⟩ := exists_carrierMomentum_eq_sum c
  refine ⟨min ε₀ ε₁,lt_min hε₀ hε₁,?_⟩
  intro F I J hI hJ hg hφ hSmall hWeights
  let O := I ×ˢ (univ : Set Space3)
  have hO : IsOpen O := hI.prod isOpen_univ
  have hF (n : ℕ) (j : ReducedComponent) : ContDiffOn ℝ (n : ℕ∞ω) (carrierField F j) O :=
    carrierExteriorField_contDiffOn (hg n) (hφ n) j
  let P (s : (Axis × Axis) ⊕ Unit) (k : ReducedRate) (p : Four) :=
    g (s,k) (fun j => carrierField F j p) * d4 (carrierField F k.2) k.1 p
  have he (s : (Axis × Axis) ⊕ Unit) (p : Four) (hp : p ∈ O) :
      carrierMomentumField c F s p = ∑ k : ReducedRate, P s k p := by
    exact hMomentum ((hSmall p hp.1).trans_le (min_le_right ..))
      (ADM.contDiffAt_metric_iff.mpr fun i j => (hg 2 i j).contDiffAt (hO.mem_nhds hp))
      ((hφ 2).contDiffAt (hO.mem_nhds hp)) s
  have hRate (n : ℕ) (k : ReducedRate) :
      ContDiffOn ℝ (n : ℕ∞ω) (d4 (carrierField F k.2) k.1) O :=
    QG.Scalar.Fields.contDiffOn_d4_of_succ hO (by exact_mod_cast hF (n+1) k.2) k.1
  have hAll (n : ℕ) :
      ∃ D ≥ 0, (∀ s, ContDiffOn ℝ (n : ℕ∞ω) (carrierMomentumField c F s) O) ∧
        ∀ t ∈ J, ∀ x s (L : List Index), L.length = n →
          ‖exteriorD4Word L (carrierMomentumField c F s) (t,x)‖ ≤
            D * endRateWeight x ^ (n+2) := by
    obtain ⟨B,hB,hWords⟩ := hWeights (n+1)
    obtain ⟨C,hC,h⟩ := hCoeff n B hB
    obtain ⟨hReg,hCost⟩ := h hO (hF (n+1))
      (fun p hp => (hSmall p hp.1).trans_le (min_le_left ..))
    have hP (s : (Axis × Axis) ⊕ Unit) (k : ReducedRate) : ContDiffOn ℝ (n : ℕ∞ω) (P s k) O :=
      (hReg (s,k)).mul (hRate n k)
    let D := (Fintype.card ReducedRate : ℝ) * (2 : ℝ)^n * (C*B)
    refine ⟨D,by dsimp [D]; positivity,
      fun s => (ContDiffOn.sum fun k _ => hP s k).congr (fun p hp => he s p hp),?_⟩
    intro t ht x s L hL
    have hp : (t,x) ∈ O := ⟨hJ ht,mem_univ _⟩
    have hGerm : carrierMomentumField c F s =ᶠ[nhds (t,x)] fun p => ∑ k : ReducedRate, P s k p :=
      (show ∀ᶠ q in 𝓝 (t,x), q ∈ O from hO.mem_nhds hp).mono (fun p hp => he s p hp)
    rw [(exteriorD4Word_eventuallyEq hGerm L).eq_of_nhds,
      exteriorD4Word_sum hO L _ (fun k _ => hL ▸ hP s k) hp]
    have htCoeff (i : ((Axis × Axis) ⊕ Unit) × ReducedRate) (W : List Index) (hW : W.length ≤ n) :=
      hCost (t,x) hp (fun j K _ hK => hWords t ht x j K (by omega)) i W hW
    have hEach (k : ReducedRate) : ‖exteriorD4Word L (P s k) (t,x)‖ ≤
        (2 : ℝ)^n * (C*B * endRateWeight x ^ (n+2)) := by
      change ‖exteriorD4Word L (fun q => g (s,k) (fun j => carrierField F j q) *
        d4 (carrierField F k.2) k.1 q) (t,x)‖ ≤ _
      rw [exteriorD4Word_mul hO L (hL ▸ hReg (s,k)) (hL ▸ hRate n k) hp, ← hL]
      apply norm_exteriorDerivativeSplits_sum_le
      intro W hW
      rw [hL]
      have hWlen := exteriorDerivativeSplits_length hW
      have hB₁ := htCoeff (s,k) W.1 (by omega)
      have hB₂ := hWords t ht x k.2 (W.2 ++ [k.1]) (by simp; omega)
      have hAppend (M : List Index) :
          exteriorD4Word M (d4 (carrierField F k.2) k.1) =
            exteriorD4Word (M ++ [k.1]) (carrierField F k.2) := by
        induction M with
        | nil => rfl
        | cons a M ih => simp only [List.cons_append, exteriorD4Word, ih]
      rw [norm_mul,hAppend]
      calc
        _ ≤ (C * endRateWeight x ^ W.1.length) *
              (B * endRateWeight x ^ ((W.2 ++ [k.1]).length+1)) :=
          mul_le_mul hB₁ hB₂ (norm_nonneg _) (mul_nonneg hC (pow_nonneg (by unfold endRateWeight; positivity) _))
        _ = _ := by
          rw [mul_mul_mul_comm,← pow_add,List.length_append,List.length_singleton,
            ← hL,← hWlen]
          congr 2
    calc
      _ ≤ ∑ k : ReducedRate, ‖exteriorD4Word L (P s k) (t,x)‖ := norm_sum_le _ _
      _ ≤ ∑ _k : ReducedRate, (2 : ℝ)^n * (C*B * endRateWeight x ^ (n+2)) :=
        Finset.sum_le_sum fun k _ => hEach k
      _ = _ := by simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,D]; ring
  have hDecay (s : (Axis × Axis) ⊕ Unit) (t : ℝ) (ht : t ∈ J) :
      decays 2 (fun x => carrierMomentumField c F s (t,x)) := by
    apply carrierSlice_decays_of_words hO (fun x => ⟨hJ ht,mem_univ x⟩) 2
      (fun n => (hAll n).choose_spec.2.1 s)
    intro n
    obtain ⟨D,hD,_,hBound⟩ := hAll n
    exact ⟨D,hD,fun x L hL => hBound t ht x s L hL⟩
  intro t ht
  exact ⟨fun i j => hDecay (.inl (i,j)) t ht,hDecay (.inr ()) t ht⟩

end QG.Scalar.Geometry.AuxiliaryPrice
