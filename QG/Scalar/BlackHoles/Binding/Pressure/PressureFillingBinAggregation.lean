import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingDisjointBands
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingBankCompression

/-! Orthogonal aggregation of the physical amplitude compressions of finite radial bins. -/

noncomputable section

open QG.ScalarModel
open scoped Classical InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingBinAggregation

open PressureFillingDisjointBands (FrequencySupported pairAmp_zero_of_disjoint
  motionAmp_pair_zero_of_disjoint)
open PressureFillingPhysicalBalanced (motionAmp motionCompression motionCompression_entry)
open PressureFillingBankCompression (bankDiagonal bankDiagonal_entry)

local notation "E" => EuclideanSpace ℂ

section Coordinates

variable {B : Type*} [Fintype B] {κ : B → Type*} [∀ b, Fintype (κ b)]
variable {ι : Type*} [Fintype ι]

private def binCurry (index : (Σ b, κ b) ≃ ι) : E ι ≃ₗᵢ[ℂ] PiLp 2 (fun b => E (κ b)) :=
  (LinearIsometryEquiv.piLpCongrLeft 2 ℂ ℂ index.symm).trans
    (LinearIsometryEquiv.piLpCurry ℂ 2 (fun (b : B) (_ : κ b) => ℂ))

/-- The restriction of a coordinate vector to one dependent bin. -/
def binPart (index : (Σ b, κ b) ≃ ι) (x : E ι) (b : B) : E (κ b) :=
  binCurry index x b

theorem binPart_apply (index : (Σ b, κ b) ≃ ι) (x : E ι) (b : B) (j : κ b) :
    binPart index x b j = x (index ⟨b, j⟩) := rfl

private theorem binPart_sub (index : (Σ b, κ b) ≃ ι) (x y : E ι) (b : B) :
    binPart index (x - y) b = binPart index x b - binPart index y b := by
  apply PiLp.ext
  intro j
  simp only [binPart_apply, PiLp.sub_apply]

private theorem norm_sq_binPart (index : (Σ b, κ b) ≃ ι) (x : E ι) :
    ‖x‖ ^ 2 = ∑ b, ‖binPart index x b‖ ^ 2 := by
  calc
    ‖x‖ ^ 2 = ‖binCurry index x‖ ^ 2 := by rw [(binCurry index).norm_map]
    _ = _ := PiLp.norm_sq_eq_of_L2 _ _

variable {κ' : B → Type*} [∀ b, Fintype (κ' b)] {τ : Type*} [Fintype τ]

/-- A map acting separately on each bin inherits the common operator norm
bound on the orthogonal direct sum, with arbitrary dependent bin sizes. -/
theorem opNorm_le_of_binPart (index : (Σ b, κ b) ≃ ι) (out : (Σ b, κ' b) ≃ τ)
    (T : E ι →L[ℂ] E τ) (Tbin : ∀ b, E (κ b) →L[ℂ] E (κ' b))
    (hAction : ∀ x b, binPart out (T x) b = Tbin b (binPart index x b))
    {C : ℝ} (hC : 0 ≤ C) (hNorm : ∀ b, ‖Tbin b‖ ≤ C) : ‖T‖ ≤ C := by
  refine T.opNorm_le_bound hC fun x => ?_
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq_binPart out (T x), mul_pow, norm_sq_binPart index x, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro b _
  rw [hAction x b, ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((Tbin b).le_of_opNorm_le (hNorm b) _) _

omit [Fintype τ] in
private theorem coordinate_sum (T : E ι →L[ℂ] E τ) (x : E ι) (i : τ) :
    T x i = ∑ j, x j * T (EuclideanSpace.basisFun ι ℂ j) i := by
  conv_lhs => rw [← (EuclideanSpace.basisFun ι ℂ).sum_repr x, map_sum]
  simp only [EuclideanSpace.basisFun_repr, WithLp.ofLp_sum, Finset.sum_apply,
    map_smul, PiLp.smul_apply, smul_eq_mul]

private theorem binPart_of_entries (index : (Σ b, κ b) ≃ ι) (out : (Σ b, κ' b) ≃ τ)
    (T : E ι →L[ℂ] E τ) (Tbin : ∀ b, E (κ b) →L[ℂ] E (κ' b))
    (hSame : ∀ b (i : κ' b) (j : κ b),
      T (EuclideanSpace.basisFun ι ℂ (index ⟨b, j⟩)) (out ⟨b, i⟩) =
        Tbin b (EuclideanSpace.basisFun (κ b) ℂ j) i)
    (hOff : ∀ {b d}, b ≠ d → ∀ (i : κ' b) (j : κ d),
      T (EuclideanSpace.basisFun ι ℂ (index ⟨d, j⟩)) (out ⟨b, i⟩) = 0)
    (x : E ι) (b : B) :
    binPart out (T x) b = Tbin b (binPart index x b) := by
  apply PiLp.ext
  intro i
  rw [binPart_apply, coordinate_sum T, ← index.sum_comp, Fintype.sum_sigma, coordinate_sum (Tbin b)]
  rw [Finset.sum_eq_single b]
  · exact Finset.sum_congr rfl fun j _ => by rw [hSame, binPart_apply]
  · intro d _ hdb
    exact Finset.sum_eq_zero fun j _ => by rw [hOff hdb.symm, mul_zero]
  · simp

end Coordinates

section Physical

variable {B : Type} {κ : B → Type}

/-- The global sign banks, each with the same dependent radial bin labels. -/
abbrev FullIndex (κ : B → Type) := (Σ b, κ b) ⊕ (Σ b, κ b)

/-- Combine the per-bin amplitude families while keeping the global sign split. -/
def mergeAmplitude (f : ∀ b, κ b ⊕ κ b → Amp) (i : FullIndex κ) : Amp :=
  let p := (Equiv.sigmaSumDistrib κ κ).symm i
  f p.1 p.2

theorem mergeAmplitude_apply (f : ∀ b, κ b ⊕ κ b → Amp) (b : B) (i : κ b ⊕ κ b) :
    mergeAmplitude f (Equiv.sigmaSumDistrib κ κ ⟨b, i⟩) = f b i := by
  unfold mergeAmplitude
  rw [(Equiv.sigmaSumDistrib κ κ).symm_apply_apply]

theorem mergeAmplitude_valid (f : ∀ b, κ b ⊕ κ b → Amp) (hf : ∀ b i, Amplitude (f b i))
    (i : FullIndex κ) : Amplitude (mergeAmplitude f i) :=
  hf _ _

variable [DecidableEq B] [∀ b, DecidableEq (κ b)]

/-- Orthogonality of the global amplitude family follows from the local
orthogonality and exact disjointness of the radial bins. -/
theorem mergeAmplitude_pair {c : Constants} (I : B → Set ℝ)
    (hI : Pairwise fun b d => Disjoint (I b) (I d))
    (f : ∀ b, κ b ⊕ κ b → Amp)
    (hf : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i)) (i j : FullIndex κ) :
    pairAmp (mergeAmplitude f i) (mergeAmplitude f j) = if i = j then 1 else 0 := by
  obtain ⟨⟨b, i⟩, rfl⟩ := (Equiv.sigmaSumDistrib κ κ).surjective i
  obtain ⟨⟨d, j⟩, rfl⟩ := (Equiv.sigmaSumDistrib κ κ).surjective j
  rw [mergeAmplitude_apply, mergeAmplitude_apply]
  by_cases h : b = d
  · subst d
    rw [hf]
    simp only [Equiv.apply_eq_iff_eq, Sigma.mk.inj_iff, eq_self, heq_eq_eq, true_and]
  · rw [pairAmp_zero_of_disjoint (hI h) (hBand b i) (hBand d j)]
    rw [ite_eq_right (fun he => h (congrArg Sigma.fst ((Equiv.sigmaSumDistrib κ κ).injective he)))]

variable [Fintype B] [∀ b, Fintype (κ b)]

/-- The original motion compressed to both full sign banks. -/
def fullCompression {c : Constants} (q : VacancySO3 × Space3) (I : B → Set ℝ)
    (hI : Pairwise fun b d => Disjoint (I b) (I d))
    (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
    (hf : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i)) :
    E (FullIndex κ) →L[ℂ] E (FullIndex κ) :=
  motionCompression c q (mergeAmplitude f) (mergeAmplitude_valid f hv)
    (mergeAmplitude_pair I hI f hf hBand)

set_option maxHeartbeats 1000000 in
/-- The full compression and its sign-diagonal part act binwise by the
corresponding original local compressions. -/
theorem fullCompression_binPart {c : Constants} (q : VacancySO3 × Space3) (I : B → Set ℝ)
    (hI : Pairwise fun b d => Disjoint (I b) (I d))
    (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
    (hf : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i)) :
    let T := fullCompression q I hI f hv hf hBand
    let Tbin b := motionCompression c q (f b) (hv b) (hf b)
    let index := Equiv.sigmaSumDistrib κ κ
    (∀ x b, binPart index (T x) b = Tbin b (binPart index x b)) ∧
      (∀ x b, binPart index (bankDiagonal T x) b = bankDiagonal (Tbin b) (binPart index x b)) := by
  intro T Tbin index
  let F := EuclideanSpace.basisFun (FullIndex κ) ℂ
  let Fbin (b : B) := EuclideanSpace.basisFun (κ b ⊕ κ b) ℂ
  have hSame (b : B) (i j : κ b ⊕ κ b) :
      ⟪F (index ⟨b, i⟩), T (F (index ⟨b, j⟩))⟫_ℂ = ⟪Fbin b i, Tbin b (Fbin b j)⟫_ℂ := by
    dsimp only [T, Tbin, F, Fbin, index, fullCompression]
    rw [motionCompression_entry, motionCompression_entry, mergeAmplitude_apply, mergeAmplitude_apply]
  have hOff {b d : B} (hbd : b ≠ d) (i : κ b ⊕ κ b) (j : κ d ⊕ κ d) :
      ⟪F (index ⟨b, i⟩), T (F (index ⟨d, j⟩))⟫_ℂ = 0 := by
    dsimp only [T, F, index, fullCompression]
    rw [motionCompression_entry, mergeAmplitude_apply, mergeAmplitude_apply]
    exact motionAmp_pair_zero_of_disjoint (hI hbd) (hBand b i) (hBand d j) q
  refine ⟨binPart_of_entries index index T Tbin ?_ ?_, ?_⟩
  · intro b i j
    simpa only [F, Fbin, EuclideanSpace.basisFun_inner] using hSame b i j
  · intro b d hbd i j
    simpa only [F, EuclideanSpace.basisFun_inner] using hOff hbd i j
  · apply binPart_of_entries index index (bankDiagonal T) (fun b => bankDiagonal (Tbin b))
    · intro b i j
      have hL := bankDiagonal_entry T (index ⟨b, i⟩) (index ⟨b, j⟩)
      have hR := bankDiagonal_entry (Tbin b) i j
      simp only [EuclideanSpace.basisFun_inner] at hL hR
      rw [hL, hR]
      rcases i with i | i <;> rcases j with j | j
      · change T (F (index ⟨b, Sum.inl j⟩)) (index ⟨b, Sum.inl i⟩) =
          Tbin b (Fbin b (Sum.inl j)) (Sum.inl i)
        simpa only [F, Fbin, EuclideanSpace.basisFun_inner] using hSame b (Sum.inl i) (Sum.inl j)
      · rfl
      · rfl
      · change T (F (index ⟨b, Sum.inr j⟩)) (index ⟨b, Sum.inr i⟩) =
          Tbin b (Fbin b (Sum.inr j)) (Sum.inr i)
        simpa only [F, Fbin, EuclideanSpace.basisFun_inner] using hSame b (Sum.inr i) (Sum.inr j)
    · intro b d hbd i j
      have hL := bankDiagonal_entry T (index ⟨b, i⟩) (index ⟨d, j⟩)
      simp only [EuclideanSpace.basisFun_inner] at hL
      rw [hL]
      rcases i with i | i <;> rcases j with j | j
      · change T (F (index ⟨d, Sum.inl j⟩)) (index ⟨b, Sum.inl i⟩) = 0
        simpa only [F, EuclideanSpace.basisFun_inner] using hOff hbd (Sum.inl i) (Sum.inl j)
      · rfl
      · rfl
      · change T (F (index ⟨d, Sum.inr j⟩)) (index ⟨b, Sum.inr i⟩) = 0
        simpa only [F, EuclideanSpace.basisFun_inner] using hOff hbd (Sum.inr i) (Sum.inr j)

/-- The full original motion displacement and the discarded opposite-sign
blocks inherit the common local bounds with coefficient one. -/
theorem fullCompression_bounds {c : Constants} (q : VacancySO3 × Space3) (I : B → Set ℝ)
    (hI : Pairwise fun b d => Disjoint (I b) (I d))
    (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
    (hf : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i)) {d ε : ℝ} (hd : 0 ≤ d) (hε : 0 ≤ ε)
    (hOffset : ∀ b, ‖motionCompression c q (f b) (hv b) (hf b) - 1‖ ≤ d)
    (hCross : ∀ b, let T := motionCompression c q (f b) (hv b) (hf b)
      ‖T - bankDiagonal T‖ ≤ ε) :
    let T := fullCompression q I hI f hv hf hBand
    ‖T - 1‖ ≤ d ∧ ‖T - bankDiagonal T‖ ≤ ε := by
  intro T
  let Tbin b := motionCompression c q (f b) (hv b) (hf b)
  let index := Equiv.sigmaSumDistrib κ κ
  have hT (u : E (FullIndex κ)) (b : B) : binPart index (T u) b = Tbin b (binPart index u b) :=
    (fullCompression_binPart q I hI f hv hf hBand).1 u b
  have hD (u : E (FullIndex κ)) (b : B) :
      binPart index (bankDiagonal T u) b = bankDiagonal (Tbin b) (binPart index u b) :=
    (fullCompression_binPart q I hI f hv hf hBand).2 u b
  refine ⟨opNorm_le_of_binPart index index (T - 1) (fun b => Tbin b - 1) ?_ hd hOffset,
    opNorm_le_of_binPart index index (T - bankDiagonal T) (fun b => Tbin b - bankDiagonal (Tbin b))
      ?_ hε hCross⟩
  · intro u b
    simp only [sub_apply, one_apply_eq_self, binPart_sub, hT]
  · intro u b
    simp only [sub_apply, binPart_sub, hT, hD]

/-- The same-sign displacement can be combined separately, using only the
offset of each local sign-diagonal compression. -/
theorem fullCompression_diagonal_offset {c : Constants} (q : VacancySO3 × Space3) (I : B → Set ℝ)
    (hI : Pairwise fun b d => Disjoint (I b) (I d))
    (f : ∀ b, κ b ⊕ κ b → Amp) (hv : ∀ b i, Amplitude (f b i))
    (hf : ∀ b (i j : κ b ⊕ κ b), pairAmp (f b i) (f b j) = if i = j then 1 else 0)
    (hBand : ∀ b i, FrequencySupported c (I b) (f b i)) {d : ℝ} (hd : 0 ≤ d)
    (hOffset : ∀ b, ‖bankDiagonal (motionCompression c q (f b) (hv b) (hf b)) - 1‖ ≤ d) :
    ‖bankDiagonal (fullCompression q I hI f hv hf hBand) - 1‖ ≤ d := by
  let index := Equiv.sigmaSumDistrib κ κ
  let T := fullCompression q I hI f hv hf hBand
  let Tbin b := motionCompression c q (f b) (hv b) (hf b)
  refine opNorm_le_of_binPart index index (bankDiagonal T - 1) (fun b => bankDiagonal (Tbin b) - 1)
    (fun u b => ?_) hd hOffset
  have hD : binPart index (bankDiagonal T u) b = bankDiagonal (Tbin b) (binPart index u b) :=
    (fullCompression_binPart q I hI f hv hf hBand).2 u b
  simp only [sub_apply, one_apply_eq_self, binPart_sub, hD]

end Physical

end QG.Scalar.Binding.PressureFillingBinAggregation
