import QG.Spectral.Realization
import QG.Spectral.Regularity
import QG.Spectral.Interpolate

/-! Two-sided maximal power comparisons, including fractional powers. The operator is T, so
its power scale uses the shifted spectrum T − 1. The weaker number-weight conclusion allows
an unrelated coercive weight above the number weight. -/

noncomputable section
open Filter
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {A B S : Spectrum H} {p q r C : ℝ}

/-- A bound from one full spectral graph to another on the same space. -/
def PowerEstimate (A B : Spectrum H) (p q C : ℝ) : Prop :=
  ∀ v w, Graph (A.power p) v w → B.graphBound q v (C * ‖w‖)

theorem PowerEstimate.domain (h : PowerEstimate A B p q C) :
    (A.power p).domain ≤ (B.power q).domain := by
  intro v hv
  obtain ⟨w, hw⟩ := graphExists.mp hv
  obtain ⟨_, hz, _⟩ := h _ _ hw
  exact hz.choose

theorem PowerEstimate.interpolate (h : PowerEstimate A B p q C) (ha : A.nonnegative)
    (hb : B.nonnegative) (hp : 0 ≤ p) (hq : 0 ≤ q) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) :
    PowerEstimate A B (p * θ) (q * θ) (max 1 C) := by
  have h1 := le_max_left (1 : ℝ) C
  have hid : ‖(1 : Op H)‖ ≤ max 1 C :=
    ContinuousLinearMap.opNorm_le_bound _ (zero_le_one.trans h1) fun x =>
      le_mul_of_one_le_left (norm_nonneg _) h1
  apply powerGraphBoundInterpolate A B ha hb hp hq (1 : Op H)
    (zero_le_one.trans h1) hid _ θ hθ
  intro x y hxy
  obtain ⟨u, hu, hle⟩ := h x y hxy
  exact ⟨u, hu, hle.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩

theorem PowerEstimate.below (h : PowerEstimate A B p p C) (ha : A.nonnegative)
    (hb : B.nonnegative) (hq : 0 ≤ q) (hle : q ≤ p) :
    PowerEstimate A B q q (max 1 C) := by
  rcases (hq.trans hle).eq_or_lt with he | ht
  · have hq0 := hq.antisymm (hle.trans he.ge)
    subst q
    subst p
    intro v w hv
    rw [(powerZero A v w).mp hv]
    exact ⟨w, (powerZero B _ _).mpr rfl,
      le_mul_of_one_le_left (norm_nonneg _) (le_max_left _ _)⟩
  have hθ : q / p ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hq ht.le, (div_le_one₀ ht).mpr hle⟩
  simpa only [mul_div_cancel₀ _ ht.ne'] using h.interpolate ha hb ht.le ht.le hθ

/-- Both graph estimates give equality of the actual domains and transfer
of graph cores. -/
theorem PowerEstimate.equiv {D : ℝ} (h : PowerEstimate A B p q C)
    (k : PowerEstimate B A q p D) :
    (A.power p).domain = (B.power q).domain ∧
    ∀ E : Set H.E, IsGraphCore (A.power p) E ↔ IsGraphCore (B.power q) E := by
  have he := le_antisymm h.domain k.domain
  have ht {X Y : Spectrum H} {s t M : ℝ} (hg : PowerEstimate X Y s t M)
      (hd : (X.power s).domain = (Y.power t).domain) {E : Set H.E}
      (hc : IsGraphCore (X.power s) E) : IsGraphCore (Y.power t) E := by
    apply hc.ofBound (C := M ^ 2) (powerClosed _ _) hd
    intro x y z hy hz
    obtain ⟨_, hw, hb⟩ := hg x y hy
    rw [graphUnique hz hw, ← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hb 2
  exact ⟨he, fun _ => ⟨ht h he, ht k he.symm⟩⟩

abbrev operatorScale (S : Spectrum H) := addSpectrum S (-1)

theorem operatorScale_one (S : Spectrum H) : (operatorScale S).power 1 = S.operator := by
  apply graphExt
  intro v w
  have hh := powerOne (operatorScale S) v (w - v)
  rw [sub_add_cancel] at hh
  refine hh.trans ?_
  simpa only [neg_smul, one_smul, sub_eq_add_neg] using! addSpectrumGraph S (-1) v w

theorem operatorScale_nat (hs : (operatorScale S).nonnegative) (k : ℕ) (v w : H.E) :
    Graph ((operatorScale S).power k) v w ↔ iteratedGraph S.operator k v w := by
  rw [powerNat hs, operatorScale_one]

variable {ι : Type} {b : HilbertBasis ι ℂ H.E} {T : ι → ι → ℂ}
    {d a : ι → ℝ} {N k : ℕ} {c L M : ℝ}

theorem MatrixRealization.scaleNonnegative (hs : MatrixRealization S b T)
    (h1 : ∀ (s : Finset ι) (u : ι → ℂ), ∑ i ∈ s, ‖u i‖ ^ 2 ≤ (finiteMatrixForm s T u u).re) :
    (operatorScale S).nonnegative :=
  (subtractNonnegative S 1).mpr fun _ _ hv => hs.lower (fun s u => by simpa using h1 s u) hv

/-- The constants multiply once per graph step. -/
def upperPowerConstant (N : ℕ) (C L r : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => upperPowerConstant N C L r j * (N * (C * L ^ (r * j)))

theorem upperPowerConstant_nonneg (N : ℕ) (hC : 0 ≤ C) (hL : 0 ≤ L) (r : ℝ) (k : ℕ) :
    0 ≤ upperPowerConstant N C L r k := by
  induction k with
  | zero => exact zero_le_one
  | succ j ih =>
    rw [upperPowerConstant]
    positivity

/-- Upper estimate for k letters of order r. This also covers the larger polynomial loss in
the smooth-domain estimate in Volume I. -/
theorem SparseMatrix.powers (h : SparseMatrix T N) {U : PartialOp H}
    (hu : U.IsClosed) (ht : MatrixColumns U b T)
    (hd : ∀ i, 1 ≤ d i) (hC : 0 ≤ C) (hL : 0 ≤ L) (hr : 0 ≤ r)
    (he : ∀ i j, ‖T i j‖ ≤ C * d j ^ r)
    (hl : ∀ i j, T i j ≠ 0 → d i ≤ L * d j) (k : ℕ) {v w : H.E}
    (hw : Graph ((weightSpectrum b d).power (r * k)) v w) :
    ∃ z, iteratedGraph U k v z ∧ ‖z‖ ≤ upperPowerConstant N C L r k * ‖w‖ := by
  induction k generalizing v w with
  | zero =>
    rw [Nat.cast_zero, mul_zero, powerZero] at hw
    exact ⟨w, hw, by rw [upperPowerConstant, one_mul]⟩
  | succ j ih =>
    rw [Nat.cast_succ, mul_add, mul_one] at hw
    obtain ⟨y, hy, x, hx, hb⟩ := h.step hu ht hd hC hL he hl
      (mul_nonneg hr (Nat.cast_nonneg j)) hw
    obtain ⟨z, hz, hle⟩ := ih hx
    refine ⟨z, ⟨y, hy, hz⟩, hle.trans ?_⟩
    rw [upperPowerConstant, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (upperPowerConstant_nonneg _ hC hL _ _)

theorem CoerciveMatrix.upperPowers (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (h1 : (operatorScale S).nonnegative) (k : ℕ) :
    PowerEstimate (weightSpectrum b d) (operatorScale S) k k (upperPowerConstant N C L 1 k) := by
  intro v w hw
  have he (i j) : ‖T i j‖ ≤ C * d j ^ (1 : ℝ) := by simpa using h.entry i j
  obtain ⟨z, hz, hb⟩ := h.sparse.powers (multClosed S freqMeas) hs.columns h.weight
    h.entryConst h.ratioConst zero_le_one he h.ratio k (v := v) (w := w) (by rwa [one_mul])
  exact ⟨z, (operatorScale_nat h1 k _ _).mpr hz, hb⟩

/-- Different orders may have different finite exceptional sets.
M controls the coercive weight d on their union. -/
def RegularThrough (T : ι → ι → ℂ) (d a : ι → ℝ) (c M : ℝ) (k : ℕ) : Prop :=
  ∀ p, 1 ≤ p → p ≤ k → ∃ E : Finset ι, (∀ i ∈ E, d i ≤ M) ∧ RegularColumns T d a c p E

def lowerPowerConstant (N : ℕ) (c C L M : ℝ) : ℕ → ℝ
  | 0 => 1
  | j + 1 => regularityConstant N c C L M (j + 1) * lowerPowerConstant N c C L M j

theorem CoerciveMatrix.lowerPowers (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i)
    (hr : RegularThrough T d a c M k)
    {v w : H.E} (hw : iteratedGraph S.operator k v w) :
    (weightSpectrum b a).graphBound k v (lowerPowerConstant N c C L M k * ‖w‖) := by
  induction k generalizing v with
  | zero =>
    rw [Nat.cast_zero, lowerPowerConstant, one_mul]
    exact ⟨w, (powerZero _ _ _).mpr hw, le_rfl⟩
  | succ j ih =>
    obtain ⟨f, hf, hw⟩ := hw
    obtain ⟨z, hz, hb⟩ := ih (fun p hp hj => hr p hp (hj.trans (Nat.le_succ j))) hw
    obtain ⟨E, he, hreg⟩ := hr (j+1) (by omega) le_rfl
    obtain ⟨u, hu, hle⟩ := h.gain hs ha had (p := j+1) (by omega) he hreg hf hz
    refine ⟨u, hu, hle.trans ?_⟩
    rw [lowerPowerConstant, mul_assoc]
    exact mul_le_mul_of_nonneg_left hb (Real.sqrt_nonneg _)

theorem CoerciveMatrix.lowerEstimate (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (h1 : (operatorScale S).nonnegative)
    (ha : ∀ i, 1 ≤ a i) (had : ∀ i, a i ≤ d i) (hr : RegularThrough T d a c M k) :
    PowerEstimate (operatorScale S) (weightSpectrum b a) k k (lowerPowerConstant N c C L M k) :=
  fun _ _ hw => h.lowerPowers hs ha had hr ((operatorScale_nat h1 k _ _).mp hw)

/-- Volume I · Graph comparison through order k, including both full domains and the basis
core at each intermediate real order. -/
theorem CoerciveMatrix.comparePowers (h : CoerciveMatrix T d N c C L)
    (hs : MatrixRealization S b T) (h1 : (operatorScale S).nonnegative)
    (hr : RegularThrough T d d c M k) (hp : 0 ≤ p) (hpk : p ≤ k) :
    PowerEstimate (operatorScale S) (weightSpectrum b d) p p (max 1 (lowerPowerConstant N c C L M k)) ∧
    PowerEstimate (weightSpectrum b d) (operatorScale S) p p (max 1 (upperPowerConstant N C L 1 k)) ∧
    ((operatorScale S).power p).domain = ((weightSpectrum b d).power p).domain ∧
    IsGraphCore ((operatorScale S).power p) (Submodule.span ℂ (Set.range b) : Set H.E) := by
  have hd := weightNonnegative b d h.weight
  have hl := (h.lowerEstimate hs h1 h.weight (fun _ => le_rfl) hr).below h1 hd hp hpk
  have hu := (h.upperPowers hs h1 k).below hd h1 hp hpk
  have he := hl.equiv hu
  exact ⟨hl, hu, he.1, (he.2 _).mpr (weightCore b d p)⟩

end QG.Spectral
