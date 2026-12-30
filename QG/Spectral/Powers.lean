import QG.Spectral.Comparison
import QG.Spectral.Transport

/-! Maximal products of powers and their graph norms. The scalar defining
`Spectrum.power p` is (1 + e)^p, whereas the unshifted square root and
operator powers use the original energy. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace
namespace QG.Spectral
open ScalarModel Recognition

variable {H : Hilbert} {X : Type} [MeasurableSpace X] {S : Spectral H X}
    {f g : X → ℂ} {v w y : H.E}

/-- Comparison of symbols on the input law gives both membership and
the Hilbert norm estimate, without a global boundedness assumption. -/
theorem graphOfDomination (hf : Measurable f) (hg : Measurable g)
    (h : Graph (S.mult g) v w) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ᵐ x ∂S.law v, ‖f x‖ ≤ C * ‖g x‖) :
    ∃ u, Graph (S.mult f) v u ∧ ‖u‖ ≤ C * ‖w‖ := by
  have hm := ((S.domain _ hg _).mp h.choose).const_mul (C ^ 2)
  have hs : ∀ᵐ x ∂S.law v, ‖f x‖ ^ 2 ≤ C ^ 2 * ‖g x‖ ^ 2 := by
    filter_upwards [hb] with x hx
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hi : Integrable (fun x => ‖f x‖ ^ 2) (S.law v) :=
    hm.mono' (hf.norm.pow_const 2).aestronglyMeasurable (hs.mono fun x hx => by
      rwa [Real.norm_of_nonneg (sq_nonneg _)])
  obtain ⟨u, hu⟩ := graphExists.mp ((S.domain _ hf _).mpr hi)
  refine ⟨u, hu, (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_⟩
  rw [mul_pow, graphNorm S hf hu, graphNorm S hg h, ← integral_const_mul]
  exact integral_mono_ae hi hm hs

/-- Powers as successive applications, including membership at every step. -/
def iteratedGraph (T : PartialOp H) : ℕ → H.E → H.E → Prop
  | 0, v, w => v = w
  | k + 1, v, w => ∃ u, Graph T v u ∧ iteratedGraph T k u w

theorem iteratedGraph_unique {T : PartialOp H} {k : ℕ}
    (h : iteratedGraph T k v w) (h' : iteratedGraph T k v y) : w = y := by
  induction k generalizing v with
  | zero => exact Eq.trans (Eq.symm h) h'
  | succ k ih =>
    obtain ⟨a, ha, hw⟩ := h
    obtain ⟨b, hb, hy⟩ := h'
    exact ih hw (graphUnique ha hb ▸ hy)

theorem iteratedGraph_iff (S : Spectral H X) (hf : Measurable f) (k : ℕ) (v w : H.E) :
    iteratedGraph (S.mult f) k v w ↔ Graph (S.mult (f ^ k)) v w := by
  induction k generalizing v with
  | zero =>
    rw [iteratedGraph, pow_zero, S.agrees _ bbOne, everywhereGraph, boundedOne]
  | succ k ih =>
    rw [iteratedGraph, pow_succ]
    have hm : Measurable (f ^ k) := hf.pow_const k
    constructor
    · rintro ⟨u, hu, hw⟩
      exact (graphProduct hf hm hu).mp ((ih _).mp hw)
    intro h
    let := S.finite v
    have hn := (multMem S (hm.mul hf) v).mp h.choose
    have hs : MemLp f 2 (S.law v) := by
      refine ((memLp_const (1 : ℝ)).add hn.norm).mono' hf.aestronglyMeasurable ?_
      apply ae_of_all
      intro x
      simp only [Pi.add_apply, Pi.mul_apply, Pi.pow_apply, norm_mul, norm_pow]
      rcases le_total ‖f x‖ 1 with hx | hx
      · exact hx.trans (le_add_of_nonneg_right (by positivity))
      exact (le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ hx)).trans
        (le_add_of_nonneg_left zero_le_one)
    obtain ⟨u, hu⟩ := graphExists.mp ((multMem S hf _).mpr hs)
    exact ⟨u, hu, (ih _).mpr ((graphProduct hf hm hu).mpr h)⟩

theorem iteratedDomain (S : Spectral H X) (hf : Measurable f) (k : ℕ) (v : H.E) :
    (∃ w, iteratedGraph (S.mult f) k v w) ↔
      Integrable (fun x => ‖f x‖ ^ (2 * k)) (S.law v) := by
  simp_rw [iteratedGraph_iff S hf]
  rw [← graphExists, S.domain _ (show Measurable (f ^ k) from hf.pow_const k)]
  simp only [Pi.pow_apply, norm_pow, ← pow_mul, mul_comm k]

variable {A B : Spectrum H} {p q : ℝ} {U : Unitary H H}

def powerSymbol (p e : ℝ) : ℂ := ((1 + e) ^ p : ℝ)

theorem powerMeas (p : ℝ) : Measurable (powerSymbol p) := by
  unfold powerSymbol
  fun_prop

theorem powerContinuous {p : ℝ} (hp : 0 ≤ p) : Continuous (powerSymbol p) :=
  Complex.continuous_ofReal.comp ((Real.continuous_rpow_const hp).comp
    (continuous_const.add continuous_id))

theorem powerClosed (A : Spectrum H) (p : ℝ) : (A.power p).IsClosed :=
  multClosed A (powerMeas p)

theorem powerSelfAdjoint (A : Spectrum H) (p : ℝ) : IsSelfAdjoint (A.power p) :=
  A.real (fun e => (1 + e) ^ p) (by fun_prop)

theorem powerZero (A : Spectrum H) (v w : H.E) : Graph (A.power 0) v w ↔ v = w := by
  simp only [Spectrum.power, Real.rpow_zero, Complex.ofReal_one]
  change Graph (A.mult 1) v w ↔ _
  rw [A.agrees _ bbOne, everywhereGraph, boundedOne]

theorem powerOne (A : Spectrum H) (v w : H.E) :
    Graph (A.power 1) v (w + v) ↔ Graph A.operator v w := by
  simpa only [Spectrum.power, Real.rpow_one, one_smul, add_comm (1 : ℝ)] using shiftGraph A 1 v w

theorem powerOneDomain (A : Spectrum H) : (A.power 1).domain = A.operator.domain := by
  ext v
  rw [graphExists, graphExists]
  constructor
  · rintro ⟨w, hw⟩
    exact ⟨w - v, (powerOne A v _).mp (by rwa [sub_add_cancel])⟩
  · rintro ⟨w, hw⟩
    exact ⟨_, (powerOne A v _).mpr hw⟩

theorem powerMoment (hA : A.nonnegative) (p : ℝ) (v : H.E) :
    v ∈ (A.power p).domain ↔ Integrable (fun e => (1 + e) ^ (2 * p)) (A.law v) := by
  change v ∈ (A.mult (powerSymbol p)).domain ↔ _
  rw [A.domain _ (powerMeas p)]
  apply integrable_congr
  filter_upwards [positiveAE hA v] with e he
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) p), two_mul,
    Real.rpow_add (show 0 < 1 + e by positivity), sq]

theorem powerNorm (hA : A.nonnegative) (h : Graph (A.power p) v w) :
    ‖w‖ ^ 2 = ∫ e, (1 + e) ^ (2 * p) ∂A.law v := by
  rw [graphNorm A (powerMeas p) h]
  apply integral_congr_ae
  filter_upwards [positiveAE hA v] with e he
  simp only [powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity : 0 ≤ 1 + e) p), two_mul,
    Real.rpow_add (show 0 < 1 + e by positivity), sq]

theorem powerMono (hA : A.nonnegative) (hpq : p ≤ q) (h : Graph (A.power q) v w) :
    A.graphBound p v ‖w‖ := by
  have hb : ∀ᵐ e ∂A.law v, ‖powerSymbol p e‖ ≤ 1 * ‖powerSymbol q e‖ := by
    filter_upwards [positiveAE hA v] with e he
    have hne : 0 ≤ 1 + e := by positivity
    simp only [one_mul, powerSymbol, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hne _)]
    exact Real.rpow_le_rpow_of_exponent_le (le_add_of_nonneg_right he) hpq
  have hm := graphOfDomination (powerMeas p) (powerMeas q) h zero_le_one hb
  rw [one_mul] at hm
  exact hm

theorem powerDomainAnti (hA : A.nonnegative) (hpq : p ≤ q) :
    (A.power q).domain ≤ (A.power p).domain := by
  intro v hv
  obtain ⟨w, hw⟩ := graphExists.mp hv
  obtain ⟨_, hu, _⟩ := powerMono hA hpq hw
  exact hu.choose

theorem powerExpansive (hA : A.nonnegative) (hp : 0 ≤ p) (h : Graph (A.power p) v w) :
    ‖v‖ ≤ ‖w‖ := by
  obtain ⟨u, hu, hb⟩ := powerMono hA hp h
  rwa [(powerZero A _ _).mp hu]

/-- Composition on the exact first domain, also valid at negative orders. -/
theorem powerProduct (hA : A.nonnegative) (h : Graph (A.power p) v w) (q : ℝ) (y : H.E) :
    Graph (A.power q) w y ↔ Graph (A.power (p + q)) v y := by
  apply (graphProduct (powerMeas p) (powerMeas q) h).trans
  apply graphCongr A ((powerMeas q).mul (powerMeas p)) (powerMeas _)
  filter_upwards [positiveAE hA v] with e he
  simp only [Pi.mul_apply, powerSymbol, Real.rpow_add (show 0 < 1 + e by positivity),
    Complex.ofReal_mul, mul_comm]

theorem powerAdd (hA : A.nonnegative) (p : ℝ) (hq : 0 ≤ q) (v y : H.E) :
    Graph (A.power (p + q)) v y ↔
      ∃ w, Graph (A.power p) v w ∧ Graph (A.power q) w y := by
  constructor
  · intro h
    obtain ⟨w, hw, _⟩ := powerMono hA (le_add_of_nonneg_right hq : p ≤ p + q) h
    exact ⟨w, hw, (powerProduct hA hw q _).mpr h⟩
  · rintro ⟨w, hw, hy⟩
    exact (powerProduct hA hw q _).mp hy

theorem powerNat (hA : A.nonnegative) (k : ℕ) (v w : H.E) :
    Graph (A.power k) v w ↔ iteratedGraph (A.power 1) k v w := by
  induction k generalizing v with
  | zero => rw [Nat.cast_zero, powerZero, iteratedGraph]
  | succ k ih =>
    rw [Nat.cast_succ, add_comm _ (1 : ℝ), powerAdd hA 1 (Nat.cast_nonneg k),
      iteratedGraph]
    exact exists_congr fun u => and_congr_right fun _ => ih u

theorem powerInverseGraph (hA : A.nonnegative) (p : ℝ) (v w : H.E) :
    Graph (A.power p) v w ↔ Graph (A.power (-p)) w v := by
  constructor
  · intro h
    rw [powerProduct hA h, add_neg_cancel, powerZero]
  · intro h
    rw [powerProduct hA h, neg_add_cancel, powerZero]

/-- Bounded negative powers parametrize the entire positive power graph. -/
def inversePower (A : Spectrum H) (p : ℝ) : Op H :=
  A.bounded fun e => ((1 + |e|) ^ (-p) : ℝ)

theorem inversePowerAt (hA : A.nonnegative) (hp : 0 ≤ p) :
    InverseAt (A.power p) 0 (inversePower A p) ∧ ‖inversePower A p‖ ≤ 1 := by
  let f (e : ℝ) : ℂ := ((1 + |e|) ^ (-p) : ℝ)
  have hm : Measurable f := by unfold f; fun_prop
  have hb (e : ℝ) : ‖f e‖ ≤ 1 := by
    unfold f
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    exact Real.rpow_le_one_of_one_le_of_nonpos (by simp) (neg_nonpos.mpr hp)
  have hf : IsBoundedBorel f := ⟨hm, 1, hb⟩
  refine ⟨fun v w => ?_, boundedNorm A hf zero_le_one hb⟩
  rw [zero_smul, sub_zero, powerInverseGraph hA]
  apply (graphCongr A (powerMeas _) hm _).trans
  · rw [A.agrees _ hf, everywhereGraph]
    rfl
  filter_upwards [positiveAE hA w] with e he
  simp [f, powerSymbol, abs_of_nonneg he]

/-- A midpoint estimate in the same spectral scale. -/
theorem powerMidpoint (hA : A.nonnegative) (hpq : p ≤ q)
    (hp : Graph (A.power p) v w) (hq : Graph (A.power q) v y) :
    ∃ u, Graph (A.power ((p + q) / 2)) v u ∧ ‖u‖ ^ 2 ≤ ‖w‖ * ‖y‖ := by
  let a := (p + q) / 2
  let r := a - p
  obtain ⟨u, hu, _⟩ := powerMono hA (show a ≤ q by unfold a; linarith) hq
  have h₁ : Graph (A.power r) w u := by
    rw [powerProduct hA hp, show p + r = a by unfold r; ring]
    exact hu
  have h₂ : Graph (A.power r) u y := by
    rw [powerProduct hA hu, show a + r = q by unfold r a; ring]
    exact hq
  have he := symmetricPair (symmetricOfSelfAdjoint (powerSelfAdjoint A r)) h₁ h₂
  refine ⟨u, hu, ?_⟩
  rw [← inner_self_eq_norm_sq (𝕜 := ℂ), he]
  exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)

theorem transportPower (h : Transported A B U) (p : ℝ) (v w : H.E) :
    Graph (A.power p) v w ↔ Graph (B.power p) (U v) (U w) :=
  transportGraph h (powerMeas p) v w

theorem transportBound (h : Transported A B U) (p : ℝ) (v : H.E) (r : ℝ) :
    A.graphBound p v r ↔ B.graphBound p (U v) r := by
  constructor
  · rintro ⟨w, hg, hw⟩
    exact ⟨_, (transportPower h _ _ _).mp hg, by rwa [U.norm_map]⟩
  · rintro ⟨w, hg, hw⟩
    refine ⟨U.symm w, (transportPower h _ _ _).mpr ?_, by rwa [U.symm.norm_map]⟩
    rwa [U.apply_symm_apply]

theorem graphControlOfTransport (h : Transported A A U) : GraphControl A U :=
  fun p hp => ⟨p, 1, hp, zero_lt_one, fun v => (transportBound h _ _ _).mp
    ⟨_, ⟨v.property, rfl⟩, by rw [one_mul]⟩⟩

end QG.Spectral
