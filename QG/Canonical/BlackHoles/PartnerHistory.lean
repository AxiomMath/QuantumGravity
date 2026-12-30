import QG.Canonical.BlackHoles.PartnerSplit
import QG.Recognition.ScalarLaws

/-! Volume V · One physical column for the ordinary history and its first-crossing packet.
-/

noncomputable section

open MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Canonical.PartnerHistory

open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw

variable {c : Constants} {x : Realized c} {H : Null.Harmonics} {F : Barrier}
  {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
  {μ : Measure Mat3} {D : PartnerFrame.Data s μ}

def Separated (P : PartnerPorts.Data x H F d D) (N : ℕ) (u : ℕ → IdleLaw.Word) : Prop :=
  ∀ k < N, ∀ i ∈ (u k).support, 0 < i.2 ∧ i.2 ∉ P.lines

def ordinaryOverlap (c : Constants) (H : Null.Harmonics) (d : Mesh s)
    (N : ℕ) (u : ℕ → IdleLaw.Word) (f : Amp) : ℂ :=
  ∏ k ∈ Finset.range N, conj (PartnerPorts.wordOverlap c H d (-(k : ℤ)) (u k) f)

def price (d : Mesh s) (N : ℕ) (u : ℕ → IdleLaw.Word) : ℝ :=
  (∑ k ∈ Finset.range N, mass s (index (u k))) + d.partner

/-- The ordinary word prices telescope. The emitted partner contributes its
single price at extinction. -/
theorem price_eq_initial (d : Mesh s) {N : ℕ} {u : ℕ → IdleLaw.Word} {m : ℕ → ℕ}
    (down : ∀ k < N, m (k + 1) + index (u k) = m k) (finish : m N = 0) :
    price d N u = mass s (m 0) + d.partner := by
  unfold price
  congr 1
  calc
    (∑ k ∈ Finset.range N, mass s (index (u k))) =
        ∑ k ∈ Finset.range N, (mass s (m k) - mass s (m (k + 1))) := by
      apply Finset.sum_congr rfl
      intro k hk
      have he := congrArg (IdleLaw.mass s) (down k (Finset.mem_range.mp hk))
      simp only [IdleLaw.mass, Nat.cast_add, add_mul] at he ⊢
      linarith
    _ = mass s (m 0) := by
      rw [Finset.sum_range_sub' (fun k => mass s (m k)), finish]
      simp [IdleLaw.mass]

/-- On the decreasing body levels the delivery date is determined by the
occupations and initial level. Landing on the threshold delivers the partner. -/
theorem firstCrossing {N : ℕ} {u : ℕ → IdleLaw.Word} {m : ℕ → ℕ}
    (down : ∀ k < N, m (k + 1) + index (u k) = m k)
    (spacing_nonneg : 0 ≤ spacing s)
    (start : threshold s < mass s (m 0)) (finish : mass s (m N) ≤ threshold s) :
    ∃! a, a < N ∧ threshold s < mass s (m a) ∧ mass s (m (a + 1)) ≤ threshold s := by
  have decreasing : Antitone (fun k => m (min k N)) := by
    apply antitone_nat_of_succ_le
    intro k
    by_cases hk : k < N
    · have hnext : k + 1 ≤ N := by omega
      rw [min_eq_left hnext, min_eq_left hk.le]
      have h := down k hk
      omega
    · have hcur : N ≤ k := by omega
      rw [min_eq_right (hcur.trans (Nat.le_succ k)), min_eq_right hcur]
  have decreasingMass : ∀ i j, i ≤ j → j ≤ N → mass s (m j) ≤ mass s (m i) := by
    intro i j hij hj
    have h := decreasing hij
    change m (min j N) ≤ m (min i N) at h
    rw [min_eq_left hj, min_eq_left (hij.trans hj)] at h
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) spacing_nonneg
  let reaches : ∃ b, mass s (m b) ≤ threshold s := ⟨N, finish⟩
  have hb0 : Nat.find reaches ≠ 0 := by
    intro h
    exact start.not_ge (h ▸ Nat.find_spec reaches)
  obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero hb0
  have haN : a < N := by
    have h := Nat.find_min' reaches finish
    omega
  have hbefore : threshold s < mass s (m a) := by
    apply lt_of_not_ge
    apply Nat.find_min reaches
    omega
  have hafter : mass s (m (a + 1)) ≤ threshold s := by
    have h := Nat.find_spec reaches
    rwa [ha] at h
  refine ⟨a, ⟨haN, hbefore, hafter⟩, ?_⟩
  rintro k ⟨hk, hkb, hka⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hbefore.not_ge ((decreasingMass (k + 1) a h haN.le).trans hka)
  · exact hkb.not_ge ((decreasingMass (a + 1) k h hk.le).trans hafter)

/-- The slot phase does not move the centre of the squared radial profile. -/
theorem portDensity_even (d : Mesh s) (line : ℕ) (slot : ℤ) :
    Function.Even (fun t => ‖port d line slot (mass s line + t)‖^2) := by
  intro t
  simp only [port, norm_mul, cis, Complex.norm_exp_I_mul_ofReal, mul_one,
    add_sub_cancel_left, neg_div]
  rw [d.profile.2.1]

theorem centeredPortMoment (d : Mesh s) (line : ℕ) (slot : ℤ) :
    ∫ t : ℝ, t * ‖port d line slot (mass s line + t)‖^2 = 0 := by
  let f : ℝ → ℝ := fun t => t * ‖port d line slot (mass s line + t)‖^2
  have h : (fun t => f (-t)) = fun t => -f t := by
    funext t
    change (-t) * ‖port d line slot (mass s line + -t)‖^2 =
      -(t * ‖port d line slot (mass s line + t)‖^2)
    have he := portDensity_even d line slot t
    change ‖port d line slot (mass s line + -t)‖^2 =
      ‖port d line slot (mass s line + t)‖^2 at he
    rw [he, neg_mul]
  have he : (∫ t, f t) = -(∫ t, f t) := by
    rw [← integral_neg f]
    simpa only [h] using (integral_neg_eq_self f volume).symm
  linarith

variable {P : PartnerPorts.Data x H F d D}

structure Data (Y : Walk x H g) (W : PartnerSplit.Data P) where
  ordinary : ℕ → (ℕ → IdleLaw.Word) → x.H.E
  ordinaryExpansion : ∀ N u, Separated P N u → ∀ f, Amplitude f →
    ⟪x.F.expVec f, ordinary N u⟫_ℂ = ordinaryOverlap c H d N u f
  ordinaryNorm : ∀ N u, Separated P N u → ‖ordinary N u‖ = 1
  vector : ℕ → (ℕ → IdleLaw.Word) → ℕ → D.Index → x.H.E
  product : ∀ N u, Separated P N u → ∀ a < N, ∀ j f, Amplitude f →
    ⟪x.F.expVec f, vector N u a j⟫_ℂ =
      ⟪x.F.expVec f, ordinary N u⟫_ℂ * ⟪x.F.expVec f, P.packet (-(a : ℤ)) j⟫_ℂ
  split : ∀ N u, Separated P N u → ∀ a < N, ∀ j,
    W.split (vector N u a j) = W.tensor.pair (ordinary N u) (P.packet (-(a : ℤ)) j)
  grid : ∀ N u, Separated P N u → ∀ a < N, ∀ j,
    let v := Y.empty (vector N u a j)
    Y.energy.P {price d N u} v = v
  /-- The separate physical-frequency trial on a single occupation column.
  Each occupied slot has a centred radial density. Partner words in the
  fixed slot have the common price, and the ordinary ports are disjoint. -/
  actual : ∀ N u, Separated P N u → ∀ a < N, ∀ j,
    let ν := x.F.energy.law (vector N u a j)
    Integrable (fun e => e/c.mass) ν ∧ firstMoment ν (fun e => e/c.mass) = price d N u

variable {Y : Walk x H g} {W : PartnerSplit.Data P}

def Data.countSpan (T : Data Y W) (N : ℕ) (u : ℕ → IdleLaw.Word) (a : ℕ) :
    Submodule ℂ x.H.E :=
  Submodule.span ℂ (Set.range (T.vector N u a))

/-- The physical count for one history includes every partner basis row. -/
def Data.CountProjection (T : Data Y W) (N : ℕ) (u : ℕ → IdleLaw.Word) (a : ℕ)
    (Q : Op x.H) : Prop :=
  Body.project Q ∧ ∀ v, Q v = v ↔ v ∈ T.countSpan N u a

theorem Data.countIncludes (T : Data Y W) {N : ℕ} {u : ℕ → IdleLaw.Word} {a : ℕ}
    {Q : Op x.H} (hQ : T.CountProjection N u a Q) (j : D.Index) :
    Q (T.vector N u a j) = T.vector N u a j :=
  (hQ.2 _).mpr (Submodule.subset_span (Set.mem_range_self j))

theorem Data.orthogonal (T : Data Y W) {N : ℕ} {u : ℕ → IdleLaw.Word} (hu : Separated P N u)
    {a : ℕ} (ha : a < N) (i j : D.Index) :
    ⟪T.vector N u a i, T.vector N u a j⟫_ℂ = if i = j then 1 else 0 := by
  rw [← W.split.inner_map_map, T.split N u hu a ha i, T.split N u hu a ha j, W.tensor.inner,
    (P.carries (-(a : ℤ))).1]
  simp [inner_self_eq_norm_sq_to_K, T.ordinaryNorm N u hu]

theorem Data.vectorNorm (T : Data Y W) {N : ℕ} {u : ℕ → IdleLaw.Word} (hu : Separated P N u)
    {a : ℕ} (ha : a < N) (j : D.Index) : ‖T.vector N u a j‖ = 1 := by
  have h := T.orthogonal hu ha j j
  simp only [ite_true, inner_self_eq_norm_sq_to_K] at h
  change (Complex.ofReal ‖T.vector N u a j‖)^2 = 1 at h
  rw [← Complex.ofReal_pow, ← Complex.ofReal_one] at h
  have hs : ‖T.vector N u a j‖ ^ 2 = 1 := Complex.ofReal_injective h
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by simpa only [one_pow] using hs)

/-- The walk's energy law of the same physical column is concentrated at its
augmented grid price. -/
theorem Data.gridLaw (T : Data Y W) {N : ℕ} {u : ℕ → IdleLaw.Word} (hu : Separated P N u)
    {a : ℕ} (ha : a < N) (j : D.Index) :
    ∀ᵐ e ∂Y.energy.law (Y.empty (T.vector N u a j)), e = price d N u := by
  let v := Y.empty (T.vector N u a j)
  change ∀ᵐ e ∂Y.energy.law v, e = price d N u
  have h : Y.energy.P {price d N u} v = v := T.grid N u hu a ha j
  rw [← h, QG.Recognition.projLaw Y.energy (measurableSet_singleton _)]
  exact ae_restrict_mem (measurableSet_singleton _)

end QG.Canonical.PartnerHistory
