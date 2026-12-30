import QG.Scalar.Fields.Transfers.MovingEnergyDilation

/-! Ordered products on the common domain of the shifted energy powers. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Spectral

variable {H : Hilbert}

/-- The common domain of all shifted integer powers of the free energy. -/
def movingEnergyCore (E : Spectrum H) : Submodule ℂ H.E :=
  ⨅ m : ℕ, (E.power m).domain

/-- The unbounded graph weight acts linearly on its common domain. -/
def movingCorePower (E : Spectrum H) (m : ℕ) : movingEnergyCore E →ₗ[ℂ] H.E :=
  (E.power m).toFun.comp (Submodule.inclusion (iInf_le _ m))

theorem movingCorePower_graph (E : Spectrum H) (m : ℕ) (v : movingEnergyCore E) :
    Graph (E.power m) v.1 (movingCorePower E m v) :=
  ⟨iInf_le (fun n : ℕ => (E.power n).domain) m v.2, rfl⟩

/-- Restrict an actual graph-preserving Hilbert space operator to the
common domain. The underlying Hilbert vector is its original action. -/
def movingCoreRestrict {E : Spectrum H} (T : Op H)
    (hT : ∀ (m : ℕ) (v : movingEnergyCore E), ∃ w, Graph (E.power m) (T v.1) w) :
    Module.End ℂ (movingEnergyCore E) where
  toFun v := ⟨T v.1, (Submodule.mem_iInf _).mpr fun m => (hT m v).choose_spec.choose⟩
  map_add' v w := Subtype.ext (T.map_add v.1 w.1)
  map_smul' a v := Subtype.ext (map_smul T a v.1)

/-- A graph comparison at output order `m` and input order `n`. -/
def movingCoreBound {E : Spectrum H} (T : Module.End ℂ (movingEnergyCore E))
    (m n : ℕ) (C : ℝ) : Prop :=
  ∀ v, ‖movingCorePower E m (T v)‖ ≤ C * ‖movingCorePower E n v‖

/-- Realize a partial operator on the common energy domain when each
graph price is proved for its original action. -/
theorem movingCore_lift {E : Spectrum H} (K : PartialOp H) (loss : ℕ) (C : ℕ → ℝ)
    (hK : ∀ (m : ℕ) (v : movingEnergyCore E), ∃ y,
      Graph K v.1 y ∧ E.graphBound m y (C m * ‖movingCorePower E (m+loss) v‖)) :
    ∃ T : Module.End ℂ (movingEnergyCore E), (∀ v, Graph K v.1 (T v).1) ∧
      ∀ m, movingCoreBound T m (m+loss) (C m) := by
  have hDom : movingEnergyCore E ≤ K.domain := by
    intro v hv
    obtain ⟨y, hy, _⟩ := hK 0 ⟨v, hv⟩
    exact graphExists.mpr ⟨y, hy⟩
  let F := K.toFun.comp (Submodule.inclusion hDom)
  have hF (v : movingEnergyCore E) : Graph K v.1 (F v) := ⟨hDom v.2, rfl⟩
  have hRange (v : movingEnergyCore E) : F v ∈ movingEnergyCore E := by
    apply (Submodule.mem_iInf _).mpr
    intro m
    obtain ⟨y, hy, z, hz, _⟩ := hK m v
    rw [graphUnique (hF v) hy]
    exact graphExists.mpr ⟨z, hz⟩
  let T := F.codRestrict (movingEnergyCore E) hRange
  refine ⟨T, hF, fun m v => ?_⟩
  obtain ⟨y, hy, z, hz, hzn⟩ := hK m v
  have hy' : (T v).1 = y := graphUnique (hF v) hy
  have hGraph := movingCorePower_graph E m (T v)
  rw [hy'] at hGraph
  rw [graphUnique hGraph hz]
  exact hzn

theorem movingCoreBound_add {E : Spectrum H}
    {T U : Module.End ℂ (movingEnergyCore E)} {m n : ℕ} {a b : ℝ}
    (hT : movingCoreBound T m n a) (hU : movingCoreBound U m n b) :
    movingCoreBound (T+U) m n (a+b) := by
  intro v
  simp only [LinearMap.add_apply, map_add, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hT v) (hU v))

theorem movingCoreBound_mul {E : Spectrum H}
    {T U : Module.End ℂ (movingEnergyCore E)} {m k n : ℕ} {a b : ℝ}
    (ha : 0 ≤ a) (hT : movingCoreBound T m k a) (hU : movingCoreBound U k n b) :
    movingCoreBound (T*U) m n (a*b) := by
  intro v
  change ‖movingCorePower E m (T (U v))‖ ≤ _
  exact ((hT (U v)).trans (mul_le_mul_of_nonneg_left (hU v) ha)).trans_eq (mul_assoc _ _ _).symm

theorem movingCoreBound_smul {E : Spectrum H}
    {T : Module.End ℂ (movingEnergyCore E)} {m n : ℕ} {a : ℝ}
    (b : ℂ) (hT : movingCoreBound T m n a) :
    movingCoreBound (b • T) m n (‖b‖*a) := by
  intro v
  simp only [LinearMap.smul_apply, map_smul, norm_smul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hT v) (norm_nonneg _)

theorem movingCoreBound_mono {E : Spectrum H}
    {T : Module.End ℂ (movingEnergyCore E)} {m n : ℕ} {a b : ℝ}
    (hab : a ≤ b) (hT : movingCoreBound T m n a) :
    movingCoreBound T m n b :=
  fun v => (hT v).trans (mul_le_mul_of_nonneg_right hab (norm_nonneg _))

/-- Reading an earlier energy graph from a higher input graph costs one. -/
theorem movingCoreBound_mono_input {E : Spectrum H} (hE : E.nonnegative)
    {T : Module.End ℂ (movingEnergyCore E)} {m n p : ℕ} (hn : n ≤ p) {C : ℝ}
    (hC : 0 ≤ C) (hT : movingCoreBound T m n C) :
    movingCoreBound T m p C := by
  intro v
  obtain ⟨w, hw, hwN⟩ := powerMono hE (show (n : ℝ) ≤ p by exact_mod_cast hn)
    (movingCorePower_graph E p v)
  rw [← graphUnique (movingCorePower_graph E n v) hw] at hwN
  exact (hT v).trans (mul_le_mul_of_nonneg_left hwN hC)

/-- The quadratic expansion of an ordered product on the common energy
domain. Every term retains the original order of the factors. A bound
for the right-hand actual operator controls the left-hand remainder. -/
theorem movingCore_ordered_product {E : Spectrum H}
    (T U T₀ T₁ T₂ U₀ U₁ U₂ : Module.End ℂ (movingEnergyCore E))
    {m k n : ℕ} {ε a b ar br B : ℝ} (hε : ε ∈ Set.Icc (0 : ℝ) 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (har : 0 ≤ ar)
    (hT₀ : movingCoreBound T₀ m k a) (hT₁ : movingCoreBound T₁ m k a)
    (hT₂ : movingCoreBound T₂ m k a)
    (hU₁ : movingCoreBound U₁ k n b)
    (hU₂ : movingCoreBound U₂ k n b) (hU : movingCoreBound U k n B)
    (hT : movingCoreBound (T - (T₀ + (ε : ℂ) • T₁ + (ε : ℂ)^2 • T₂)) m k (ar*ε^3))
    (hUr : movingCoreBound (U - (U₀ + (ε : ℂ) • U₁ + (ε : ℂ)^2 • U₂)) k n (br*ε^3)) :
    movingCoreBound
      (T*U - (T₀*U₀ + (ε : ℂ) • (T₀*U₁ + T₁*U₀) +
        (ε : ℂ)^2 • (T₀*U₂ + T₁*U₁ + T₂*U₀)))
      m n ((ar*B + 3*a*br + 3*a*b) * ε^3) := by
  let e : ℂ := ε
  let P := T₀ + e • T₁ + e^2 • T₂
  let Q := U₀ + e • U₁ + e^2 • U₂
  have he : ‖e‖ = ε := by dsimp [e]; rw [Complex.norm_real, Real.norm_of_nonneg hε.1]
  have hε₂ : ε^2 ≤ 1 := pow_le_one₀ hε.1 hε.2
  have hP : movingCoreBound P m k (3*a) := by
    have h := movingCoreBound_add (movingCoreBound_add hT₀ (movingCoreBound_smul e hT₁))
      (movingCoreBound_smul (e^2) hT₂)
    simp only [norm_pow, he] at h
    apply movingCoreBound_mono _ h
    linarith [mul_le_mul_of_nonneg_right hε.2 ha, mul_le_mul_of_nonneg_right hε₂ ha]
  have hI := movingCoreBound_mul (mul_nonneg har (pow_nonneg hε.1 _)) hT hU
  have hII := movingCoreBound_mul (by positivity : 0 ≤ 3*a) hP hUr
  have hIII := movingCoreBound_smul (e^3) (movingCoreBound_add
    (movingCoreBound_mul ha hT₁ hU₂) (movingCoreBound_mul ha hT₂ hU₁))
  have hIV := movingCoreBound_smul (e^4) (movingCoreBound_mul ha hT₂ hU₂)
  simp only [norm_pow, he] at hIII hIV
  have hTotal := movingCoreBound_add (movingCoreBound_add (movingCoreBound_add hI hII) hIII) hIV
  have hEq : T*U - (T₀*U₀ + e • (T₀*U₁ + T₁*U₀) + e^2 • (T₀*U₂ + T₁*U₁ + T₂*U₀)) =
      (T - P)*U + P*(U - Q) + e^3 • (T₁*U₂ + T₂*U₁) + e^4 • (T₂*U₂) := by
    apply LinearMap.ext
    intro v
    simp only [P, Q, LinearMap.sub_apply, Module.End.mul_apply, LinearMap.add_apply,
      LinearMap.smul_apply, map_add, map_sub, map_smul, smul_add, smul_smul, ← pow_add]
    module
  rw [hEq]
  apply movingCoreBound_mono _ hTotal
  have hε₄ : ε^4 ≤ ε^3 := by
    rw [show (4 : ℕ) = 3+1 from rfl, pow_succ]
    exact mul_le_of_le_one_right (pow_nonneg hε.1 _) hε.2
  calc
    _ ≤ ar * ε^3 * B + 3*a*(br*ε^3) + ε^3*(a*b+a*b) + ε^3*(a*b) :=
      add_le_add_right (mul_le_mul_of_nonneg_right hε₄ (mul_nonneg ha hb)) _
    _ = _ := by ring

end QG.Scalar.Fields
