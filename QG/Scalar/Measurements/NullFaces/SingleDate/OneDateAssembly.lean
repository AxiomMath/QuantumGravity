import QG.Canonical.OneDate
import QG.Scalar.Measurements.Survey.Apparatus.FlatAccess

/-! Monotonicity and assembly of the one-date delivery tests at a fixed mark. -/

noncomputable section

open Filter
open scoped Topology ENNReal

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.ScalarModel.Comm
open QG.ScalarModel.Null QG.Canonical.Null QG.Canonical.Stations

private def enlargeMeasurement {H : Hilbert} {M N : Algebra H} {n : ℕ}
    (h : M ⊆ N) (D : Measurement H M n) : Measurement H N n :=
  ⟨D.effect, D.positive, D.complete, fun i => h (D.access i)⟩

private theorem reliable_mono {H : Hilbert} {M N : Algebra H} {n : ℕ}
    {Φ : Pull (Dits n) H} {qu : Bool} {ε : ℝ}
    (h : M ⊆ N) (hΦ : reliable Φ M qu ε) : reliable Φ N qu ε := by
  cases qu
  · rcases hΦ with ⟨hchannel, p, hp, D, hD⟩
    exact ⟨hchannel, p, hp, enlargeMeasurement h D, hD⟩
  · rcases hΦ with ⟨hchannel, hrecover, D, hD, herr⟩
    exact ⟨hchannel, hrecover, D, fun A => h (hD A), herr⟩

variable {c : Constants} {x : Realized c}

/-- The original encoder and whole delivered-state budget work on the larger algebra. -/
theorem paid_mono_access {M N : Algebra x.H} {qu every : Bool} {m ε s : ℝ}
    (h : M ⊆ N) (hs : paid x M qu every m ε s) : paid x N qu every m ε s := by
  rcases hs with ⟨n, hn, hr, Φ, hΦ, hmean⟩
  exact ⟨n, hn, hr, Φ, reliable_mono h hΦ, hmean⟩

/-- The same ensemble or reference, channels, states, and budget work
on the larger algebra. Only accessibility of the read is enlarged. -/
theorem information_mono_access {M N : Algebra x.H} {qu : Bool} {m : ℝ} {s : ℝ≥0∞}
    (h : M ⊆ N) (hs : information x M qu m s) : information x N qu m s := by
  cases qu
  · rcases hs with ⟨a, n, D, hmean, heq⟩
    exact ⟨a, n, enlargeMeasurement h D, hmean, heq⟩
  · rcases hs with ⟨ρ, hmean, K, L, J, σ, hρ, n, Y, A, D, Λ, τ, hD, hprod, hτ, hinfo⟩
    exact ⟨ρ, hmean, K, L, J, σ, hρ, n, Y, A, D, Λ, τ,
      fun B => h (hD B), hprod, hτ, hinfo⟩

/-- The reliable and information converses on an outer algebra. -/
def SizeUpper (M : Algebra x.H) (ε C m : ℝ) : Prop :=
  ∀ qu : Bool,
    (∀ s, paid x M qu false m ε s → s ≤ C*m^2) ∧
    (∀ s, information x M qu m s → s ≤ ENNReal.ofReal (C*m^(65/32:ℝ)))

/-- The reliable and information witnesses on an inner algebra. -/
def SizeLower (M : Algebra x.H) (ε C m : ℝ) : Prop :=
  ∀ qu : Bool,
    (∃ s ≥ m^2/C, paid x M qu false m ε s) ∧
    (∃ s, ENNReal.ofReal (m^(65/32:ℝ)/C) ≤ s ∧ information x M qu m s)

/-- One constant suffices even when the two comparison bounds were proved independently. -/
theorem sizes_of_access_bounds {I M O : Algebra x.H} {ε Cᵢ Cₒ m : ℝ}
    (hIM : I ⊆ M) (hMO : M ⊆ O) (hCᵢ : 0 < Cᵢ) (hm : 0 ≤ m)
    (hLower : SizeLower I ε Cᵢ m) (hUpper : SizeUpper O ε Cₒ m) :
    sizes x M ε (max Cᵢ Cₒ) m := by
  intro qu
  obtain ⟨⟨s, hs, hpaid⟩, r, hr, hinfo⟩ := hLower qu
  obtain ⟨hpaidUpper, hinfoUpper⟩ := hUpper qu
  have hpow := Real.rpow_nonneg hm (65/32 : ℝ)
  refine ⟨?_, ⟨s, ?_, paid_mono_access hIM hpaid⟩, ?_,
    ⟨r, ?_, information_mono_access hIM hinfo⟩⟩
  · intro k hk
    exact (hpaidUpper k (paid_mono_access hMO hk)).trans
      (mul_le_mul_of_nonneg_right (le_max_right Cᵢ Cₒ) (sq_nonneg m))
  · exact (div_le_div_of_nonneg_left (sq_nonneg m) hCᵢ (le_max_left Cᵢ Cₒ)).trans hs
  · intro k hk
    exact (hinfoUpper k (information_mono_access hMO hk)).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right Cᵢ Cₒ) hpow))
  · exact (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hpow hCᵢ (le_max_left Cᵢ Cₒ))).trans hr

variable {e : QG.Canonical.Background x} {H : Harmonics} {b C : ℝ} {z : Label}
  {D : Diamond e b z} {positive : Bool}

/-- Profile inclusions transport to operator-algebra inclusions at the same mark. -/
theorem atMark_mono_profiles (w : Field x) (V : Inverse H D positive C)
    (S : History → Tangent) (L t : ℝ) {A A' : Set Profile}
    (h : A ⊆ A') : atMark w V S L t A ⊆ atMark w V S L t A' := by
  have ho := Set.image_mono (f := observed w V S L t) h
  intro T hT U hU
  apply hT U
  intro W hW
  rcases hW with hW | ⟨W', hW', rfl⟩
  · exact hU W (Or.inl (ho hW))
  · exact hU _ (Or.inr ⟨W', ho hW', rfl⟩)

/-- A bound uniform in the budget window and the marks of a compact slab. -/
def UniformMarkBudget (slab : Set ℝ) (M : ℝ → ℝ → Algebra x.H)
    (bound : Algebra x.H → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ K, IsCompact K → K ⊆ slab → ∀ ε ∈ Set.Ico (0:ℝ) 1, ∀ r > 1,
    ∃ C > (0:ℝ), ∀ᶠ m in atTop, ∀ B ∈ Set.Icc (m/r) (r*m), ∀ t ∈ K,
      bound (M B t) ε C m

private theorem uniform_sizes_of_comparison {slab : Set ℝ}
    {I M O : ℝ → ℝ → Algebra x.H}
    (hIM : ∀ B t, I B t ⊆ M B t) (hMO : ∀ B t, M B t ⊆ O B t)
    (hLower : UniformMarkBudget slab I SizeLower)
    (hUpper : UniformMarkBudget slab O SizeUpper) :
    UniformMarkBudget slab M (sizes x) := by
  intro K hK hslab ε hε r hr
  obtain ⟨Cᵢ, hCᵢ, hLower⟩ := hLower K hK hslab ε hε r hr
  obtain ⟨Cₒ, hCₒ, hUpper⟩ := hUpper K hK hslab ε hε r hr
  refine ⟨max Cᵢ Cₒ, hCₒ.trans_le (le_max_right _ _), ?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), hLower, hUpper] with m hm hl hu B hB t ht
  exact sizes_of_access_bounds (hIM B t) (hMO B t) hCᵢ hm (hl B hB t ht) (hu B hB t ht)

/-- A converse on the full face and witnesses on the full face and on
each admissible patch give the budget tests for all intermediate accesses. -/
theorem budgets_of_mark_bounds (w : Field x) (S : History → Tangent)
    (V : Inverse H D positive C)
    (hUpper : UniformMarkBudget D.slab
      (fun B t => atMark w V S (B*c.length/b) t {Y | completed D.B Y}) SizeUpper)
    (hFullLower : UniformMarkBudget D.slab
      (fun B t => atMark w V S (B*c.length/b) t {Y | completed D.B Y}) SizeLower)
    (hPatchLower : ∀ (I : Set ℝ) (O : Disk), IsOpen I → I.Nonempty →
      closure I ⊆ Set.Ioo 0 D.B → UniformMarkBudget D.slab
        (fun B t => atMark w V S (B*c.length/b) t (patch H D I O)) SizeLower) :
    QG.Canonical.Comm.budgets w S V := by
  intro A hA
  rcases hA with rfl | ⟨I, O, hI, hne, hcl, hIA, hAO⟩
  · exact uniform_sizes_of_comparison (fun _ _ => Set.Subset.rfl)
      (fun _ _ => Set.Subset.rfl) hFullLower hUpper
  · exact uniform_sizes_of_comparison
      (fun B t => atMark_mono_profiles w V S (B*c.length/b) t hIA)
      (fun B t => atMark_mono_profiles w V S (B*c.length/b) t hAO)
      (hPatchLower I O hI hne hcl) hUpper

/-- The sharp reliable converse on an outer family. -/
def SharpUpper (M : ℝ → Algebra x.H) : Prop :=
  ∀ ε ∈ Set.Ico (0:ℝ) 1, ∀ r > (0:ℝ), ∀ B : ℝ → ℝ,
    Tendsto (fun m => B m/m) atTop (𝓝 r) → ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∀ qu s,
      paid x (M (B m)) qu false m ε s → s ≤ (coefficient r ε+δ)*m^2

/-- The sharp reliable witness on an inner family, with every input
charged in the exact zero-error case. -/
def SharpLower (M : ℝ → Algebra x.H) : Prop :=
  ∀ ε ∈ Set.Ico (0:ℝ) 1, ∀ r > (0:ℝ), ∀ B : ℝ → ℝ,
    Tendsto (fun m => B m/m) atTop (𝓝 r) → ∀ δ > (0:ℝ), ∀ᶠ m in atTop, ∀ qu,
      ∃ s ≥ (coefficient r ε-δ)*m^2, paid x (M (B m)) qu (decide (ε=0)) m ε s

/-- Inner and outer radii may differ from the tested radius while
approaching the same radius-to-budget ratio. -/
theorem sharp_of_tight_access {I M O : ℝ → Algebra x.H}
    (hLower : SharpLower I) (hUpper : SharpUpper O)
    (hTight : ∀ r > (0:ℝ), ∀ B : ℝ → ℝ,
      Tendsto (fun m => B m/m) atTop (𝓝 r) → ∃ Bᵢ Bₒ : ℝ → ℝ,
        Tendsto (fun m => Bᵢ m/m) atTop (𝓝 r) ∧
        Tendsto (fun m => Bₒ m/m) atTop (𝓝 r) ∧
        ∀ᶠ m in atTop, I (Bᵢ m) ⊆ M (B m) ∧ M (B m) ⊆ O (Bₒ m)) :
    sharp x M := by
  intro ε hε r hr B hB δ hδ
  obtain ⟨Bᵢ, Bₒ, hi, ho, haccess⟩ := hTight r hr B hB
  filter_upwards [haccess, hLower ε hε r hr Bᵢ hi δ hδ, hUpper ε hε r hr Bₒ ho δ hδ]
    with m h hl hu qu
  obtain ⟨s, hs, hp⟩ := hl qu
  exact ⟨fun k hk => hu qu k (paid_mono_access h.2 hk), s, hs, paid_mono_access h.1 hp⟩

/-- Assemble delivery on the selected prior and a single flat inverse. All flat
access, budget and sharp-price tests refer to that inverse at the prescribed dilation. -/
theorem delivery_of_mark_tests {χ : Test} (P : Prior e χ b H) (w : Field x)
    (S : History → Tangent) {D₀ : Diamond e b 0} (V : Inverse H D₀ false P.C)
    (hPrior : ∀ θ : P.box, QG.Canonical.Comm.budgets w S (P.right θ.val θ.property))
    (hFace : AtFace w S V) (hFlat : QG.Canonical.Comm.budgets w S V)
    (hSharp : sharp x (fun B => atMark w V S (B*c.length/b) 0 {Y | completed D₀.B Y}))
    (hWard : ∀ B > (0:ℝ), FlatWardData V S B) :
    QG.Canonical.Comm.delivery w e S P := by
  exact ⟨hPrior, D₀, V, hFace, hFlat, hSharp,
    fun B hB => flatAccess_of_ward w V S hB (hWard B hB)⟩

end QG.Scalar.Laboratory
