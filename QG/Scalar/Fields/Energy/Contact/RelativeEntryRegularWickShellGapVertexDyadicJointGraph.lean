import QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicJointColour

/-! Exact joint energy-number graphs of the physical colour evolution. -/

noncomputable section

open Filter MeasureTheory NormedSpace Set
open scoped Classical ContDiff InnerProductSpace Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral
open private wickVertexDyadic_shellEnergy_bounded from
  QG.Scalar.Fields.Energy.Contact.RelativeEntryRegularWickShellGapVertexDyadicEnergyNormalization

/-- The free energy and exact particle number on each physical sector. -/
def wickVertexDyadic_jointLabel (ħ : ℝ) : ShellObservable (ℝ × ℝ) where
  value n k := ((freeTotal ħ k).1,(n : ℝ))
  measurable n := ((wickVertexDyadic_energyLabel ħ).measurable n).prodMk measurable_const
  perm n σ k := congrArg (fun e : ℝ => (e,(n : ℝ))) ((wickVertexDyadic_energyLabel ħ).perm n σ k)

/-- The homogeneous energy weight times the shifted number weight. -/
def wickVertexDyadic_jointSymbol (pE pN : ℝ) (z : ℝ × ℝ) : ℂ :=
  ((|z.1|^pE * (1+|z.2|)^pN : ℝ) : ℂ)

private theorem jointSymbol_measurable {pE pN : ℝ} (hpE : 0 ≤ pE) (hpN : 0 ≤ pN) :
    Measurable (wickVertexDyadic_jointSymbol pE pN) :=
  Complex.continuous_ofReal.measurable.comp
    ((((Real.continuous_rpow_const hpE).comp continuous_fst.abs).mul
      ((Real.continuous_rpow_const hpN).comp (continuous_const.add continuous_snd.abs))).measurable)

private theorem jointProduct_borel {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    IsBoundedBorel (fun z : ℝ × ℝ => f z.1 * g z.2) :=
  bbMul ⟨hf.1.comp measurable_fst, hf.2.choose, fun z => hf.2.choose_spec z.1⟩
    ⟨hg.1.comp measurable_snd, hg.2.choose, fun z => hg.2.choose_spec z.2⟩

private theorem jointProduct_bounded {H : Hilbert} (S : Sectors H) (ħ : ℝ)
    {f g : ℝ → ℂ} (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) :
    ((wickVertexDyadic_jointLabel ħ).spectral S).bounded (fun z : ℝ × ℝ => f z.1 * g z.2) =
      ((S.fock ħ).energy.bounded f).comp ((S.fock ħ).number.bounded g) := by
  ext v
  apply S.ext
  intro n
  let v' := (S.fock ħ).number.bounded g v
  filter_upwards [(wickVertexDyadic_jointLabel ħ).spectral_bounded S (jointProduct_borel hf hg) n v,
    wickVertexDyadic_shellEnergy_bounded S ħ hf n v',
    ShellObservable.number.spectral_bounded S hg n v] with k hj hE hN
  change S.wave n _ k = S.wave n ((S.fock ħ).energy.bounded f v') k
  rw [hj, hE, show S.wave n v' k = g n • S.wave n v k from hN, smul_smul]
  rfl

private theorem jointGraph_of_cutoffBound {H : Hilbert} (E : Spectral H (ℝ × ℝ))
    {f : ℝ × ℝ → ℂ} (hf : Measurable f) (g : ℕ → ℝ × ℝ → ℂ)
    (hg : ∀ n, IsBoundedBorel (g n))
    (hDom : ∀ (u : H.E) n, ∀ᵐ x ∂E.law u, ‖g n x‖ ≤ ‖f x‖)
    (hLim : ∀ u : H.E, ∀ᵐ x ∂E.law u, Tendsto (fun n => g n x) atTop (𝓝 (f x)))
    (V : Unitary H H) {L : ℝ} (hL : 0 ≤ L)
    (h : ∀ (u : H.E) n, ‖E.bounded (g n) (V u)‖ ≤ L * ‖E.bounded (g n) u‖)
    {u w : H.E} (hw : Graph (E.mult f) u w) :
    ∃ z, Graph (E.mult f) (V u) z ∧ ‖z‖ ≤ L * ‖w‖ := by
  apply graphOfCutBound (l := atTop) hf (fun n => (hg n).1) (hLim (V u))
  apply Frequently.of_forall
  intro n
  have hgn := graphBounded E (hg n) u
  have hle : ‖E.bounded (g n) u‖ ≤ ‖w‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [graphNorm E (hg n).1 hgn, graphNorm E hf hw]
    exact integral_mono_ae ((E.domain _ (hg n).1 u).mp hgn.choose)
      ((E.domain _ hf u).mp hw.choose)
      ((hDom u n).mono fun x hx => pow_le_pow_left₀ (norm_nonneg _) hx 2)
  exact ⟨_, graphBounded E (hg n) (V u), (h u n).trans (mul_le_mul_of_nonneg_left hle hL)⟩

/-- The maximal joint spectral graph acts on the original Fock sectors
by the specified homogeneous energy and shifted number powers. -/
theorem wickVertexDyadic_jointGraph_sector {H : Hilbert} (S : Sectors H) {ħ : ℝ}
    (hħ : 0 ≤ ħ) {pE pN : ℝ} (hpE : 0 ≤ pE) (hpN : 0 ≤ pN) (v w : H.E) :
    Graph (((wickVertexDyadic_jointLabel ħ).spectral S).mult
      (wickVertexDyadic_jointSymbol pE pN)) v w ↔
    ∀ n, ∀ᵐ k ∂volume,
      S.wave n w k = (((freeTotal ħ k).1^pE * (1+(n : ℝ))^pN : ℝ) : ℂ) • S.wave n v k := by
  rw [(wickVertexDyadic_jointLabel ħ).spectral_graph S (jointSymbol_measurable hpE hpN) v w]
  apply forall_congr'
  intro n
  apply eventually_congr
  exact Eventually.of_forall fun k => by
    have h := (norm_nonneg (freeTotal ħ k).2).trans (freeTotal_mem_cone hħ k)
    simp only [wickVertexDyadic_jointLabel, wickVertexDyadic_jointSymbol, abs_of_nonneg h,
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]

set_option maxHeartbeats 950000 in
/-- The exact signed physical colour limit preserves the maximal joint
energy-number graph with the same stage envelope as the energy bound. -/
theorem wickVertexDyadic_physicalColour_jointGraph {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0)
    {C₁ C₂ : ℝ} (hC₁ : 0 < C₁) (hC₂ : 0 < C₂) (qE qN : ℕ) :
    ∃ K : ℝ, 0 ≤ K ∧
    ∀ {H : Hilbert} (S : Sectors H) (d : ℕ) (ℓ : ℕ → ℝ)
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ) (F : ℕ → ℕ → ℝ)
    (D : ℕ → ℝ) (_hD : ∀ j, 0 ≤ D j) (i : Fin 2) {B : ℝ}, 0 ≤ B →
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    (∀ n, 1 ≤ ℓ n) →
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n a, |F n a| ≤ 1) →
    (∀ n, ℓ n^(123+qE) * Real.sqrt ((cap n : ℝ)+1)/r n ≤ B) →
    ∀ (U : ℕ → ℕ → Op H),
    (∀ j n u v, ⟪u, U j n v⟫_ℂ =
      wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
    let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M,
      wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2) (U j n + (U j n).adjoint)
    ∀ (W : ℕ → ℝ → Unitary H H) (V : ℝ → Unitary H H),
    (∀ M (t : ℝ) (u : H.E), Tendsto
      (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
    (∀ u : H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
    ∀ {pE pN : ℝ}, 0 ≤ pE → pE ≤ (qE : ℝ) → 0 ≤ pN → pN ≤ (qN : ℝ) →
    ∀ (t : ℝ) {u w : H.E},
      let T := ((wickVertexDyadic_jointLabel c.hbar).spectral S).mult
        (wickVertexDyadic_jointSymbol pE pN)
      Graph T u w →
      ∃ z, Graph T (V t u) z ∧ ‖z‖ ≤ Real.exp ((K*B)*|t|) * ‖w‖ := by
  obtain ⟨K, hK, hPre⟩ := wickVertexDyadic_jointRelative_prefix C c R hρ hρ₀ hρ₁ hC₁ hC₂ qE qN
  refine ⟨K*c.hbar⁻¹, by positivity [c.quantum], ?_⟩
  intro H S d ℓ I cap F D hD i B hB r hℓ hI hF hPrice U hU A W V hW hV pE pN hpE hqE hpN hqN t u w T hu
  let E := (wickVertexDyadic_jointLabel c.hbar).spectral S
  let f := wickVertexDyadic_jointSymbol pE pN
  let gE (n : ℕ) := wickVertexDyadic_homogeneousCut pE ((n : ℝ)+1)
  let gN (n : ℕ) (z : ℝ) := wickVertexDyadic_homogeneousCut pN ((n : ℝ)+1) (1+|z|)
  let g (n : ℕ) (z : ℝ × ℝ) := gE n z.1 * gN n z.2
  have hgE (n : ℕ) : IsBoundedBorel (gE n) := by
    simpa only [gE, max_eq_right (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)] using
      wickVertexDyadic_homogeneousCut_borel hpE ((n : ℝ)+1)
  have hgN (n : ℕ) : IsBoundedBorel (gN n) := by
    obtain ⟨hMeas, k, hk⟩ := wickVertexDyadic_homogeneousCut_borel hpN ((n : ℝ)+1)
    rw [max_eq_right (by positivity : (0 : ℝ) ≤ (n : ℝ)+1)] at hMeas hk
    exact ⟨hMeas.comp (measurable_const.add continuous_abs.measurable), k, fun z => hk (1+|z|)⟩
  have hg (n : ℕ) : IsBoundedBorel (g n) := jointProduct_borel (hgE n) (hgN n)
  have h₁ (z : ℝ × ℝ) : 0 ≤ |z.1|^pE := Real.rpow_nonneg (abs_nonneg _) _
  have h₂ (z : ℝ × ℝ) : 0 ≤ (1+|z.2|)^pN := Real.rpow_nonneg (by positivity) _
  have hDom (v : H.E) (n : ℕ) : ∀ᵐ z ∂E.law v, ‖g n z‖ ≤ ‖f z‖ := by
    apply Eventually.of_forall
    intro z
    have hcap₁ : 0 ≤ min (|z.1|^pE) ((n : ℝ)+1) := le_min (h₁ z) (by positivity)
    have hcap₂ : 0 ≤ min ((1+|z.2|)^pN) ((n : ℝ)+1) := le_min (h₂ z) (by positivity)
    simp only [g, gE, gN, wickVertexDyadic_homogeneousCut,
      abs_of_nonneg (by positivity : 0 ≤ 1+|z.2|), norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hcap₁, Real.norm_of_nonneg hcap₂,
      f, wickVertexDyadic_jointSymbol, Real.norm_of_nonneg (mul_nonneg (h₁ z) (h₂ z))]
    exact mul_le_mul (min_le_left _ _) (min_le_left _ _) hcap₂ (h₁ z)
  have hLim (v : H.E) : ∀ᵐ z ∂E.law v, Tendsto (fun n => g n z) atTop (𝓝 (f z)) := by
    apply Eventually.of_forall
    intro z
    obtain ⟨m, hm⟩ := exists_nat_gt (max (|z.1|^pE) ((1+|z.2|)^pN))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have hmn : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
    have hE : |z.1|^pE ≤ (n : ℝ)+1 := by linarith [le_max_left (|z.1|^pE) ((1+|z.2|)^pN)]
    have hN : (1+|z.2|)^pN ≤ (n : ℝ)+1 := by linarith [le_max_right (|z.1|^pE) ((1+|z.2|)^pN)]
    simp only [f, wickVertexDyadic_jointSymbol, g, gE, gN, wickVertexDyadic_homogeneousCut,
      abs_of_nonneg (by positivity : 0 ≤ 1+|z.2|), min_eq_left hE, min_eq_left hN, Complex.ofReal_mul]
  have hSelf (M j : ℕ) : IsSelfAdjoint (A M j) := by
    unfold A
    rw [IsSelfAdjoint, star_sum]
    refine Finset.sum_congr rfl fun n _ => wickVertexDyadic_projectedShell_selfAdjoint S c.hbar
      (C₁/r n) (C₂/(r n)^2) _ ?_
    change star (U j n + star (U j n)) = U j n + star (U j n)
    rw [star_add, star_star, add_comm]
  have hTime (s : ℝ) : (-c.hbar⁻¹)*s = -s/c.hbar := by rw [div_eq_mul_inv]; ring
  have hV' (s : ℝ) (v : H.E) : Tendsto (fun M => W M ((-c.hbar⁻¹)*s) v) atTop (𝓝 (V s v)) := by
    rw [hTime]
    exact (hV v).tendsto_at s
  apply jointGraph_of_cutoffBound E (jointSymbol_measurable hpE hpN) g hg hDom hLim (V t)
    (Real.exp_nonneg _) ?_ hu
  intro v n
  have hComm (M j : ℕ) (z : H.E) :
      ‖E.bounded (g n) (A M j z) - A M j (E.bounded (g n) z)‖ ≤ K*B*‖E.bounded (g n) z‖ := by
    rw [show E.bounded (g n) = ((S.fock c.hbar).energy.bounded (gE n)).comp
        ((S.fock c.hbar).number.bounded (gN n)) from jointProduct_bounded S c.hbar (hgE n) (hgN n)]
    exact hPre S d ℓ (wickVertexDyadic_colourBlockPrefix d i M) I cap F (hD j) hB
      (fun n _ => hℓ n) (fun n _ => hI n) hF (fun n _ => hPrice n) (U j) (hU j)
      hpE hqE (by positivity) hpN hqN (by positivity) z
  simpa only [abs_neg, abs_of_nonneg (inv_nonneg.mpr c.quantum.le), mul_right_comm K B c.hbar⁻¹]
    using wickVertexDyadic_colourFlow_cutoffBound A hSelf (E.bounded (g n)) hComm W V
      (-c.hbar⁻¹) hW hV' t v

end QG.Scalar.Fields
