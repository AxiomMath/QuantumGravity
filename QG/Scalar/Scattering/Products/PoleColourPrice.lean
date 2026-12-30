import QG.Scalar.Scattering.Products.PoleShell
import QG.Scalar.Scattering.Products.PoleShellClip
import QG.Scalar.Scattering.Products.PoleColourLimit
import QG.Scalar.Scattering.Products.PoleDyadTail
import QG.Scalar.Scattering.Products.PoleGraphAll

/-! The graph of the physical splitting generator on the whole
one-particle subspace. Only dyads meeting the incident annulus enter
its shrinking-band bound. -/

noncomputable section
open Set Filter MeasureTheory NormedSpace
open scoped Topology ContDiff InnerProductSpace
namespace QG.Scalar.Scattering
open ScalarModel Fields Boson Recognition

variable {c : Constants} {x : Realized c}

/-- Applied bounds on the physical time group with its actual Stone spectrum. -/
def SingleColour (p : Packets x) (V : ℝ → Unitary x.H x.H) : Prop :=
  ∃ G : Spectrum x.H, Stone G (fun t => V (-t*c.hbar)) ∧
    (∀ g, Amplitude g → ∃ w, Graph G.operator (p.single g) w ∧ ‖w‖ ≤ c.hbar/8 * normAmp g) ∧
    ∀ a b : ℝ, 0 < a → a < b → ∀ ε > (0 : ℝ), ∀ᶠ L in atTop,
      ∀ g, Amplitude g → inBand (a/L) (b/L) g →
        ∃ w, Graph G.operator (p.single g) w ∧ ‖w‖ ≤ L^(-1+ε) * normAmp g

private theorem colour_single_sum {H : Hilbert} (u : H.E) (T : ℕ → Op H) (I : Finset ℕ)
    (K : ℕ → ℝ) (hK : ∀ n, ‖T n u‖ ≤ K n * ‖u‖) (P : ℕ → Prop)
    (hP : ∀ n, ¬P n → T n u = 0) {B : ℝ}
    (hs : ∀ J : Finset ℕ, (∀ n ∈ J, P n) → ∑ n ∈ J, K n ≤ B) :
    ‖(∑ n ∈ I, T n) u‖ ≤ B * ‖u‖ := by
  classical
  let J := I.filter P
  have he : ∑ n ∈ J, T n u = ∑ n ∈ I, T n u := by
    refine Finset.sum_subset (Finset.filter_subset _ _) fun n hn h => hP n ?_
    exact fun hp => h (Finset.mem_filter.mpr ⟨hn, hp⟩)
  rw [sum_apply, ← he]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun n _ => hK n)).trans ?_)
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs J fun _ hn => (Finset.mem_filter.mp hn).2) (norm_nonneg _)

private theorem colour_length {j s : ℝ} (hj : 3 ≤ j) (hs : j ≤ 1 + Real.log (1+s)) :
    1 ≤ wickVertexDyadicStageLength j ∧
      wickVertexDyadicStageLength j ≤ 3 + Real.log (1+s) := by
  have h := Real.log_nonneg (show 1 ≤ j by linarith)
  unfold wickVertexDyadicStageLength
  constructor
  · linarith [Real.log_nonneg (show 1 ≤ 1 + Real.log j by linarith)]
  · linarith [Real.log_le_sub_one_of_pos (show 0 < j by linarith),
      Real.log_le_sub_one_of_pos (show 0 < 1 + Real.log j by linarith)]

set_option maxHeartbeats 700000 in
theorem poleColour_price {N : ℕ} (C : WickVertexCubeFamily N)
    (c : Constants) (R : WickShellRamp) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
    (hρ₀ : ∀ t ≤ 1/4, ρ t = 0) (hρ₁ : ∀ t ≥ 1, ρ t = 0) :
    ∃ d₀ : ℕ, 25 ≤ d₀ ∧
    ∀ {x : Realized c} (p : Packets x) (S : Sectors x.H) (_hFS : x.F = S.fock c.hbar)
    {d : ℕ} (_hd : d₀ ≤ d) (J : ℕ → ℝ)
    (_hJ : ∀ n, 3 ≤ J n ∧ J n ≤ 1+Real.log (1+(2 : ℝ)^(d+n)))
    (I : ℕ → Finset (WickVertexShellCell N)) (cap : ℕ → ℕ)
    (F : ℕ → ℕ → ℝ) (_hF : ∀ n a, |F n a| ≤ 1) (_hCap : ∀ n a, cap n < a → F n a = 0)
    {C₁ C₂ : ℝ} (_hC₁ : 2*c.hbar ≤ C₁) (_hC₂ : 2*c.hbar^2 ≤ C₂)
    (i : Fin 2),
    let r (n : ℕ) := (2 : ℝ)^(d+n)
    let ℓ (n : ℕ) := wickVertexDyadicStageLength (J n)
    let D (j : ℕ) := (2*C₁+1)*((j : ℝ)+1)
    let avg (n : ℕ) := wickVertexDyadic_projectedShell S c.hbar (C₁/r n) (C₂/(r n)^2)
    (∀ n t, t ∈ I n → ∃ k ∈ t.region, k ∈ wickVertexPhysicalShell (r n) (ℓ n)) →
    (∀ n, ∀ᵐ k ∂(volume : Measure Space3), k ∈ wickVertexPhysicalShell (r n) (ℓ n) →
      ∃! t, t ∈ I n ∧ k ∈ t.region) →
    ∀ U : ℕ → ℕ → Op x.H,
      (∀ j n u v, ⟪u, U j n v⟫_ℂ =
        wickVertexDyadic_windowForm C c R ρ (r n) (ℓ n) (I n) S (cap n) (F n) (D j) u v) →
      let A (M j : ℕ) := ∑ n ∈ wickVertexDyadic_colourBlockPrefix d i M, avg n (U j n + (U j n).adjoint)
      ∀ (W : ℕ → ℝ → Unitary x.H x.H) (V : ℝ → Unitary x.H x.H),
        (∀ M (t : ℝ) (u : x.H.E), Tendsto
          (fun j => exp (((t : ℂ) * Complex.I) • A M j) u) atTop (𝓝 (W M t u))) →
        (∀ u : x.H.E, TendstoUniformly (fun M t => W M (-t/c.hbar) u) (fun t => V t u) atTop) →
        SingleColour p V := by
  obtain ⟨K, hK, hBound⟩ := poleShell_bound C c R hρ hρ₀ hρ₁
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.1 (poleDyad_small hK (show 0 < c.hbar/8 from
    div_pos c.quantum (by norm_num)))
  refine ⟨max 25 d₀, le_max_left _ _, ?_⟩
  intro x p S hFS d hd J hJ I cap F hF hCap C₁ C₂ hC₁ hC₂ i r ℓ D avg
    hI hCover U hU A W V hW hV
  obtain ⟨G, hG, hGraph⟩ := poleColour_windowGraph C c R hρ hρ₀ hρ₁ S
    ((le_max_left _ _).trans hd) J hJ I cap F hF hCap hC₁ hC₂ i hI hCover U hU W V hW hV
  have hStone : Stone G (fun t => V (-t*c.hbar)) :=
    stoneOfGroup G fun t u => by rw [hG, neg_mul, neg_neg, mul_div_cancel_right₀ _ c.quantum.ne']
  have hB : 0 < 2*C₁+1 := by linarith [c.quantum]
  have hr (n : ℕ) : 0 < r n := pow_pos (by norm_num) _
  have hℓ (n : ℕ) : 1 ≤ ℓ n ∧ ℓ n ≤ 3 + Real.log (1 + r n) :=
    colour_length (hJ n).1 (hJ n).2
  let T (j n : ℕ) := avg n (U j n + (U j n).adjoint)
  have price (a b L : ℝ) (ha : 0 < a) (hb : 0 < b) (hL : 0 < L) (g : Amp) (hg : Amplitude g)
      (hband : inBand (a/L) (b/L) g) (B : ℝ)
      (hs : ∀ J' : Finset ℕ, (∀ n ∈ J', L ≤ 24*b*r n*ℓ n) → ∑ n ∈ J', K*ℓ n^120/r n ≤ B) :
      ∃ w, Graph G.operator (p.single g) w ∧ ‖w‖ ≤ B * normAmp g := by
    obtain ⟨⟨M, hM⟩, j, hj⟩ := poleShell_clip p S hFS d J i hB (div_pos ha hL) hg hband
    refine ⟨_, hGraph M j _ hM hj, ?_⟩
    have hp : (S.fock c.hbar).number.P {1} (p.single g) = p.single g := by
      rw [← hFS]
      exact (single_range p _).2 ⟨g, hg, rfl⟩
    have hD : 0 ≤ D (j+1) := mul_nonneg hB.le (by positivity)
    rw [← single_norm p hg]
    refine colour_single_sum (p.single g) (T (j+1)) (wickVertexDyadic_colourBlockPrefix d i M)
      (fun n => K*ℓ n^120/r n) ?_ (fun n => L ≤ 24*b*r n*ℓ n) ?_ hs
    · intro n
      exact hBound (hr n) (hℓ n).1 (I n) (hI n) (hCover n) S hD (cap n) (F n) (hF n) (hCap n)
        (U (j+1) n) (hU (j+1) n) (C₁/r n) (C₂/(r n)^2) _ hp
    · intro n hn
      exact poleShell_offBand C c R ρ (hr n) (hℓ n).1 (I n) (hI n) S (cap n) (F n) (hF n)
        (hCap n) (D (j+1)) (C₁/r n) (C₂/(r n)^2) (U (j+1) n) (hU (j+1) n)
        p hFS hb hL hg hband (lt_of_not_ge hn)
  refine ⟨G, hStone, poleGraph_all p hStone (div_nonneg c.quantum.le (by norm_num)) ?_, ?_⟩
  · intro a b ha hab g hg hband
    exact price a b 1 ha (ha.trans hab) one_pos g hg (by simpa only [div_one] using hband) _
      (fun J' _ => hd₀ d ((le_max_right _ _).trans hd) ℓ hℓ J')
  · intro a b ha hab ε hε
    filter_upwards [poleDyad_annular hK (ha.trans hab) hε, eventually_gt_atTop (0 : ℝ)]
      with L hs hL g hg hband
    exact price a b L ha (ha.trans hab) hL g hg hband _ (hs d ℓ hℓ)

end QG.Scalar.Scattering
