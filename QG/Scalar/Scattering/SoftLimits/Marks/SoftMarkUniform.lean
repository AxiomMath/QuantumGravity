import QG.ScalarModel.Waves

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Scattering

open ScalarModel

variable {c : Constants} {x : Realized c} {p : Packets x} {f : Factors x}
    {w : Field x} {z : Residues p f w}

/-- Convergence on every choice of input and output packets gives a uniform
estimate on the two packet families and the finitely many end kinds. -/
theorem softMark_uniform {n : ℕ} (M : Ends z) (F : Set (Sector 2)) (G : Set (Sector n))
    (U : ℕ → Sector 2 → Sector 2) (V : ℕ → Sector n → Sector n)
    {a : ℕ → ℝ} (t : ℕ → Dates) (ha : ∀ᶠ k in atTop, 0 < a k)
    (h : ∀ (u : ℕ → Sector 2) (v : ℕ → Sector n), (∀ k, u k ∈ F) → (∀ k, v k ∈ G) →
      ∀ (i : EndKind 2) (j : EndKind n),
        Tendsto (fun k => (tested M i j (U k (u k)) (V k (v k)) (some (t k)) -
          tested M none none (U k (u k)) (V k (v k)) (some (t k))) / (a k : ℂ)^n)
          atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∀ u ∈ F, ∀ v ∈ G, ∀ (i : EndKind 2) (j : EndKind n),
      ‖transition M i j (U k u) (V k v) (some (t k)) -
        transition M none none (U k u) (V k v) (some (t k))‖ < ε * a k^n := by
  classical
  let _ : Fintype MarkKind :=
    Fintype.ofList [.real, .imaginary, .both] (by intro i; cases i <;> simp)
  let E (k : ℕ) (i : EndKind 2) (j : EndKind n) (u : Sector 2) (v : Sector n) :=
    tested M i j (U k u) (V k v) (some (t k)) - tested M none none (U k u) (V k v) (some (t k))
  have hFixed (i : EndKind 2) (j : EndKind n) :
      ∀ᶠ k in atTop, ∀ u ∈ F, ∀ v ∈ G, ‖E k i j u v‖ < ε * a k^n := by
    by_contra hFail
    let Bad (k : ℕ) := ∃ u ∈ F, ∃ v ∈ G, ε * a k^n ≤ ‖E k i j u v‖
    have hOften : ∃ᶠ k in atTop, Bad k :=
      (not_eventually.mp hFail).mono fun k hk => by
        push Not at hk
        exact hk
    obtain ⟨_, u₀, hu₀, v₀, hv₀, _⟩ := hOften.exists
    have hChoice (k : ℕ) : ∃ u ∈ F, ∃ v ∈ G, Bad k → ε * a k^n ≤ ‖E k i j u v‖ := by
      by_cases hk : Bad k
      · obtain ⟨u, hu, v, hv, hlarge⟩ := hk
        exact ⟨u, hu, v, hv, fun _ => hlarge⟩
      · exact ⟨u₀, hu₀, v₀, hv₀, fun hbad => (hk hbad).elim⟩
    choose u hu v hv hLarge using hChoice
    have hSmall := (tendsto_zero_iff_norm_tendsto_zero.mp (h u v hu hv i j)).eventually_lt_const hε
    obtain ⟨k, hk, hkPos, hkSmall⟩ := (hOften.and_eventually (ha.and hSmall)).exists
    change ‖E k i j (u k) (v k) / (a k : ℂ)^n‖ < ε at hkSmall
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_of_nonneg hkPos.le] at hkSmall
    exact (not_lt_of_ge (hLarge k hk)) ((div_lt_iff₀ (pow_pos hkPos n)).mp hkSmall)
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (hFixed i)]
    with k hk u hu v hv i j
  rw [transition, transition, ← sub_div, sub_sub_sub_cancel_right, norm_div, Complex.norm_I, div_one]
  exact hk i j u hu v hv

end QG.Scalar.Scattering
