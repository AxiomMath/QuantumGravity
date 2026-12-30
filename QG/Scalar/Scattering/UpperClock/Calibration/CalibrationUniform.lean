import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationConcordance
import QG.Scalar.Scattering.AnnularFrames.CellContinuationPhysicalFactors
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Finite row agreement controls the two-sided calibration uniformly on totally bounded inputs. -/

noncomputable section

open Set
open scoped InnerProductSpace

namespace QG.Scalar.Scattering.ParticleCalibration

open ScalarModel

variable {c : Constants} {x : Realized c}

def Agree (D N : ℕ) (K L : ℕ → Op x.H) : Prop :=
  ∀ d < D, ∀ v w : x.H.E, finiteCount x N v → finiteCount x N w →
    ⟪w, K d v⟫_ℂ = ⟪w, L d v⟫_ℂ

private theorem Agree.mono {D N D' N' : ℕ} {K L : ℕ → Op x.H}
    (h : Agree (x := x) D N K L) (hD : D' ≤ D) (hN : N' ≤ N) : Agree (x := x) D' N' K L :=
  fun d hd v w hv hw => h d (hd.trans_le hD) v w (finiteCount_mono hN hv) (finiteCount_mono hN hw)

/-- The inverse runs colour one first at negative time. Its intermediate
count and energy are bounded by the same allowances as for positive time. -/
theorem exists_product_concordance_both (x : Realized c) (n : ℕ) (b : ℝ) (hb : 0 ≤ b) :
    ∃ D N : ℕ, ∀ {K L : ℕ → Op x.H}, (∀ d, Row x d (K d)) → (∀ d, Row x d (L d)) →
      ∀ (A₀ : Colour K 0) (A₁ : Colour K 1) (B₀ : Colour L 0) (B₁ : Colour L 1),
        Agree (x := x) D N K L → ∀ v : x.H.E, finiteCount x n v → boundedEnergy x b v →
          product A₀ A₁ v = product B₀ B₁ v ∧ (product A₀ A₁).symm v = (product B₀ B₁).symm v := by
  let n' := n + ⌊(4096 / c.hbar) * (1 + b)^16⌋₊
  let b' := 513 * (1 + b)^16
  have hb' : 0 ≤ b' := by dsimp [b']; positivity
  obtain ⟨Df, Nf, hForward⟩ := exists_product_concordance x n b hb
  obtain ⟨D₁, N₁, hFirst⟩ := exists_colour_concordance x 1 n b hb
  obtain ⟨D₀, N₀, hSecond⟩ := exists_colour_concordance x 0 n' b' hb'
  refine ⟨max Df (max D₁ D₀), max Nf (max N₁ N₀), ?_⟩
  intro K L hK hL A₀ A₁ B₀ B₁ hAgree v hn he
  refine ⟨hForward hK hL A₀ A₁ B₀ B₁ (hAgree.mono (le_max_left _ _) (le_max_left _ _)) v hn he, ?_⟩
  have hInverse := hAgree.mono (le_max_right _ _) (le_max_right _ _)
  let t := -c.hbar⁻¹
  have hEqual₁ := hFirst hK hL A₁ B₁
    (hInverse.mono (le_max_left _ _) (le_max_left _ _)) v hn he t
  have hEqual₀ := hSecond hK hL A₀ B₀ (hInverse.mono (le_max_right _ _) (le_max_right _ _))
    (A₁.run t v) (Colour.count hK A₁ t n b hb v hn he) (Colour.energy hK A₁ t b hb v he) t
  simp only [product, LinearIsometryEquiv.symm_trans, LinearIsometryEquiv.trans_apply, Colour.symm]
  change A₀.run t (A₁.run t v) = B₀.run t (B₁.run t v)
  rw [← hEqual₁]
  exact hEqual₀

theorem uniform_product (x : Realized c) {S : Set x.H.E} (hS : TotallyBounded S)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ D N : ℕ, ∀ {K L : ℕ → Op x.H}, (∀ d, Row x d (K d)) → (∀ d, Row x d (L d)) →
      ∀ (A₀ : Colour K 0) (A₁ : Colour K 1) (B₀ : Colour L 0) (B₁ : Colour L 1),
        Agree (x := x) D N K L → ∀ v ∈ S,
          dist (product A₀ A₁ v) (product B₀ B₁ v) < ε ∧
            dist ((product A₀ A₁).symm v) ((product B₀ B₁).symm v) < ε := by
  have hε' : 0 < ε / 4 := by positivity
  obtain ⟨s, hs, hCover⟩ := Metric.totallyBounded_iff.mp hS (ε / 4) hε'
  have hApprox (y : s) : ∃ (w : x.H.E) (n : ℕ) (b : ℝ),
      finiteCount x n w ∧ boundedEnergy x b w ∧ dist (y : x.H.E) w < ε / 4 := by
    obtain ⟨w, hw, hNear⟩ := Metric.mem_closure_iff.mp (dense_collisionCore x y) (ε / 4) hε'
    obtain ⟨n, b, he, hn⟩ := hw
    exact ⟨w, n, b, hn, he, hNear⟩
  choose w n b hCount hEnergy hNear using hApprox
  let := hs.fintype
  obtain ⟨nMax, hnMax⟩ := (finite_range n).bddAbove
  obtain ⟨bMax, hbMax⟩ := (finite_range b).bddAbove
  obtain ⟨D, N, hExact⟩ := exists_product_concordance_both x nMax (max bMax 0) (le_max_right _ _)
  refine ⟨D, N, ?_⟩
  intro K L hK hL A₀ A₁ B₀ B₁ hAgree v hv
  obtain ⟨y, hy, hvy⟩ := mem_iUnion₂.mp (hCover hv)
  let u : s := ⟨y, hy⟩
  have hDistance : dist v (w u) < ε / 2 := by
    have hvy' : dist v (u : x.H.E) < ε / 4 := hvy
    linarith [dist_triangle v (u : x.H.E) (w u), hNear u]
  have hMatch := hExact hK hL A₀ A₁ B₀ B₁ hAgree (w u)
    (finiteCount_mono (hnMax (mem_range_self u)) (hCount u))
    (boundedEnergy_mono ((hbMax (mem_range_self u)).trans (le_max_left _ _)) (hEnergy u))
  have hClose (U V : Unitary x.H x.H) (h : U (w u) = V (w u)) : dist (U v) (V v) < ε := by
    calc
      _ ≤ dist (U v) (U (w u)) + dist (U (w u)) (V v) := dist_triangle _ _ _
      _ = 2 * dist v (w u) := by
        rw [U.isometry.dist_eq, h, V.isometry.dist_eq, dist_comm (w u) v, two_mul]
      _ < ε := by linarith
  exact ⟨hClose _ _ hMatch.1, hClose _ _ hMatch.2⟩

theorem product_precompact {ι : Type*} {K : ι → ℕ → Op x.H}
    (h : ∀ a d, Row x d (K a d)) (A : ∀ a, Colour (K a) 0) (B : ∀ a, Colour (K a) 1)
    (hf : ∀ D N : ℕ, ∃ s : Set ι, s.Finite ∧ ∀ a, ∃ b ∈ s, Agree (x := x) D N (K a) (K b)) :
    AnnularFrame.PrecompactUnitaryFamily
      (range (fun a => product (A a) (B a)) ∪ range (fun a => (product (A a) (B a)).symm)) := by
  intro v
  refine Metric.totallyBounded_iff.mpr fun ε hε => ?_
  obtain ⟨D, N, hUniform⟩ := uniform_product x (S := {v}) isCompact_singleton.totallyBounded hε
  obtain ⟨s, hs, hRep⟩ := hf D N
  let f (a : ι) := product (A a) (B a) v
  let g (a : ι) := (product (A a) (B a)).symm v
  have hClose (a : ι) : ∃ b ∈ s, dist (f a) (f b) < ε ∧ dist (g a) (g b) < ε := by
    obtain ⟨b, hb, hAgreement⟩ := hRep a
    exact ⟨b, hb, hUniform (h a) (h b) (A a) (B a) (A b) (B b) hAgreement v (mem_singleton v)⟩
  refine ⟨f '' s ∪ g '' s, (hs.image f).union (hs.image g), ?_⟩
  rintro _ ⟨U, hU, rfl⟩
  rcases hU with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · obtain ⟨b, hb, hForward, _⟩ := hClose a
    exact mem_iUnion₂.mpr ⟨f b, Or.inl (mem_image_of_mem f hb), hForward⟩
  · obtain ⟨b, hb, _, hBackward⟩ := hClose a
    exact mem_iUnion₂.mpr ⟨g b, Or.inr (mem_image_of_mem g hb), hBackward⟩

end QG.Scalar.Scattering.ParticleCalibration
