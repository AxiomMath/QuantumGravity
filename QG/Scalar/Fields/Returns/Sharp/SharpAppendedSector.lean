import QG.Scalar.Fields.Returns.Sharp.SharpPacketBounds
import QG.Scalar.Fields.Returns.Sharp.SharpAnnularPrice
import QG.Scalar.Fields.Occupation.SpatialEnergy

/-! Frequency support of a bounded nonvacuum tensor append to the
unshifted no-hard packet, invariant under all symmetrizing permutations. -/
noncomputable section

open Set MeasureTheory
open scoped Classical

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.BH Recognition QG.Spectral

variable {c : Constants} {x : Realized c} {b : Radius} (p : Body.Calibration b)

/-- Unnormalized symmetric tensor append. Any overall normalization leaves
its support estimates unchanged. -/
def appendSector {n l : ℕ} (f : Sector n) (g : Sector l) : Sector (n+l) :=
  fun k σ => ∑ τ : Equiv.Perm (Fin (n+l)),
    f (k ∘ τ ∘ Fin.castAdd l) (σ ∘ τ ∘ Fin.castAdd l) *
      g (k ∘ τ ∘ Fin.natAdd n) (σ ∘ τ ∘ Fin.natAdd n)

/-- A nonvacuum annular tensor append lies outside both body copies and above
an ordinary energy of order `a^(5/3)`. The upper bound on tensor frequencies
also excludes every tensor above the band's upper edge. -/
theorem sharp_append_support {n l : ℕ} (hl : 0 < l) {a δ e : ℝ} (ha : 1 < a)
    (hsmall : 2*a^(-1/4 : ℝ) < δ^2/2) (hcap : 2*a^(-1/4 : ℝ) ≤ e)
    (h : Space3 → Sector n) (g : Sector l)
    (hg : ∀ k σ, g k σ ≠ 0 →
      ∀ j, σ j ≠ sc ∧ frequency c (k j) ∈ Icc δ e)
    (k : Shell (n+3+l)) (σ : Spins (n+3+l))
    (hw : appendSector (Body.sectionWave p x a false false (Ici (a/2)) h) g k σ ≠ 0) :
    sharpSpectator c δ k σ ∧ (∀ j, frequency c (k j) ≤ e) ∧
    (c.mass * (2*p.κ)^(-(8/3) : ℝ))*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
  obtain ⟨τ,_,hτ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hw
  let z := τ ∘ Fin.castAdd l
  let y := τ ∘ Fin.natAdd (n+3)
  have hf : (Body.sectionWave p x a false false (Ici (a/2)) h) (k ∘ z) (σ ∘ z) ≠ 0 := by
    intro hz
    apply hτ
    change (Body.sectionWave p x a false false (Ici (a/2)) h) (k ∘ z) (σ ∘ z) *
      g (k ∘ y) (σ ∘ y) = 0
    rw [hz,zero_mul]
  have hg₀ : g (k ∘ y) (σ ∘ y) ≠ 0 := by
    intro hz
    apply hτ
    change (Body.sectionWave p x a false false (Ici (a/2)) h) (k ∘ z) (σ ∘ z) *
      g (k ∘ y) (σ ∘ y) = 0
    rw [hz,mul_zero]
  obtain ⟨hs,hprice⟩ := noHard_section_outer_support p ha h (k ∘ z) (σ ∘ z) hf
  have hlegs (j : Fin (n+3+l)) : (σ j = sc → frequency c (k j) < δ^2/2) ∧
      frequency c (k j) ≤ e := by
    have ht (i : Fin (n+3+l)) (he : τ i = j) :
        (σ j = sc → frequency c (k j) < δ^2/2) ∧ frequency c (k j) ≤ e := by
      refine Fin.addCases (fun m hm => ?_) (fun m hm => ?_) i he
      · have hz : z m = j := hm
        have hh : frequency c (k (z m)) ≤ 2 * a^(-1/4 : ℝ) := hs m
        rw [hz] at hh
        exact ⟨fun _ => hh.trans_lt hsmall,hh.trans hcap⟩
      · have hy : y m = j := hm
        have hh := hg (k ∘ y) (σ ∘ y) hg₀ m
        change σ (y m) ≠ sc ∧ frequency c (k (y m)) ∈ Icc δ e at hh
        rw [hy] at hh
        exact ⟨fun hej => (hh.1 hej).elim,hh.2.2⟩
    exact ht (τ.symm j) (τ.apply_symm_apply j)
  let j : Fin l := ⟨0,hl⟩
  have hj := hg (k ∘ y) (σ ∘ y) hg₀ j
  refine ⟨⟨fun i => (hlegs i).1, y j, hj.1, hj.2.1⟩,fun i => (hlegs i).2,?_⟩
  have hfree : Body.energy c k = Body.energy c (k ∘ z) + Body.energy c (k ∘ y) := by
    unfold Body.energy
    rw [← Equiv.sum_comp τ (fun i => frequency c (k i)), Fin.sum_univ_add]
    rfl
  have hnon : 0 ≤ Body.energy c (k ∘ y) := Finset.sum_nonneg fun i _ =>
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have he := (div_eq_iff hm.ne').mp (freeTotal_div_mass c k)
  change (freeTotal c.hbar k).1 = Body.energy c k * c.mass at he
  rw [he, hfree, mul_assoc, mul_comm c.mass]
  exact mul_le_mul_of_nonneg_right (hprice.trans (le_add_of_nonneg_right hnon)) hm.le

/-- The enclosure on each realized symmetrized append sector, including zero
sectors and arbitrary scalar normalization. -/
theorem sharp_append_vector_support {n l : ℕ} (hl : 0 < l) {a δ e : ℝ} (ha : 1 < a)
    (hsmall : 2*a^(-1/4 : ℝ) < δ^2/2) (hcap : 2*a^(-1/4 : ℝ) ≤ e)
    (h : Space3 → Sector n) (g : Sector l)
    (hg : ∀ k σ, g k σ ≠ 0 →
      ∀ j, σ j ≠ sc ∧ frequency c (k j) ∈ Icc δ e)
    {v : x.H.E} (z : ℂ)
    (hzero : ∀ m, m ≠ n+3+l → x.F.wave m v =ᵐ[volume] 0)
    (hw : x.F.wave (n+3+l) v =ᵐ[volume]
      z • appendSector (Body.sectionWave p x a false false (Ici (a/2)) h) g) :
    ∀ m, ∀ᵐ k ∂volume, ∀ σ, x.F.wave m v k σ ≠ 0 →
      sharpSpectator c δ k σ ∧ (∀ j, frequency c (k j) ≤ e) ∧
      (c.mass * (2*p.κ)^(-(8/3) : ℝ))*a^(5/3 : ℝ) ≤ (freeTotal c.hbar k).1 := by
  intro m
  by_cases he : m = n+3+l
  · subst m
    filter_upwards [hw] with k hk σ hne
    apply sharp_append_support p hl ha hsmall hcap h g hg k σ
    intro hz
    apply hne
    calc
      x.F.wave (n+3+l) v k σ =
          z • appendSector (Body.sectionWave p x a false false (Ici (a/2)) h) g k σ :=
        congrFun hk σ
      _ = 0 := by rw [hz, smul_zero]
  · filter_upwards [hzero m he] with k hk σ hne
    exact (hne (congrFun hk σ)).elim

/-- The homogeneous comparison transfers the appended sector's ordinary
energy lower bound to an inverse-power bound in the output coordinates. -/
theorem sharp_append_inversePower_price (B : Spectrum x.H) (hB : B.nonnegative)
    (U : Unitary x.H x.H) {q C : ℝ} (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hCompare : ∀ v w, Graph (B.power q) v w →
      x.F.energy.graphBound q (U.symm v) (C * ‖w‖))
    {n l : ℕ} (hl : 0 < l) {a δ e : ℝ} (ha : 1 < a)
    (hsmall : 2*a^(-1/4 : ℝ) < δ^2/2) (hcap : 2*a^(-1/4 : ℝ) ≤ e)
    (h : Space3 → Sector n) (g : Sector l)
    (hg : ∀ k σ, g k σ ≠ 0 →
      ∀ j, σ j ≠ sc ∧ frequency c (k j) ∈ Icc δ e)
    {v : x.H.E} (z : ℂ)
    (hzero : ∀ m, m ≠ n+3+l → x.F.wave m v =ᵐ[volume] 0)
    (hw : x.F.wave (n+3+l) v =ᵐ[volume]
      z • appendSector (Body.sectionWave p x a false false (Ici (a/2)) h) g) :
    B.graphBound (-q) (U v)
      (C * (c.mass * (2*p.κ)^(-(8/3) : ℝ))^(-q) * a^(-(5*q/3)) * ‖v‖) := by
  have hm : 0 < c.mass := Real.sqrt_pos_of_pos (div_pos c.quantum c.gravity)
  have hκ : 0 < p.κ := p.price.1
  have hd : 0 < c.mass * (2*p.κ)^(-(8/3) : ℝ) := by positivity
  apply sharp_physical_inversePower_price B hB U hq hC (by linarith) hd hCompare
  intro m
  filter_upwards [sharp_append_vector_support p hl ha hsmall hcap h g hg z hzero hw m]
    with k hk σ hn
  exact (hk σ hn).2.2

end QG.Scalar.Fields
