import QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber
import QG.Scalar.Measurements.Stations.Recovery.StationCheckedProduct

/-! A number-space decoder with the entire orthogonal complement retained
in its syndrome system. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Recognition QG.Witness QG.Scalar.Records
open QG.Canonical.StationRows
open private isometryOfGram_exists from QG.Scalar.BlackHoles.Binding.MovingFibres.MovingFibreEmbedding

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {N : ℕ} {k : Scale N}

abbrev SurvivorSyndrome (k : Scale N) (Q : Mask) :=
  let V := (Register (Missing k Q)).E
  let W := (SurvivorNumber k Q).E
  letI : TopologicalSpace.SeparableSpace V := (Register (Missing k Q)).separable
  letI : TopologicalSpace.SeparableSpace W := (SurvivorNumber k Q).separable
  letI : TopologicalSpace.SeparableSpace (WithLp 2 (V × W)) :=
    (WithLp.homeomorphProd 2 V W).symm.surjective.denseRange.separableSpace
      (WithLp.homeomorphProd 2 V W).symm.continuous
  Hilbert.mk (WithLp 2 (V × W))

def survivorSpan (C : Encoder) (Q : Mask) : Submodule ℂ (SurvivorNumber k Q).E :=
  Submodule.span ℂ (Set.range (fun p : (k.Places → Shares.String k.s) × Missing k Q =>
    survivorNumberCol C Q p.1 p.2))

def survivorSyndromeKet {Q : Mask} (m : Missing k Q) : (SurvivorSyndrome k Q).E :=
  WithLp.toLp 2 (ket m, 0)

def survivorSyndromeComplement {Q : Mask} (u : (SurvivorNumber k Q).E) :
    (SurvivorSyndrome k Q).E :=
  WithLp.toLp 2 ((0 : (Register (Missing k Q)).E), u)

theorem survivorSyndromeKet_inner {Q : Mask} (m m' : Missing k Q) :
    ⟪survivorSyndromeKet m, survivorSyndromeKet m'⟫_ℂ = if m = m' then 1 else 0 := by
  simp only [survivorSyndromeKet, WithLp.prod_inner_apply,
    inner_zero_left, add_zero]
  rw [ket_inner]
  by_cases h : m = m' <;> simp [h]

/-- The good sector retains the missing word. The complement retains the
whole input vector in a disjoint syndrome summand. -/
structure SurvivorRead (C : Encoder) (k : Scale N) (Q : Mask) where
  carrier : Hilbert
  split : Split (Logical k) (SurvivorSyndrome k Q) carrier
  read : Iso (SurvivorNumber k Q) carrier
  good : ∀ i m, read (survivorNumberCol C Q i m) = split.pair (ket i) (survivorSyndromeKet m)
  bad : ∀ u ∈ (survivorSpan (k := k) C Q)ᗮ,
    read u = split.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement u)

theorem survivorRead_exists (C : Encoder) (hC : FiveCode C) (k : Scale N)
    (Q : Mask) (hQ : Q.card = 3) : Nonempty (SurvivorRead C k Q) := by
  obtain ⟨L, ⟨J⟩⟩ := hasSplit (Logical k) (SurvivorSyndrome k Q)
  let g (p : (k.Places → Shares.String k.s) × Missing k Q) := survivorNumberCol C Q p.1 p.2
  let S : Submodule ℂ (SurvivorNumber k Q).E := survivorSpan C Q
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (Set.finite_range g)
  let f : Sum ((k.Places → Shares.String k.s) × Missing k Q) Sᗮ → (SurvivorNumber k Q).E :=
    Sum.elim g Subtype.val
  let t : Sum ((k.Places → Shares.String k.s) × Missing k Q) Sᗮ → L.E :=
    Sum.elim (fun p => J.pair (ket p.1) (survivorSyndromeKet p.2))
      (fun u => J.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement u.val))
  have hg (p : (k.Places → Shares.String k.s) × Missing k Q) : g p ∈ S :=
    Submodule.subset_span (Set.mem_range_self p)
  have ht : Total f := by
    let U := Submodule.span ℂ (Set.range f)
    have hS : S ≤ U := Submodule.span_le.mpr (by
      rintro _ ⟨p, rfl⟩
      exact Submodule.subset_span ⟨Sum.inl p, rfl⟩)
    have htop : U = ⊤ := by
      apply top_unique
      intro u _
      obtain ⟨y, hy, z, hz, rfl⟩ := S.exists_add_mem_mem_orthogonal u
      exact U.add_mem (hS hy) (Submodule.subset_span ⟨Sum.inr ⟨z, hz⟩, rfl⟩)
    apply (totalSpan _).mpr
    change Dense (U : Set (SurvivorNumber k Q).E)
    rw [htop, Submodule.top_coe]
    exact dense_univ
  have hcross (p : (k.Places → Shares.String k.s) × Missing k Q) (u : Sᗮ) :
      ⟪g p, u.val⟫_ℂ = 0 := (S.mem_orthogonal _).mp u.property _ (hg p)
  have hgood := orthonormal_iff_ite.mp (survivorNumberCol_orthonormal (k := k) C hC Q hQ)
  obtain ⟨D, hD⟩ := isometryOfGram_exists t ht (Matrix.ext fun p q => by
    rw [Matrix.gram_apply, Matrix.gram_apply]
    rcases p with p | p <;> rcases q with q | q
    · change ⟪g p, g q⟫_ℂ =
        ⟪J.pair (ket p.1) (survivorSyndromeKet p.2), J.pair (ket q.1) (survivorSyndromeKet q.2)⟫_ℂ
      rw [hgood p q, J.inner, ket_inner, survivorSyndromeKet_inner]
      by_cases h₁ : p.1 = q.1 <;> by_cases h₂ : p.2 = q.2 <;> simp [Prod.ext_iff, h₁, h₂]
    · change ⟪g p, q.val⟫_ℂ = ⟪J.pair (ket p.1) (survivorSyndromeKet p.2),
        J.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement q.val)⟫_ℂ
      simp [hcross, J.inner, survivorSyndromeKet, survivorSyndromeComplement]
    · change ⟪p.val, g q⟫_ℂ =
        ⟪J.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement p.val),
          J.pair (ket q.1) (survivorSyndromeKet q.2)⟫_ℂ
      rw [← inner_conj_symm, hcross]
      simp [J.inner, survivorSyndromeKet, survivorSyndromeComplement]
    · change ⟪p.val, q.val⟫_ℂ =
        ⟪J.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement p.val),
          J.pair (ket (fun _ _ => (0 : Bit))) (survivorSyndromeComplement q.val)⟫_ℂ
      rw [J.inner, ket_inner, ite_eq_left rfl]
      simp [survivorSyndromeComplement])
  exact ⟨⟨L, J, D, fun i m => hD (Sum.inl (i,m)), fun u hu => hD (Sum.inr ⟨u,hu⟩)⟩⟩

end QG.Scalar.Measurements.Stations
