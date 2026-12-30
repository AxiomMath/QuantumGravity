import QG.Scalar.Laboratory.Dials.ClockFourierInstalled
import QG.Recognition.NecessaryContinuity

/-! The installed dial of a finite ordinary occupation slice. -/

noncomputable section

open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab QG.Canonical.Timing QG.Recognition
open ContinuousLinearMap

variable {c : Constants} {x : Realized c} {r : ℕ}

/-- A finite slice of the stock with the ordinary and reflected clock channels.
Here `one` identifies increasing clock occupation with the exact Fock wave
insertion, in the ordinary coordinates used by `DialBank`. -/
structure DialOccupationSlice (f : Preset → Frequency r → Amp) (K : Hilbert) where
  empty : Iso K x.H
  packet : ∀ v, finitePacket x (empty v)
  occupied : Preset × Frequency r → Iso K x.H
  one : ∀ i v, excite x (f i.1 i.2) (empty v) (occupied i v)
  separate : OrthogonalFamily ℂ (fun _ : Preset × Frequency r => K.E) occupied
  reflected : ∀ i j u v,
    ⟪occupied i u, x.θ.boundary.symmetry.mate (occupied j v)⟫_ℂ = 0

namespace DialOccupationSlice

variable {f : Preset → Frequency r → Amp} {K : Hilbert}
  (A : DialOccupationSlice (x := x) f K)

/-- Orthogonal projection onto the supplied zero-clock stock. -/
def stockProjection : Op x.H := projector A.empty

/-- The actual bounded creation columns following the stock projection. -/
def dialColumn (i : Preset × Frequency r) : Op x.H :=
  (A.occupied i).toContinuousLinearMap.comp A.empty.toContinuousLinearMap.adjoint

theorem stockProjection_fixed (v : K.E) : A.stockProjection (A.empty v) = A.empty v := by
  change A.empty (A.empty.toContinuousLinearMap.adjoint (A.empty v)) = _
  rw [adjointIso]

theorem stockProjection_range :
    LinearMap.range A.stockProjection.toLinearMap = LinearMap.range A.empty.toLinearMap := by
  ext v
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨A.empty.toContinuousLinearMap.adjoint u, rfl⟩
  · rintro ⟨u, rfl⟩
    exact ⟨A.empty u, A.stockProjection_fixed u⟩

theorem stockProjection_eq_self_iff (v : x.H.E) :
    A.stockProjection v = v ↔ v ∈ Set.range A.empty := by
  constructor
  · intro hv
    exact ⟨A.empty.toContinuousLinearMap.adjoint v, hv⟩
  · rintro ⟨u, rfl⟩
    exact A.stockProjection_fixed u

theorem stockProjection_nonzero {v : K.E} (hv : v ≠ 0) : A.stockProjection ≠ 0 := by
  intro h
  have he := A.stockProjection_fixed v
  rw [h, zero_apply] at he
  exact hv (A.empty.injective (by simpa using he.symm))

theorem stockProjection_error_le (v : x.H.E) (u : K.E) :
    ‖v - A.stockProjection v‖ ≤ ‖v - A.empty u‖ := by
  have hz : ⟪v - A.stockProjection v, A.stockProjection v - A.empty u⟫_ℂ = 0 := by
    have hin (w : K.E) : ⟪v - A.stockProjection v, A.empty w⟫_ℂ = 0 := by
      rw [inner_sub_left]
      change ⟪v, A.empty w⟫_ℂ -
        ⟪A.empty (A.empty.toContinuousLinearMap.adjoint v), A.empty w⟫_ℂ = 0
      rw [A.empty.inner_map_map, adjoint_inner_left]
      exact sub_self _
    change ⟪v - A.stockProjection v,
      A.empty (A.empty.toContinuousLinearMap.adjoint v) - A.empty u⟫_ℂ = 0
    rw [inner_sub_right, hin, hin, sub_self]
  have hP := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero
    (v - A.stockProjection v) (A.stockProjection v - A.empty u) hz
  rw [sub_add_sub_cancel] at hP
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [pow_two, pow_two, hP]
  exact le_add_of_nonneg_right (mul_self_nonneg _)

/-- Every excitation column inherits the stock approximation bound in the
original Hilbert norm, with constant one simultaneously for all indices. -/
theorem dialColumn_error (i : Preset × Frequency r) (v : x.H.E) (u : K.E) :
    ‖A.dialColumn i v - A.occupied i u‖ ≤ ‖v - A.empty u‖ := by
  let J := A.empty.toContinuousLinearMap.adjoint
  have hJ : ‖J‖ ≤ 1 := by
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact A.empty.norm_toContinuousLinearMap_le
  change ‖A.occupied i (J v) - A.occupied i u‖ ≤ _
  rw [← map_sub, (A.occupied i).norm_map]
  have hApply := (ContinuousLinearMap.opNorm_le_iff zero_le_one).mp hJ (v - A.empty u)
  simpa only [map_sub, show J (A.empty u) = u from adjointIso A.empty u, one_mul]
    using hApply

/-- A normalized superposition of addressed excitation columns has the
same approximation bound, uniformly in the frequency cutoff. -/
theorem sum_dialColumn_error (s : Preset) (a : Frequency r → ℂ)
    (ha : ∑ k, ‖a k‖ ^ 2 = 1) (v : x.H.E) (u : K.E) :
    ‖(∑ k, a k • A.dialColumn (s, k) v) - ∑ k, a k • A.occupied (s, k) u‖ ≤
      ‖v - A.empty u‖ := by
  let z := A.empty.toContinuousLinearMap.adjoint v - u
  have hSep : OrthogonalFamily ℂ (fun _ : Frequency r => K.E) (fun k => A.occupied (s, k)) :=
    A.separate.comp (fun _ _ h => congrArg Prod.snd h)
  have hNorm : ‖∑ k, A.occupied (s, k) (a k • z)‖ = ‖z‖ := by
    have h := hSep.norm_sum (fun k => a k • z) Finset.univ
    simp only [norm_smul, mul_pow, ← Finset.sum_mul, ha, one_mul] at h
    nlinarith [norm_nonneg (∑ k, A.occupied (s, k) (a k • z)), norm_nonneg z]
  rw [← Finset.sum_sub_distrib]
  have hDiff (k : Frequency r) :
      a k • A.dialColumn (s, k) v - a k • A.occupied (s, k) u =
        A.occupied (s, k) (a k • z) := by
    change a k • A.occupied (s, k) (A.empty.toContinuousLinearMap.adjoint v) -
      a k • A.occupied (s, k) u = A.occupied (s, k) (a k • z)
    rw [← smul_sub, map_smul, ← map_sub]
  simp_rw [hDiff, hNorm]
  have h := A.dialColumn_error (s, 0) v u
  change ‖A.occupied (s, 0) (A.empty.toContinuousLinearMap.adjoint v) -
      A.occupied (s, 0) u‖ ≤ _ at h
  rw [← map_sub, (A.occupied (s, 0)).norm_map] at h
  exact h

private theorem dialColumn_adjoint (i : Preset × Frequency r) :
    (A.dialColumn i).adjoint =
      A.empty.toContinuousLinearMap.comp (A.occupied i).toContinuousLinearMap.adjoint := by
  simp [dialColumn]

private theorem occupied_left (i j : Preset × Frequency r) (v : K.E) :
    (A.occupied i).toContinuousLinearMap.adjoint (A.occupied j v) = if i = j then v else 0 := by
  by_cases h : i = j
  · subst j
    simp [adjointIso]
  · simp only [h, ite_false]
    apply ext_inner_left ℂ
    intro u
    rw [adjoint_inner_right, inner_zero_right]
    exact A.separate h u v

private theorem dialColumn_pair (i j : Preset × Frequency r) :
    (A.dialColumn i).adjoint * A.dialColumn j = if i = j then A.stockProjection else 0 := by
  ext v
  rw [dialColumn_adjoint]
  change A.empty ((A.occupied i).toContinuousLinearMap.adjoint
    (A.occupied j (A.empty.toContinuousLinearMap.adjoint v))) = _
  rw [occupied_left]
  split_ifs <;> simp [stockProjection, projector]

private theorem dialColumn_mate (i j : Preset × Frequency r) (v : x.H.E) :
    (A.dialColumn i).adjoint (x.θ.boundary.symmetry.mate (A.dialColumn j v)) = 0 := by
  rw [dialColumn_adjoint]
  have h : (A.occupied i).toContinuousLinearMap.adjoint
      (x.θ.boundary.symmetry.mate (A.occupied j (A.empty.toContinuousLinearMap.adjoint v))) = 0 := by
    apply ext_inner_left ℂ
    intro u
    rw [adjoint_inner_right, inner_zero_right]
    exact A.reflected i j u _
  change A.empty ((A.occupied i).toContinuousLinearMap.adjoint
    (x.θ.boundary.symmetry.mate (A.occupied j (A.empty.toContinuousLinearMap.adjoint v)))) = _
  rw [h, map_zero]

/-- Assemble the exact canonical dial on the supplied finite occupation
slice, keeping its full reached stock range as the compression. -/
def toDialBank [Module.Finite ℂ K.E]
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k t l,
      pairAmp (f s k) (f t l) = (if s = t ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f t l)) = 0) : Canonical.Timing.DialBank x r where
  f := f
  smooth := hs
  distinct := hd
  Q := A.stockProjection
  finite := by
    have hadj : IsSelfAdjoint A.stockProjection := by
      change A.stockProjection.adjoint = _
      simp [stockProjection, projector]
    have hsq : A.stockProjection * A.stockProjection = A.stockProjection := by
      ext v
      exact A.stockProjection_fixed (A.empty.toContinuousLinearMap.adjoint v)
    have hfinite : Module.Finite ℂ (LinearMap.range A.stockProjection.toLinearMap) := by
      rw [stockProjection_range]
      exact Module.Finite.range _
    refine ⟨hadj, hsq, hfinite, ?_⟩
    exact fun v => A.packet (A.empty.toContinuousLinearMap.adjoint v)
  V := fun s k => A.dialColumn (s, k)
  one := fun s k v => A.one (s, k) (A.empty.toContinuousLinearMap.adjoint v)
  orthogonal := by
    intro s k t l
    rw [dialColumn_pair]
    by_cases h : s = t ∧ k = l
    · simp [h]
    · have hp : (s, k) ≠ (t, l) :=
        fun he => h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
      simp [h, hp]
  reverse := fun s k t l v => A.dialColumn_mate (s, k) (t, l) v

variable {w : Field x} {ι : Type} [Fintype ι] {G : OscFrame w ι}
  {D : Ordinary G} {S ε : ℝ} {y : Means ι} {g : List (Step ι)} {t : List (ℝ × ℝ)}

/-- A native circle's normalized initial coefficients transfer a reached
stock error to its full clock superposition with constant one. -/
theorem startClock_error_le [Module.Finite ℂ K.E]
    (hs : ∀ s k, Annular (f s k) ∧ TensorOnly (f s k))
    (hd : ∀ s k u l,
      pairAmp (f s k) (f u l) = (if s = u ∧ k = l then 1 else 0) ∧
      pairAmp (f s k) (realMate (f u l)) = 0)
    (C : Canonical.Timing.Circle D S ε y g t) (hw : 0 < C.weight r)
    (s : Preset) (v : x.H.E) (u : K.E) :
    ‖Canonical.Timing.startClock (A.toDialBank hs hd) C s v -
      ∑ k : Frequency r, (C.initial k / C.weight r) • A.occupied (s, k) u‖ ≤
      ‖v - A.empty u‖ := by
  let a : Frequency r → ℂ := fun k => C.initial k / C.weight r
  change ‖(∑ k, a k • A.dialColumn (s, k) v) - ∑ k, a k • A.occupied (s, k) u‖ ≤ _
  apply A.sum_dialColumn_error s
  have hsq : C.weight r ^ 2 = ∑ k : Frequency r, ‖C.initial k‖ ^ 2 := by
    unfold Canonical.Timing.Circle.weight
    exact Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  simp only [a, norm_div, Complex.norm_real, Real.norm_of_nonneg hw.le, div_pow]
  rw [← Finset.sum_div, ← hsq, div_self (pow_ne_zero _ hw.ne')]

end DialOccupationSlice

open Canonical.InstalledSupply

variable {w : Field x} {ι : Type} [Fintype ι] {G : OscFrame w ι}
  {U : Ordinary G} {m : ℕ} {K : Hilbert} [Module.Finite ℂ K.E]
  {F : Canonical.Spares.Frame U m}

omit [Fintype ι] in
/-- This is the same Fourier bank, with its installed low Gram inputs. -/
theorem InstalledDialModes.dialBank_of_slice (M : InstalledDialModes F r)
    (A : DialOccupationSlice (x := x) M.f K) :
    ∃ B : Canonical.Timing.DialBank x r, B.f = M.f ∧
      (∀ v, B.Q v = v ↔ v ∈ Set.range A.empty) ∧
      Canonical.Spares.disjointClock F B ∧
      ∀ s k z, z ∈ tsupport (B.f s k) → c.length * ‖z‖ ≤ lowEdge x / 2 := by
  let B := A.toDialBank M.smooth M.distinct
  exact ⟨B, rfl, A.stockProjection_eq_self_iff, M.forInstalledLowGram B rfl⟩

end QG.Scalar.Laboratory
