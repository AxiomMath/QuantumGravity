import QG.Scalar.Scattering.Reserves.ReserveLargeShapes
import QG.Scalar.Scattering.Reserves.ReserveRestPositive
import QG.Scalar.Scattering.Reserves.ReservePatchVectors
import QG.Scalar.Scattering.Reserves.ReserveFour

/-! Large-count radial reserves on the physical occupation chart and their
countable assembly with the four-particle lane. -/

noncomputable section
open Filter MeasureTheory Set
open scoped ENNReal Classical Topology InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel Canonical.LogMass Canonical.CellReserve Canonical.RadialDelay CellProfiles

open private reserveAnnulus reserveAnnulus_open reserveAnnulus_disjoint reserveAnnulus_measure
  reserveAnnulus_eligible from QG.Scalar.Scattering.Reserves.ReserveScalarDimensions

open private reservePatchWave from QG.Scalar.Scattering.Reserves.ReservePatchVectors

variable {c : Constants} {M : UpperMesh} {ϑ : Cutoff} {j : ℕ}

private def permutePatch {n : ℕ} (U : Set (Shell n)) : Set (Shell n) :=
  ⋃ σ : Equiv.Perm (Fin n), (fun q => q ∘ σ) ⁻¹' U

private theorem isOpen_permutePatch {n : ℕ} {U : Set (Shell n)} (hU : IsOpen U) :
    IsOpen (permutePatch U) :=
  isOpen_iUnion fun σ => hU.preimage (continuous_pi fun i => continuous_apply (σ i))

private theorem subset_permutePatch {n : ℕ} (U : Set (Shell n)) : U ⊆ permutePatch U := by
  intro q hq
  exact mem_iUnion.mpr ⟨Equiv.refl _, hq⟩

private theorem permutePatch_perm {n : ℕ} (U : Set (Shell n))
    (σ : Equiv.Perm (Fin n)) (q : Shell n) :
    q ∘ σ ∈ permutePatch U ↔ q ∈ permutePatch U := by
  simp only [permutePatch, mem_iUnion, mem_preimage]
  constructor
  · rintro ⟨τ,hτ⟩
    exact ⟨τ.trans σ, hτ⟩
  · rintro ⟨τ,hτ⟩
    refine ⟨τ.trans σ.symm, ?_⟩
    have he : (q ∘ σ) ∘ (τ.trans σ.symm) = q ∘ τ := by
      funext i
      exact congrArg q (σ.apply_symm_apply (τ i))
    rwa [he]

private theorem reserve_open_patch_ample (x : Realized c) (p : Profile c M ϑ j)
    {n : ℕ} (hn : 2 ≤ n) (G : Set (Space3 × Shell n)) (hG : IsOpen G)
    (hseed : ∀ P, eligible c M j P → ∃ q ∈ unitShapes n, (P,q) ∈ G)
    (hperm : ∀ P q (σ : Equiv.Perm (Fin n)), (P,q ∘ σ) ∈ G ↔ (P,q) ∈ G) :
    ∃ v : ℕ → x.H.E, Orthonormal ℂ v ∧
      ∀ k, tensorRange x p (fun P => unitShapes n ∩ (fun q => (P,q)) ⁻¹' G) (v k) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hn
  let R := c.mass * M.edge (j+1)
  let shapes (P : Space3) := unitShapes (2+n) ∩ (fun q => (P,q)) ⁻¹' G
  have hmass : 0 < c.mass := Real.sqrt_pos.2 (div_pos c.quantum c.gravity)
  have he : 0 < M.edge (j+1) := M.low.trans_le
    (M.first ▸ M.ordered.monotone (Nat.zero_le (j+1)))
  have hR : 0 < R := mul_pos hmass he
  have hV (l : ℕ) : ∃ (A : Set Space3) (U : Set (Shell (2+n))) (w : x.H.E),
      A ⊆ reserveAnnulus R l ∧ tensorRange x p shapes w ∧
      x.F.wave (2+n) w =ᵐ[volume] reservePatchWave p A U ∧ 0 < ‖w‖ := by
    have hAnn := reserveAnnulus_measure hR l
    have hAnnN : (reserveAnnulus R l).Nonempty := by
      by_contra! h
      rw [h, measure_empty] at hAnn
      exact (lt_irrefl 0) hAnn.1
    obtain ⟨P,hP⟩ := hAnnN
    obtain ⟨q,hq,hqG⟩ := hseed P (reserveAnnulus_eligible c M j l hP)
    obtain ⟨A,U,hA,hPA,hU,hqU,hprod⟩ := mem_nhds_prod_iff'.mp (hG.mem_nhds hqG)
    let B := A ∩ reserveAnnulus R l
    let V := permutePatch U
    have hB : IsOpen B := hA.inter (reserveAnnulus_open R l)
    have hBAnn : B ⊆ reserveAnnulus R l := inter_subset_right
    have hV : IsOpen V := isOpen_permutePatch hU
    have hB₀ : 0 < (volume : Measure Space3) B := hB.measure_pos volume ⟨P, hPA, hP⟩
    have hBfin : (volume : Measure Space3) B < ⊤ := (measure_mono hBAnn).trans_lt hAnn.2
    have hV₀ : 0 < occupationRestMeasure n V :=
      reserve_restMeasure_open_pos c ϑ hV ⟨q, hq, subset_permutePatch U hqU⟩
    have hsh : ∀ Q ∈ B, unitShapes (2+n) ∩ V ⊆ shapes Q := by
      intro Q hQ s hs
      obtain ⟨σ,hσ⟩ := mem_iUnion.mp hs.2
      exact ⟨hs.1,(hperm Q s σ).mp (hprod ⟨hQ.1,hσ⟩)⟩
    obtain ⟨w,hw,hwW,hwN⟩ := exists_reservePatchVector x p hB.measurableSet hV.measurableSet
      (hBAnn.trans (reserveAnnulus_eligible c M j l)) hBfin (permutePatch_perm U) hsh
    refine ⟨B,V,w,hBAnn,hw,hwW,?_⟩
    have hpos : 0 < ‖w‖ ^ 2 := by
      rw [hwN]
      exact ENNReal.toReal_pos (mul_ne_zero hB₀.ne' hV₀.ne')
        (ENNReal.mul_lt_top hBfin (measure_lt_top _ _)).ne
    by_contra! hw0
    rw [le_antisymm hw0 (norm_nonneg _), zero_pow (by decide : (2 : ℕ) ≠ 0)] at hpos
    exact (lt_irrefl 0) hpos
  choose A U w hA hwT hwW hwN using hV
  let v (l : ℕ) := ((‖w l‖⁻¹ : ℝ) : ℂ) • w l
  refine ⟨v, ?_, fun l => (reserveRange x p shapes).smul_mem _ (hwT l)⟩
  refine orthonormal_iff_ite.2 fun l k => ?_
  by_cases hk : l = k
  · subst k
    have hv : ‖v l‖ = 1 := by
      simp only [v, norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (hwN l).ne']
    simp only [ite_true, inner_self_eq_norm_sq_to_K, hv, one_pow, RCLike.ofReal_one]
  · have hAB : Disjoint (A l) (A k) :=
      (reserveAnnulus_disjoint hR hk).mono (hA l) (hA k)
    simp only [v, hk, ite_false, inner_smul_left, inner_smul_right,
      reservePatch_orthogonal p hAB (hwW l) (hwW k) (hwT k).1, mul_zero]

private def physicalReserveLane (x : Realized c) {n : ℕ} (hn : 2 ≤ n) (p : Profile c M ϑ j)
    (shapes : Space3 → Set (Shell n))
    (hp : ∀ P, p.value (-P) = p.value P)
    (hneg : ∀ P q, -q ∈ shapes (-P) ↔ q ∈ shapes P)
    (ham : ∃ v : ℕ → x.H.E, Orthonormal ℂ v ∧ ∀ k, tensorRange x p shapes (v k)) :
    Lane x p shapes := by
  have hcount : n = 2 + (n - 2) := by omega
  generalize n - 2 = k at hcount
  subst n
  exact {
    range := reserveRange x p shapes
    closed := reserveRange_closed x p shapes
    exactRange := fun _ => Iff.rfl
    inCell := fun _ hv => reserveTensorRange_cell x p hv
    realRange := fun _ hv => reserveTensorRange_mate x p hp hneg hv
    ample := ham }

/-- The canonical large-count lane, including exact support, closedness, reality,
the absolute lab-energy width and a countably infinite orthonormal family. -/
def largeReserve (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (j m : ℕ)
    (hfloor : (C.d j)^(-4 : ℤ) ≤ M.edge j / 8) : Large x C ϑ j m where
  profile := largeProfile c M ϑ j m
  width := largeProfile_width c M ϑ j m
  shapes := reserveLargeShapes C ϑ j m
  patch := fun _ hP => reserveLargeShapes_patch C hP hfloor
  geometry := fun _ _ _ hq _ hy => reserveLargeShapes_geometry C hq hy
  lane := physicalReserveLane x (by omega) (largeProfile c M ϑ j m) _
    (fun P => largeProfile_radial c M ϑ j m (-P) P (norm_neg P))
    (reserveLargeShapes_mate C)
    (reserve_open_patch_ample x (largeProfile c M ϑ j m) (by omega) _
      (isOpen_reserveLargeOpen C) (fun P hP => reserveLargeOpen_seed C P hP hfloor)
      (reserveLargeOpen_perm C))

/-- The four-particle lane and every active large-count lane on one set of
reserve blocks. The floor bound is exactly the input to hard-leg separation. -/
def physicalReserveData (x : Realized c) (C : Blocks M) (ϑ : Cutoff) (hres : 1 ≤ C.Eres) :
    Data x M ϑ where
  blocks := C
  four j _ := fourReserve x M ϑ j
  fourWidth := Eventually.of_forall fun j _ P hP hbelow _ =>
    fourProfile_width c M ϑ j P hP hbelow
  large j m hj _ := largeReserve x C ϑ j m (reserve_threshold_floor C hres j hj)

end QG.Scalar.Scattering
