import QG.Scalar.Measurements.NullFaces.Operators.FaceMomentumCount

/-! Finite-dimensional subspaces on the original Fock carrier. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Recognition QG.Boson

variable {H : Hilbert} {hbar : ℝ} {d : ℕ}

private abbrev FaceModeSectorCoords (n : ℕ) := Spins n → Lp ℂ 2 (volume : Measure (Shell n))

private def faceModeProduct (f : Fin d → Amp) (n : ℕ) (τ : Fin n → Fin d) :
    FaceModeSectorCoords n := fun i => sqRep volume (fun k => productSector (f ∘ τ) k i)

private def faceModeSectorSpan (f : Fin d → Amp) (n : ℕ) : Submodule ℂ (FaceModeSectorCoords n) :=
  Submodule.span ℂ (Set.range (faceModeProduct f n))

private def faceModeSectorCoords (F : Fock H hbar) (n : ℕ) : H.E →ₗ[ℂ] FaceModeSectorCoords n :=
  LinearMap.pi fun i => (faceFockSectors F).coordinate ⟨n, i⟩

/-- Physical symmetric-sector vectors through the particle cap. The
wave in each sector lies in the span of products of the retained modes,
with the same coefficients for all spin components. -/
def faceFockModeSpace (F : Fock H hbar) (f : Fin d → Amp) (N : ℕ) : Submodule ℂ H.E :=
  ⨅ n : ℕ, (if n ≤ N then faceModeSectorSpan f n else ⊥).comap (faceModeSectorCoords F n)

private theorem faceFockModeSpace_mem {F : Fock H hbar} {f : Fin d → Amp} {N : ℕ} {v : H.E} :
    v ∈ faceFockModeSpace F f N ↔ ∀ n : ℕ, faceModeSectorCoords F n v ∈
      (if n ≤ N then faceModeSectorSpan f n else ⊥) := by
  simp only [faceFockModeSpace, Submodule.mem_iInf, Submodule.mem_comap]

theorem faceFockModeSpace_finite (F : Fock H hbar) (f : Fin d → Amp) (N : ℕ) :
    FiniteDimensional ℂ (faceFockModeSpace F f N) := by
  let K := faceFockModeSpace F f N
  let I := Fin (N + 1)
  let : ∀ i : I, FiniteDimensional ℂ (faceModeSectorSpan f i.val) := fun i =>
    FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let C : K →ₗ[ℂ] (∀ i : I, faceModeSectorSpan f i.val) :=
    LinearMap.pi fun i =>
      ((faceModeSectorCoords F i.val).comp K.subtype).codRestrict
        (faceModeSectorSpan f i.val) fun u => by
          have hi : i.val ≤ N := Nat.le_of_lt_succ i.isLt
          have h := faceFockModeSpace_mem.mp u.property i.val
          rw [ite_eq_left hi] at h
          exact h
  apply FiniteDimensional.of_injective C
  intro u v huv
  apply Subtype.ext
  have hCoordinate (n : ℕ) : faceModeSectorCoords F n (u : H.E) =
      faceModeSectorCoords F n (v : H.E) := by
    have hu := faceFockModeSpace_mem.mp u.property n
    have hv := faceFockModeSpace_mem.mp v.property n
    by_cases hi : n ≤ N
    · let p : I := ⟨n, Nat.lt_succ_of_le hi⟩
      exact congrArg (fun w : ∀ i : I, faceModeSectorSpan f i.val => (w p).val) huv
    · simp only [ite_eq_right hi, Submodule.mem_bot] at hu hv
      exact hu.trans hv.symm
  apply (faceFockSectors F).ext
  intro n
  refine (ae_all_iff.2 fun i : Spins n => ?_).mono fun _ hk => funext hk
  have hu := (faceFockSectors F).coordinate_ae ⟨n, i⟩ (u : H.E)
  have hi : (faceFockSectors F).coordinate ⟨n, i⟩ (u : H.E) =
      (faceFockSectors F).coordinate ⟨n, i⟩ (v : H.E) := congrFun (hCoordinate n) i
  rw [hi] at hu
  exact hu.symm.trans ((faceFockSectors F).coordinate_ae ⟨n, i⟩ (v : H.E))

/-- Product expansions on uncapped sectors, together with zero waves above
the cap, put the actual Fock vector in the finite-dimensional space. -/
theorem faceFockModeSpace_of_waves (F : Fock H hbar) (f : Fin d → Amp)
    (hf : ∀ i, Amplitude (f i)) (N : ℕ) (v : H.E)
    (hRetained : ∀ n ≤ N, ∃ c : (Fin n → Fin d) → ℂ,
      F.wave n v =ᵐ[volume] ∑ τ, c τ • productSector (f ∘ τ))
    (hZero : ∀ n > N, F.wave n v =ᵐ[volume] 0) : v ∈ faceFockModeSpace F f N := by
  apply faceFockModeSpace_mem.mpr
  intro n
  let S := faceFockSectors F
  by_cases hn : n ≤ N
  · rw [ite_eq_left hn]
    obtain ⟨c, hExpansion⟩ := hRetained n hn
    have hLp : faceModeSectorCoords F n v =
        ∑ τ : Fin n → Fin d, c τ • faceModeProduct f n τ := by
      funext i
      simp only [Finset.sum_apply, Pi.smul_apply]
      change S.coordinate ⟨n, i⟩ v = ∑ τ : Fin n → Fin d, c τ • faceModeProduct f n τ i
      apply Lp.ext
      have hTerm : ∀ᵐ k ∂(volume : Measure (Shell n)), ∀ τ : Fin n → Fin d,
          (c τ • faceModeProduct f n τ i : Lp ℂ 2 volume) k =
            c τ * productSector (f ∘ τ) k i := by
        apply ae_all_iff.mpr
        intro τ
        have hProd := sqCoe (product_mem (fun j => hf (τ j)) i)
        filter_upwards [Lp.coeFn_smul (c τ) (faceModeProduct f n τ i), hProd] with k hk hp
        change faceModeProduct f n τ i k = productSector (f ∘ τ) k i at hp
        rw [hk, Pi.smul_apply, hp, smul_eq_mul]
      filter_upwards [S.coordinate_ae ⟨n, i⟩ v, hExpansion, hTerm, Lp.coeFn_finsetSum
        Finset.univ (fun τ : Fin n → Fin d => c τ • faceModeProduct f n τ i)] with
        k hk he ht hs
      rw [hk, hs]
      change F.wave n v k i = _
      rw [he]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ht]
    rw [hLp]
    exact Submodule.sum_mem _ fun τ _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self τ))
  · rw [ite_eq_right hn, Submodule.mem_bot]
    funext i
    change S.coordinate ⟨n, i⟩ v = 0
    apply Lp.ext
    filter_upwards [S.coordinate_ae ⟨n, i⟩ v, hZero n (lt_of_not_ge hn), Lp.coeFn_zero
      ℂ 2 (waveMeasure ⟨n, i⟩)] with k hk he hz
    rw [hk, hz]
    change F.wave n v k i = 0
    simp only [he, Pi.zero_apply]

theorem faceFockModeSpace_vacuum (F : Fock H hbar) (f : Fin d → Amp)
    (hf : ∀ i, Amplitude (f i)) (N : ℕ) : F.o ∈ faceFockModeSpace F f N := by
  apply faceFockModeSpace_of_waves F f hf N F.o
  · intro n _
    cases n with
    | zero =>
      refine ⟨fun _ => 1, ?_⟩
      filter_upwards [F.exponential 0 zero_amplitude 0] with k hk
      funext i
      change F.wave 0 F.o k = exponentialSector 0 0 k at hk
      simp [hk, exponentialSector, productSector]
    | succ n =>
      refine ⟨fun _ => 0, ?_⟩
      simpa using vacuum_positive F (Nat.succ_ne_zero n)
  · intro n hn
    exact vacuum_positive F (Nat.ne_of_gt (lt_of_le_of_lt (Nat.zero_le _) hn))

end QG.Scalar.Laboratory
