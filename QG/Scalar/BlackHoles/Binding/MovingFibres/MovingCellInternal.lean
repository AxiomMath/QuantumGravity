import QG.Scalar.BlackHoles.Binding.MovingFibres.MovingCellCoefficients
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowTableSpectrum
import QG.Witness.Split

/-! The full internal multiplicity space and its travelling Fock reads. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.Witness QG.Recognition
open scoped Classical ENNReal InnerProductSpace

namespace QG.Scalar.Binding.MovingCellInternal

open QG.Canonical.MovingProduct (Internal Internal.allowed)
open MovingCellCoefficients (InternalCoordinates linearRepresentative linearRepresentative_ae)
open QG.Boson (WaveIndex waveMeasure)

abbrev Allowed (N : ℕ) := {i : Internal // i.allowed N}

private def scalar : Hilbert where
  E := ℂ

/-- One scalar copy for each allowed digit, quotient, rotation and magnetic label. -/
abbrev complement (N : ℕ) : Hilbert := joint scalar (Allowed N)

/-- The same countable multiplicity, with a full travelling Fock vector at each label. -/
abbrev internal (H : Hilbert) (N : ℕ) : Hilbert := joint H (Allowed N)

/-- The coordinate basis on the scalar multiplicity space. -/
def basis (N : ℕ) : HilbertBasis (Allowed N) ℂ (complement N).E :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ _)

private theorem splitExists (H : Hilbert) (N : ℕ) :
    ∃ S : Split H (complement N) (internal H N),
      ∀ t u, S.pair t u = tensorVector (basis N) t u := by
  obtain ⟨κ, e, _⟩ := exists_hilbertBasis ℂ H.E
  let _ := QG.Registration.countableBasisIndex e
  obtain ⟨V, hV⟩ := flipExists e (basis N)
  let U : Unitary (internal H N) (joint (complement N) κ) := V
  let I : Unitary (internal H N) (internal H N) := LinearIsometryEquiv.refl ℂ _
  refine ⟨⟨tensorVector (basis N), fun t u s w => tensorInner (basis N) t s u w, ?_,
    firstChannel I, firstChannel U, ?_, ?_⟩, fun _ _ => rfl⟩
  · have h := (QG.Recognition.totalSpan _).mp (tensorTotal H (basis N))
    apply h.mono
    apply Submodule.span_mono
    rintro _ ⟨p, rfl⟩
    exact ⟨p.1, p.2, rfl⟩
  · intro T t u
    rw [firstChannelApply]
    exact lp.ext (funext fun i => map_smul T ⟪basis N i, u⟫_ℂ t)
  · intro T t u
    rw [firstChannelApply, U.symm_apply_eq]
    change amplify κ T (V (tensorVector (basis N) t u)) = V (tensorVector (basis N) t (T u))
    rw [hV, hV]
    exact lp.ext (funext fun j => map_smul T ⟪e j, t⟫_ℂ u)

/-- Tensor splitting on the prescribed multiplicity Hilbert space. -/
def split (H : Hilbert) (N : ℕ) : Split H (complement N) (internal H N) :=
  (splitExists H N).choose

theorem split_pair_apply (H : Hilbert) (N : ℕ) (t : H.E) (u : (complement N).E)
    (i : Allowed N) : (split H N).pair t u i = ⟪basis N i, u⟫_ℂ • t :=
  congrArg (fun v : (internal H N).E => v i) ((splitExists H N).choose_spec t u)

variable {c : Constants} (x : Realized c)

private abbrev sectors := RowTableSpectrum.sectors x

/-- The scalar travelling coefficient as a linear L² class. -/
def travellingClass (i : WaveIndex) : x.H.E →ₗ[ℂ] Lp ℂ 2 (waveMeasure i) :=
  (sectors x).coordinate i

/-- Linear representatives of the scalar shell classes, with their shellwise read law. -/
structure ShellRepresentatives where
  read : ∀ n, Lp ℂ 2 (volume : Measure (Shell n)) →ₗ[ℂ] (Shell n → ℂ)
  agrees : ∀ n (f : Lp ℂ 2 (volume : Measure (Shell n))), read n f =ᵐ[volume] f

/-- Algebraic representatives suffice for the internal space and its pair laws. -/
def algebraicRepresentatives : ShellRepresentatives where
  read _ := linearRepresentative volume
  agrees _ := linearRepresentative_ae

section Representative

variable (R : ShellRepresentatives)

private def travellingRead (n : ℕ) (σ : Spins n) : x.H.E →ₗ[ℂ] (Shell n → ℂ) :=
  (R.read n).comp (travellingClass x ⟨n, σ⟩)

private theorem travellingRead_ae (n : ℕ) (σ : Spins n) (v : x.H.E) :
    travellingRead x R n σ v =ᵐ[volume] fun k => x.F.wave n v k σ :=
  (R.agrees n (travellingClass x ⟨n, σ⟩ v)).trans
    ((sectors x).coordinate_ae ⟨n, σ⟩ v)

private def travellingWave (n : ℕ) : x.H.E →ₗ[ℂ] Sector n where
  toFun v k σ := travellingRead x R n σ v k
  map_add' v w := by
    funext k σ
    exact congrFun (map_add (travellingRead x R n σ) v w) k
  map_smul' a v := by
    funext k σ
    exact congrFun (map_smul (travellingRead x R n σ) a v) k

private theorem travellingWave_ae (n : ℕ) (v : x.H.E) :
    travellingWave x R n v =ᵐ[volume] x.F.wave n v :=
  (ae_all_iff.mpr (travellingRead_ae x R n · v)).mono fun _ h => funext h

/-- Read the travelling coefficient at every allowed index. Forbidden entries vanish pointwise. -/
def coefficient (N n : ℕ) : (internal x.H N).E →ₗ[ℂ] (Internal → Sector n) :=
  LinearMap.pi fun i =>
    if hi : i.allowed N then
      (travellingWave x R n).comp (lp.evalₗ (fun _ : Allowed N => x.H.E) 2 ⟨i, hi⟩)
    else 0

theorem coefficient_forbidden (N n : ℕ) (i : Internal) (hi : ¬ i.allowed N)
    (v : (internal x.H N).E) : coefficient x R N n v i = 0 := by
  change (if h : i.allowed N then
      (travellingWave x R n).comp (lp.evalₗ (fun _ : Allowed N => x.H.E) 2 ⟨i, h⟩)
    else 0) v = 0
  rw [dite_eq_right hi, LinearMap.zero_apply]

private theorem coefficient_allowed {N n : ℕ} (v : (internal x.H N).E)
    (i : Allowed N) : coefficient x R N n v i.val = travellingWave x R n (v i) := by
  change (if h : i.val.allowed N then
      (travellingWave x R n).comp (lp.evalₗ (fun _ : Allowed N => x.H.E) 2 ⟨i.val, h⟩)
    else 0) v = _
  rw [dite_eq_left i.property]
  rfl

/-- For each allowed label, the literal coefficient represents its canonical Fock L² class. -/
theorem coefficient_ae {N n : ℕ} (v : (internal x.H N).E) (i : Allowed N) (σ : Spins n) :
    (fun k => coefficient x R N n v i.val k σ) =ᵐ[volume]
      (travellingClass x ⟨n, σ⟩ (v i) : Shell n → ℂ) := by
  rw [coefficient_allowed]
  exact R.agrees n (travellingClass x ⟨n, σ⟩ (v i))

/-- At an allowed label the coefficient is exactly the chosen representative. -/
theorem coefficient_repr {N n : ℕ} (v : (internal x.H N).E) (i : Allowed N) (σ : Spins n) :
    (fun k => coefficient x R N n v i.val k σ) =
      R.read n (travellingClass x ⟨n, σ⟩ (v i)) := by
  rw [coefficient_allowed]
  rfl

/-- The pair identity holds on one conull shell set for all internal labels and spins. -/
theorem coefficient_onPair (N n : ℕ) (t : x.H.E) (u : (complement N).E) :
    ∀ᵐ k ∂volume, ∀ i σ, coefficient x R N n ((split x.H N).pair t u) i k σ =
      if hi : i.allowed N then x.F.wave n t k σ * ⟪basis N ⟨i, hi⟩, u⟫_ℂ else 0 := by
  filter_upwards [travellingWave_ae x R n t] with k hk i σ
  by_cases hi : i.allowed N
  · rw [dite_eq_left hi, coefficient_allowed x R ((split x.H N).pair t u) ⟨i, hi⟩,
      split_pair_apply, map_smul]
    change ⟪basis N ⟨i, hi⟩, u⟫_ℂ * travellingWave x R n t k σ = _
    rw [hk, mul_comm]
  · rw [dite_eq_right hi, coefficient_forbidden x R N n i hi]
    rfl

private theorem wave_norm (v : x.H.E) :
    HasSum (fun n => ∫ k : Shell n, ∑ σ, ‖x.F.wave n v k σ‖ ^ 2) (‖v‖ ^ 2) := by
  apply ((sectors x).coordinate_sum v).sigma
  intro n
  rw [integral_finsetSum]
  · apply (hasSum_fintype _).congr_fun
    intro σ
    exact sqNorm ((x.F.valid n v).1 σ)
  · intro σ _
    exact sqInt ((x.F.valid n v).1 σ)

private def allowedEmbedding (N : ℕ) : ℕ × Allowed N ↪ ℕ × Internal where
  toFun q := (q.1, q.2.val)
  inj' q r h := by
    change (q.1, q.2.val) = (r.1, r.2.val) at h
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Prod.mk.inj h).2)

/-- The full internal norm uses every occupation, allowed label and spin. -/
theorem coefficient_norm (N : ℕ) (v : (internal x.H N).E) :
    HasSum (fun q : ℕ × Internal => ∫ k : Shell q.1, ∑ σ, ‖coefficient x R N q.1 v q.2 k σ‖ ^ 2)
      (‖v‖ ^ 2) := by
  let f (q : Allowed N × ℕ) := ∫ k : Shell q.2, ∑ σ, ‖x.F.wave q.2 (v q.1) k σ‖ ^ 2
  have hs : Summable f := by
    refine (summable_prod_of_nonneg (fun q => integral_nonneg fun _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _)).mpr ⟨fun i => (wave_norm x (v i)).summable, ?_⟩
    exact (idleSquare v).summable.congr fun i => (wave_norm x (v i)).tsum_eq.symm
  have h := hs.hasSum.prod_fiberwise fun i => wave_norm x (v i)
  have hf : HasSum f (‖v‖ ^ 2) := by rw [← h.unique (idleSquare v)]; exact hs.hasSum
  have hw := (Equiv.prodComm ℕ (Allowed N)).hasSum_iff.mpr hf
  apply ((hasSum_extend_zero (allowedEmbedding N).injective).mpr hw).congr_fun
  rintro ⟨n, i⟩
  by_cases hi : i.allowed N
  · rw [show (n, i) = allowedEmbedding N (n, ⟨i, hi⟩) from rfl,
      (allowedEmbedding N).injective.extend_apply]
    change (∫ k : Shell n, ∑ σ, ‖coefficient x R N n v i k σ‖ ^ 2) =
      ∫ k : Shell n, ∑ σ, ‖x.F.wave n (v ⟨i, hi⟩) k σ‖ ^ 2
    rw [coefficient_allowed x R v ⟨i, hi⟩]
    apply integral_congr_ae
    filter_upwards [travellingWave_ae x R n (v ⟨i, hi⟩)] with k hk
    rw [hk]
  · rw [coefficient_forbidden x R N n i hi, Function.extend_apply' (f := allowedEmbedding N) _ _ _]
    · simp
    · rintro ⟨q, hq⟩
      have he : q.2.val = i := congrArg Prod.snd hq
      exact hi (he ▸ q.2.property)

/-- The internal coordinates with any specified linear shell representatives. -/
def coordinatesWith {N : ℕ} (hN : 0 < N) : InternalCoordinates x N where
  positive := hN
  internal := internal x.H N
  complement := complement N
  split := split x.H N
  basis := basis N
  coefficient := coefficient x R N
  forbidden n i hi v := coefficient_forbidden x R N n i hi v
  onPair := coefficient_onPair x R N
  norm := coefficient_norm x R N

end Representative

/-- The frozen moving-cell internal coordinates exist for every positive digit count. -/
def coordinates {N : ℕ} (hN : 0 < N) : InternalCoordinates x N :=
  coordinatesWith x algebraicRepresentatives hN

end QG.Scalar.Binding.MovingCellInternal
