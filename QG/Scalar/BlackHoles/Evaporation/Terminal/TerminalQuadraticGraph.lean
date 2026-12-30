import QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalOscillatorLift
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalSymplecticBlocks
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAmbientFlow
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalCompactControl
import QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
import QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze
import QG.Scalar.BlackHoles.Records.Histories.BareCarrier
import QG.Scalar.Scattering.Collision.Generators.CoreDense

/-! Finite terminal symplectic transport with the physical Fock spectator. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace ComplexConjugate Classical NNReal Topology

namespace QG.Scalar.Evaporation.TerminalQuadraticGraph

open ScalarModel Boson Oscillator Recognition Approximation Witness QG.Scalar.Microscopic
open QG.Scalar.Geometry.PriorGaussian
open QG.Scalar.Evaporation.SortedSlotAlgebra
open QG.Canonical.CompactModes


open private ampLp_portSum pairAmp_portSum_left remainderCoherent remainderCoherent_total
  from QG.Scalar.BlackHoles.Microscopic.Partners.VisitSlot
open private slotSpan slotCoherent slotSplit_coherent coherentPair_total orthogonal_portSum
  from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private slotCoherent_total from QG.Scalar.BlackHoles.Evaporation.Observations.SortedSlotAlgebra
open private physicalSectors physicalExpVec_eq physicalWeyl_eq physicalExpVec_congr
  physicalWeyl_congr physicalWeyl_mul fockTransfer_of_labels labelSkew phaseOfCoords
  phaseOfCoords_sub phaseOfCoords_inner_im phaseOfCoords_norm_sq phaseOfCoords_oscillatorLabel
  from QG.Scalar.Geometry.Normalization.PriorGaussianFockTransfer
open private matrixMap matrixMap_adj matrixChange
  from QG.Scalar.Geometry.Normalization.PriorGaussianSqueeze
open private liftLeft liftLeft_pair from QG.Scalar.BlackHoles.Records.Histories.BareCarrier
open private jacobian from QG.Scalar.Geometry.Normalization.PriorGaussianLinearChange
open private spectrum_Iic_tendsto from QG.Scalar.Scattering.Collision.Generators.CoreDense

variable {n : ℕ} {c : Constants} {x : Realized c}

/-- The two real oscillator labels are the real and imaginary parts
of the coefficient in each original physical one-particle mode. -/
def coefficients (z : Coord n × Coord n) : Fin n →₀ ℂ :=
  (Finsupp.linearEquivFunOnFinite ℂ ℂ (Fin n)).symm (complexLabel (phaseOfCoords z))

/-- The physical amplitude in the ordered real and imaginary quadratures. -/
def finiteLabel (e : Fin n → Amp) (z : Coord n × Coord n) : Amp :=
  portSum e (coefficients z)

@[simp] theorem coefficients_apply (z : Coord n × Coord n) (i : Fin n) :
    coefficients z i = ⟨z.1 i, z.2 i⟩ := by
  simp only [coefficients, Finsupp.linearEquivFunOnFinite_symm_apply]
  rfl

private theorem coefficients_surj : Function.Surjective (@coefficients n) := by
  intro a
  let w : EuclideanSpace ℂ (Fin n) := WithLp.toLp 2 a
  refine ⟨oscillatorLabel (realLabel w), ?_⟩
  rw [coefficients, phaseOfCoords_oscillatorLabel, complexLabel_realLabel]
  exact Finsupp.linearEquivFunOnFinite_symm_coe ℂ ℂ (Fin n) a

private theorem coefficients_sub (z t : Coord n × Coord n) :
    coefficients (z - t) = coefficients z - coefficients t := by
  rw [coefficients, phaseOfCoords_sub, complexLabel_sub]
  exact map_sub _ _ _

private theorem finiteLabel_valid (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (z : Coord n × Coord n) : Amplitude (finiteLabel e z) :=
  portSum_valid e he _

private theorem finiteLabel_pair (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)
    (z t : Coord n × Coord n) :
    pairAmp (finiteLabel e z) (finiteLabel e t) =
      ⟪complexLabel (phaseOfCoords z), complexLabel (phaseOfCoords t)⟫_ℂ := by
  rw [finiteLabel, finiteLabel, pairAmp_portSum_left e he _
    (portSum_valid e he _), PiLp.inner_apply]
  simp_rw [pairAmp_portSum_right e he ho]
  rw [Finset.sum_subset (Finset.subset_univ _)]
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply', coefficients, Finsupp.linearEquivFunOnFinite_symm_apply]
  · intro i _ hi
    rw [Finsupp.notMem_support_iff.mp hi, map_zero, zero_mul]

private abbrev oneParticle (e : Fin n → Amp) : Submodule ℂ RealFrameAmbient :=
  Submodule.span ℂ (Set.range fun i => ampLp (e i))

private theorem portSum_mem (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (a : Fin n →₀ ℂ) : ampLp (portSum e a) ∈ oneParticle e := by
  rw [ampLp_portSum e he]
  exact Finsupp.mem_span_range_iff_exists_finsupp.mpr ⟨a, rfl⟩

private theorem oneParticle_represented (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    {f : Amp} (hf : ampLp f ∈ oneParticle e) :
    ∃ a, ampLp (portSum e a) = ampLp f := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hf
  exact ⟨a, (ampLp_portSum e he a).trans ha⟩

/-- A single finite orthonormal mode list contains the entire supplied
physical amplitude span. Apply this to the original and compact quadratures
together, including all their linear combinations. -/
theorem exists_finiteModes {ι : Type*} [Fintype ι] (g : ι → Amp) (hg : ∀ i, Amplitude (g i)) :
    ∃ (m : ℕ) (a : Fin m → Amp), (∀ i, Amplitude (a i)) ∧
      (∀ i j, pairAmp (a i) (a j) = if i = j then 1 else 0) ∧
      ∀ f, ampLp f ∈ Submodule.span ℂ (Set.range fun j => ampLp (g j)) →
        ∃ z, ampLp (finiteLabel a z) = ampLp f := by
  let index := Fintype.equivFin ι
  let modes (i : Fin (Fintype.card ι)) := g (index.symm i)
  have hmodes (i : Fin (Fintype.card ι)) : Amplitude (modes i) := hg _
  have hrange : Set.range (fun i => ampLp (modes i)) = Set.range (fun j => ampLp (g j)) := by
    ext v
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨index.symm i, rfl⟩
    · rintro ⟨j, rfl⟩
      exact ⟨index j, by simp [modes]⟩
  let C := Submodule.span ℂ (Set.range fun i => ampLp (modes i))
  let inst : FiniteDimensional ℂ C := FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  let b := stdOrthonormalBasis ℂ C
  have hRep (i : Fin (Module.finrank ℂ C)) :
      ∃ u : Fin (Fintype.card ι) →₀ ℂ, ampLp (portSum modes u) = (b i : RealFrameAmbient) := by
    obtain ⟨u, hu⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (b i).property
    exact ⟨u, (ampLp_portSum modes hmodes u).trans hu⟩
  choose u hu using hRep
  let a (i : Fin (Module.finrank ℂ C)) := portSum modes (u i)
  have ha (i : Fin (Module.finrank ℂ C)) : Amplitude (a i) := portSum_valid modes hmodes (u i)
  have hGram (i j : Fin (Module.finrank ℂ C)) :
      pairAmp (a i) (a j) = if i = j then 1 else 0 := by
    rw [← ampLp_inner (ha i) (ha j)]
    change ⟪ampLp (portSum modes (u i)), ampLp (portSum modes (u j))⟫_ℂ = _
    rw [hu i, hu j]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨_, a, ha, hGram, fun f hf => ?_⟩
  let v : C := ⟨ampLp f, by simpa only [C, hrange] using hf⟩
  have hv : (∑ i, b.repr v i • (b i : RealFrameAmbient)) = ampLp f := by
    simpa only [Submodule.coe_sum, Submodule.coe_smul] using
      congrArg (fun w : C => (w : RealFrameAmbient)) (b.sum_repr v)
  have hf' : ampLp f ∈ oneParticle a := by
    rw [← hv]
    apply Submodule.sum_mem
    intro i _
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨i, hu i⟩
  obtain ⟨d, hd⟩ := oneParticle_represented a ha hf'
  obtain ⟨z, rfl⟩ := coefficients_surj d
  exact ⟨z, hd⟩

private theorem carrier_eq_slot (F : Fock x.H c.hbar)
    (e : Fin n → Amp) (he : ∀ i, Amplitude (e i)) :
    fockCarrier F (oneParticle e) = slotSpan (physicalSectors F) e := by
  unfold fockCarrier slotSpan
  congr 2
  ext v
  constructor
  · rintro ⟨f, hf, hfC, rfl⟩
    obtain ⟨a, ha⟩ := oneParticle_represented e he hfC
    exact ⟨a, (physicalExpVec_eq F (portSum_valid e he a)).symm.trans
      (physicalExpVec_congr F (portSum_valid e he a) hf ha)⟩
  · rintro ⟨a, rfl⟩
    exact ⟨portSum e a, portSum_valid e he a, portSum_mem e he a,
      (physicalExpVec_eq F (portSum_valid e he a)).symm⟩

private theorem exists_oscillatorSlot (x : Realized c)
    (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    ∃ T : Unitary (oscillatorSpace n) (slotFock (physicalSectors x.F) e),
      ∀ z v, slotWeyl (physicalSectors x.F) e he (coefficients z) (T v) =
        T (weylCoord (1 / 2) z.1 z.2 v) := by
  let a := finiteLabel e
  have hValid := finiteLabel_valid e he
  obtain ⟨U, hU⟩ := fockTransfer_of_labels x.F (oneParticle e) a hValid
    (fun z => portSum_mem e he (coefficients z))
    (fun _ _ h => by
      obtain ⟨b, hb⟩ := oneParticle_represented e he h
      obtain ⟨z, rfl⟩ := coefficients_surj b
      exact ⟨z, hb⟩)
    (fun z t => by
      change ampLp (portSum e (coefficients (z - t))) = _
      rw [coefficients_sub, map_sub]
      exact ampLp_sub (hValid z) (hValid t))
    (fun z t => by rw [finiteLabel_pair e he ho, phaseOfCoords_inner_im])
    (fun z => by
      rw [← ampLp_norm (hValid z), norm_sq_eq_re_inner (𝕜 := ℂ), ampLp_inner (hValid z) (hValid z),
        finiteLabel_pair e he ho, ← norm_sq_eq_re_inner (𝕜 := ℂ), phaseOfCoords_norm_sq])
  let R := LinearIsometryEquiv.ofEq _ _ (carrier_eq_slot x.F e he)
  let T : Unitary (oscillatorSpace n) (slotFock (physicalSectors x.F) e) := U.trans R
  refine ⟨T, fun z v => ?_⟩
  apply Subtype.ext
  change (physicalSectors x.F).displacement (a z) (U v : x.H.E) =
    (U (oscillatorWeyl z v) : x.H.E)
  rw [← physicalWeyl_eq x.F (hValid z)]
  exact hU z v

/-- The Schrödinger chart of the selected factor in its original Weyl units. -/
def oscillatorSlot (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
    (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0) :
    Unitary (oscillatorSpace n) (slotFock (physicalSectors x.F) e) :=
  (exists_oscillatorSlot x e he ho).choose

variable (x : Realized c) (e : Fin n → Amp) (he : ∀ i, Amplitude (e i))
  (ho : ∀ i j, pairAmp (e i) (e j) = if i = j then 1 else 0)

/-- Extend one oscillator unitary by the identity on the full orthogonal Fock factor. -/
def onFock (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) : Unitary x.H x.H :=
  let T := oscillatorSlot x e he ho
  liftLeft (slotSplit (physicalSectors x.F) e he) ((T.symm.trans U).trans T)

theorem onFock_pair (U : Unitary (oscillatorSpace n) (oscillatorSpace n)) (v : (oscillatorSpace n).E)
    (r : (complementFock (physicalSectors x.F) e).E) :
    onFock x e he ho U ((slotSplit (physicalSectors x.F) e he).pair
      (oscillatorSlot x e he ho v) r) =
    (slotSplit (physicalSectors x.F) e he).pair (oscillatorSlot x e he ho (U v)) r := by
  rw [onFock, liftLeft_pair]
  simp only [LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply]

theorem displacement_pair (z : Coord n × Coord n) (u : (oscillatorSpace n).E)
    (r : (complementFock (physicalSectors x.F) e).E) :
    x.F.D (finiteLabel e z) ((slotSplit (physicalSectors x.F) e he).pair
      (oscillatorSlot x e he ho u) r) =
    (slotSplit (physicalSectors x.F) e he).pair
      (oscillatorSlot x e he ho (weylCoord (1 / 2) z.1 z.2 u)) r := by
  rw [physicalWeyl_eq x.F (finiteLabel_valid e he z)]
  change unitaryOp ((physicalSectors x.F).displacement (portSum e (coefficients z))) _ = _
  rw [displacement_slot_factor _ _ he, (slotSplit (physicalSectors x.F) e he).first]
  exact congrArg (fun a => (slotSplit (physicalSectors x.F) e he).pair a r)
    ((exists_oscillatorSlot x e he ho).choose_spec z u)

/-- Weyl covariance on the full original Fock space follows from covariance
on the active coordinates, with arbitrary spectator vectors. -/
theorem onFock_weyl (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (z w : Coord n × Coord n)
    (hU : ∀ u, U (weylCoord (1 / 2) z.1 z.2 u) =
      weylCoord (1 / 2) w.1 w.2 (U u)) (v : x.H.E) :
    onFock x e he ho U (x.F.D (finiteLabel e z) v) =
      x.F.D (finiteLabel e w) (onFock x e he ho U v) := by
  let V := onFock x e he ho U
  let J := slotSplit (physicalSectors x.F) e he
  have h : (unitaryOp V).comp (unitaryOp (x.F.D (finiteLabel e z))) =
      (unitaryOp (x.F.D (finiteLabel e w))).comp (unitaryOp V) := by
    apply onTotal (pairTotal J)
    rintro ⟨a, r⟩
    obtain ⟨u, rfl⟩ := (oscillatorSlot x e he ho).surjective a
    change V (x.F.D (finiteLabel e z) (J.pair (oscillatorSlot x e he ho u) r)) = _
    change _ = x.F.D (finiteLabel e w) (V (J.pair (oscillatorSlot x e he ho u) r))
    dsimp only [V, J]
    rw [displacement_pair x e he ho z u r, onFock_pair x e he ho U u r,
      displacement_pair x e he ho w (U u) r]
    exact (onFock_pair x e he ho U (weylCoord (1 / 2) z.1 z.2 u) r).trans
      (congrArg (fun a => (slotSplit (physicalSectors x.F) e he).pair (oscillatorSlot x e he ho a) r)
        (hU u))
  exact DFunLike.congr_fun h v

open Matrix
open scoped Matrix.Norms.L2Operator

private def remainderAdd (r s : RemainderAmplitude e) : RemainderAmplitude e :=
  ⟨⟨r.val.val + s.val.val, amplitude_add r.val.property s.val.property⟩, fun i => by
    rw [pair_add_right r.val.property s.val.property (he i), r.property, s.property, add_zero]⟩

private theorem displacement_remainder_pair (r s : RemainderAmplitude e)
    (u : (slotFock (physicalSectors x.F) e).E) :
    x.F.D r.val.val ((slotSplit (physicalSectors x.F) e he).pair u
      (remainderCoherent e (physicalSectors x.F) s)) =
      shiftCoeff r.val.val s.val.val • (slotSplit (physicalSectors x.F) e he).pair u
        (remainderCoherent e (physicalSectors x.F) (remainderAdd e he r s)) := by
  let S := physicalSectors x.F
  let J := slotSplit S e he
  have h : (unitaryOp (x.F.D r.val.val)).comp (pairWith J (remainderCoherent e S s)) =
      shiftCoeff r.val.val s.val.val • pairWith J (remainderCoherent e S (remainderAdd e he r s)) := by
    apply onTotal (slotCoherent_total S e)
    intro z
    change x.F.D r.val.val (J.pair (slotCoherent S e z) (remainderCoherent e S s)) =
      shiftCoeff r.val.val s.val.val • J.pair (slotCoherent S e z)
        (remainderCoherent e S (remainderAdd e he r s))
    rw [slotSplit_coherent, slotSplit_coherent, physicalWeyl_eq x.F r.val.property]
    change S.displacement r.val.val (S.expVec (portSum e z + s.val.val)) =
      shiftCoeff r.val.val s.val.val • S.expVec (portSum e z + (r.val.val + s.val.val))
    have hOrth : pairAmp r.val.val (portSum e z) = 0 := by
      rw [← pair_conj, orthogonal_portSum e he z r, map_zero]
    rw [S.ordinary r.val.property (amplitude_add (portSum_valid e he z) s.val.property)]
    have hc : shiftCoeff r.val.val (portSum e z + s.val.val) = shiftCoeff r.val.val s.val.val := by
      unfold shiftCoeff
      rw [pair_add_right (portSum_valid e he z) s.val.property r.val.property, hOrth, zero_add]
    rw [hc, add_left_comm]
  exact DFunLike.congr_fun h u

/-- Every displacement in the orthogonal complement commutes with the lift
on the entire original Fock space. -/
theorem onFock_spectator (U : Unitary (oscillatorSpace n) (oscillatorSpace n))
    (r : RemainderAmplitude e) (v : x.H.E) :
    onFock x e he ho U (x.F.D r.val.val v) =
      x.F.D r.val.val (onFock x e he ho U v) := by
  let S := physicalSectors x.F
  let J := slotSplit S e he
  let V := onFock x e he ho U
  let T := oscillatorSlot x e he ho
  let B := (T.symm.trans U).trans T
  have hLift (a : (slotFock S e).E) (b : (complementFock S e).E) :
      V (J.pair a b) = J.pair (B a) b := liftLeft_pair J B a b
  have ht := coherentPair_total J (slotCoherent_total S e) (remainderCoherent_total e S)
  have h : (unitaryOp V).comp (unitaryOp (x.F.D r.val.val)) =
      (unitaryOp (x.F.D r.val.val)).comp (unitaryOp V) := by
    apply onTotal ht
    rintro ⟨z, s⟩
    let a := slotCoherent S e z
    change V (x.F.D r.val.val (J.pair a (remainderCoherent e S s))) =
      x.F.D r.val.val (V (J.pair a (remainderCoherent e S s)))
    rw [displacement_remainder_pair x e he r s a, hLift a (remainderCoherent e S s),
      map_smul, hLift a (remainderCoherent e S (remainderAdd e he r s)),
      displacement_remainder_pair x e he r s (B a)]
  exact DFunLike.congr_fun h v

/-- Finite real one-body space, with physical position coordinates followed
by physical momentum coordinates. -/
abbrev Phase (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)

abbrev PhaseMatrix (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ

abbrev phaseMap (n : ℕ) := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n ⊕ Fin n)

/-- The finite lift reads the actual matrix block action on both quadratures. -/
def matrixLift (A B C : Matrix (Fin n) (Fin n) ℝ) (hA : IsUnit A) :
    Osc n ≃ₗᵢ[ℂ] Osc n :=
  TerminalOscillatorLift.lift (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    (matrixChange A hA) (matrixMap (C * A⁻¹)) (matrixMap (A⁻¹ * B))

set_option maxHeartbeats 650000 in
theorem matrixLift_weyl (A B C D : Matrix (Fin n) (Fin n) ℝ)
    (hA : IsUnit A) (hS : (fromBlocks A B C D)ᵀ * positionMomentumJ *
      fromBlocks A B C D = positionMomentumJ) (z : PhaseLabel n) (v : Osc n) :
    matrixLift A B C hA (oscillatorWeyl (oscillatorLabel z) v) =
    oscillatorWeyl (oscillatorLabel (fromBlocks A B C D *ᵥ z)) (matrixLift A B C hA v) := by
  obtain ⟨hK, hM, hFactor⟩ := TerminalSymplecticBlocks.factor A B C D hA hS
  let K := C * A⁻¹
  let M := A⁻¹ * B
  let q := (oscillatorLabel z).1
  let p := (oscillatorLabel z).2
  let A' := matrixChange A hA
  have hK' : (matrixMap K).adjoint = matrixMap K := by rw [matrixMap_adj, hK]
  have hM' : (matrixMap M).adjoint = matrixMap M := by rw [matrixMap_adj, hM]
  have hAction :
      (A' (q + matrixMap M p),
        A'.symm.toContinuousLinearMap.adjoint p + matrixMap K (A' (q + matrixMap M p))) =
      oscillatorLabel (fromBlocks A B C D *ᵥ z) := by
    change (A' (q + matrixMap M p),
      (matrixMap A⁻¹).adjoint p + matrixMap K (A' (q + matrixMap M p))) = _
    rw [matrixMap_adj, ← hFactor, ← mulVec_mulVec, ← mulVec_mulVec]
    simp only [lowerShearMatrix, fromBlocks_mulVec, Function.comp_def, Sum.elim_inl, Sum.elim_inr,
      one_mulVec, zero_mulVec, add_zero, zero_add]
    apply Prod.ext
    · rfl
    · change matrixMap (A⁻¹)ᵀ p + matrixMap K (A' (q + matrixMap M p)) = _
      rw [add_comm (matrixMap (A⁻¹)ᵀ p)]
      rfl
  have hh : (1 / 2 : ℝ) ≠ 0 := by norm_num
  let U : Osc n ≃ₗᵢ[ℂ] Osc n :=
    TerminalOscillatorLift.lift hh A' (matrixMap K) (matrixMap M)
  let w : Coord n × Coord n := (A' (q + matrixMap M p),
    A'.symm.toContinuousLinearMap.adjoint p + matrixMap K (A' (q + matrixMap M p)))
  change U (weylCoord (1 / 2) q p v) =
    oscillatorWeyl (oscillatorLabel (fromBlocks A B C D *ᵥ z)) (U v)
  calc
    _ = oscillatorWeyl w (U v) :=
      TerminalOscillatorLift.lift_weyl hh A' (matrixMap K) (matrixMap M) hK' hM' q p v
    _ = _ := congrArg (fun a : Coord n × Coord n => oscillatorWeyl a (U v)) hAction


private theorem quadraticPhase_zero (h : ℝ) (u : Osc n) :
    quadraticPhase h (0 : Coord n →L[ℝ] Coord n) u = u := by
  apply Lp.ext
  filter_upwards [modulation_apply (fun y : Coord n => ⟪(0 : Coord n →L[ℝ] Coord n) y,y⟫_ℝ /
    (2 * h)) (by fun_prop) u] with y hy
  simpa [quadraticPhase, cis] using hy

private theorem matrixLift_one (u : Osc n) (h : IsUnit (1 : Matrix (Fin n) (Fin n) ℝ)) :
    matrixLift 1 0 0 h u = u := by
  have h0 : matrixMap (0 : Matrix (Fin n) (Fin n) ℝ) = 0 := by
    exact (map_zero (Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)))
  have h1 : matrixChange (1 : Matrix (Fin n) (Fin n) ℝ) h = ContinuousLinearEquiv.refl ℝ (Coord n) := by
    ext y i
    exact congrFun (one_mulVec (fun j => y j)) i
  have hLinear (v : Osc n) :
      linearChange (ContinuousLinearEquiv.refl ℝ (Coord n)) v = v := by
    apply Lp.ext
    filter_upwards [linearChange_apply (ContinuousLinearEquiv.refl ℝ (Coord n)) v] with y hy
    have hId : ((ContinuousLinearEquiv.refl ℝ (Coord n)).toLinearEquiv :
        Coord n →ₗ[ℝ] Coord n) = LinearMap.id := rfl
    simpa [jacobian, hId] using hy
  have hSymm : (ContinuousLinearEquiv.refl ℝ (Coord n)).symm =
      ContinuousLinearEquiv.refl ℝ (Coord n) := rfl
  simp only [matrixLift, mul_zero, zero_mul, h0, h1, TerminalOscillatorLift.lift,
    TerminalOscillatorLift.upperShear, neg_zero, LinearIsometryEquiv.trans_apply,
    quadraticPhase_zero, hSymm, hLinear, LinearIsometryEquiv.symm_apply_apply]

private theorem onFock_one (v : x.H.E) :
    onFock x e he ho (LinearIsometryEquiv.refl ℂ _) v = v := by
  let J := slotSplit (physicalSectors x.F) e he
  have h : unitaryOp (onFock x e he ho (LinearIsometryEquiv.refl ℂ _)) = (1 : Op x.H) := by
    apply onTotal (pairTotal J)
    rintro ⟨a, r⟩
    obtain ⟨u, rfl⟩ := (oscillatorSlot x e he ho).surjective a
    exact onFock_pair x e he ho (LinearIsometryEquiv.refl ℂ _) u r
  exact DFunLike.congr_fun h v

private theorem matrix_symplectic_of_map (S : PhaseMatrix n)
    (h : (phaseMap n S).adjoint * phaseMap n positionMomentumJ * phaseMap n S =
      phaseMap n positionMomentumJ) : Sᵀ * positionMomentumJ * S = positionMomentumJ := by
  apply (phaseMap n).injective
  have hAdj : phaseMap n Sᵀ = (phaseMap n S).adjoint := by
    change phaseMap n Sᵀ = star (phaseMap n S)
    rw [← map_star]
    exact congrArg (phaseMap n) (conjTranspose_eq_transpose_of_trivial S).symm
  calc
    phaseMap n (Sᵀ * positionMomentumJ * S) =
      phaseMap n Sᵀ * phaseMap n positionMomentumJ * phaseMap n S := by simp only [map_mul]
    _ = _ := by rw [hAdj]; exact h

private theorem topLeft_norm (S : PhaseMatrix n) : ‖S.toBlocks₁₁‖ ≤ ‖S‖ := by
  rw [Matrix.cstar_norm_def, Matrix.cstar_norm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro v
  let y : Phase n := WithLp.toLp 2 (Sum.elim (fun i => v i) (fun _ => 0))
  have hy : ‖y‖ = ‖v‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, y,
      Sum.elim_inl, Sum.elim_inr, zero_pow (by decide : 2 ≠ 0), Finset.sum_const_zero, add_zero]
  let top := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin n)
  have hRow (i : Fin n) :
      (top S.toBlocks₁₁ v) i = (phaseMap n S y) (Sum.inl i) := by
    change (S.toBlocks₁₁ *ᵥ v) i = (S *ᵥ y) (Sum.inl i)
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, y, Matrix.toBlocks₁₁]
  calc
    ‖top S.toBlocks₁₁ v‖ ≤ ‖phaseMap n S y‖ := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      simp only [EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, hRow]
      exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    _ ≤ ‖phaseMap n S‖ * ‖v‖ := by
      rw [← hy]
      exact (phaseMap n S).le_opNorm _

theorem topLeft_unit_of_near {S : PhaseMatrix n} (h : ‖S - 1‖ < 1) :
    IsUnit S.toBlocks₁₁ := by
  have hb : (S - 1).toBlocks₁₁ = S.toBlocks₁₁ - 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have hn : ‖1 - S.toBlocks₁₁‖ < 1 := by
    rw [norm_sub_rev, ← hb]
    exact (topLeft_norm (S - 1)).trans_lt h
  simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hn

open TerminalSymplecticPath

/-- The finite classical transport comes from the differentiated corrected frame
and its prescribed quadratic coefficient. -/
structure ClassicalPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (J : (Phase n →L[ℝ] Phase n)ˣ)
    (J₀ : (E →L[ℝ] E)ˣ) (L V : ℝ → E →L[ℝ] Phase n) (b : ℝ≥0) where
  matrix : ℝ → PhaseMatrix n
  initial : matrix 0 = 1
  tangent : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    HasDerivAt (fun s => phaseMap n (matrix s))
      (transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t)) *
        phaseMap n (matrix t)) t
  symplectic : ∀ t ∈ Set.Icc (0 : ℝ) 1,
    (matrix t)ᵀ * positionMomentumJ * matrix t = positionMomentumJ
  move : ∀ t ∈ Set.Icc (0 : ℝ) 1, (phaseMap n (matrix t)).comp (L 0) = L t
  near : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖matrix t - 1‖ ≤ gronwallBound 0 b b t

/-- Retain the whole classical flow supplied by the corrected frame,
including its exact Hamiltonian derivative and its original skew form. -/
theorem exists_classicalPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : (Phase n →L[ℝ] Phase n)ˣ)
    (hJ : (↑J : Phase n →L[ℝ] Phase n) = phaseMap n positionMomentumJ)
    (J₀ : (E →L[ℝ] E)ˣ) (L V : ℝ → E →L[ℝ] Phase n) (b : ℝ≥0)
    (hF : ∀ t ∈ Set.Icc (0 : ℝ) 1, frameForm ↑J (L t) = J₀)
    (hV : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt L (V t) t)
    (hVc : ContinuousOn V (Set.Icc 0 1))
    (hB : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ‖transportGenerator J (L t) (V t) (frameLeftInverse ↑J J₀ (L t))‖ ≤ b) :
    Nonempty (ClassicalPath J J₀ L V b) := by
  have hSkew : (↑J : Phase n →L[ℝ] Phase n).adjoint = -↑J := by
    rw [hJ, ← show star (phaseMap n positionMomentumJ) =
      (phaseMap n positionMomentumJ).adjoint from rfl, ← map_star]
    rw [show star (positionMomentumJ : PhaseMatrix n) = positionMomentumJᵀ by
      exact conjTranspose_eq_transpose_of_trivial _,
      positionMomentumJ_transpose, map_neg]
  obtain ⟨U, h0, hU, hS, hMove, hNear⟩ := exists_frameTransport J hSkew J₀ L V b hF hV hVc hB
  let M (t : ℝ) := (phaseMap n).symm (U t)
  have hM (t : ℝ) : phaseMap n (M t) = U t := (phaseMap n).apply_symm_apply _
  refine ⟨⟨M, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (phaseMap n).injective ((hM 0).trans (h0.trans (map_one _).symm))
  · simpa only [hM] using hU
  · intro t ht
    exact matrix_symplectic_of_map (M t) (by simpa only [hM, ← hJ] using hS t ht)
  · simpa only [hM] using hMove
  · intro t ht
    rw [Matrix.cstar_norm_def, map_sub, map_one, hM]
    exact hNear t ht

section PathLift

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : (Phase n →L[ℝ] Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
  {L V : ℝ → E →L[ℝ] Phase n} {b : ℝ≥0}

private abbrev pathTime (t : ℝ) : Set.Icc (0 : ℝ) 1 := Set.projIcc 0 1 zero_le_one t

private theorem pathTopLeft (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) : IsUnit (P.matrix (pathTime t)).toBlocks₁₁ := by
  apply topLeft_unit_of_near
  calc
    _ ≤ gronwallBound 0 b b (pathTime t) := P.near _ (pathTime t).property
    _ ≤ gronwallBound 0 b b 1 :=
      gronwallBound_mono (le_refl 0) (NNReal.coe_nonneg b) (NNReal.coe_nonneg b) (pathTime t).property.2
    _ < 1 := hNear

/-- The ordered upper shear, coordinate change and lower shear of the
actual classical path, acting on the original Fock space. -/
def pathLift (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) : Unitary x.H x.H :=
  let S := P.matrix (pathTime t)
  onFock x e he ho (matrixLift S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ (pathTopLeft P hNear t))

private theorem matrixLift_blocks_one (S : PhaseMatrix n) (hA : IsUnit S.toBlocks₁₁)
    (hS : S = 1) :
    matrixLift S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ hA = LinearIsometryEquiv.refl ℂ _ := by
  subst S
  have h11 : (1 : PhaseMatrix n).toBlocks₁₁ = 1 := by
    ext i j
    simp [Matrix.toBlocks₁₁, Matrix.one_apply]
  have h12 : (1 : PhaseMatrix n).toBlocks₁₂ = 0 := by
    ext i j
    simp [Matrix.toBlocks₁₂]
  have h21 : (1 : PhaseMatrix n).toBlocks₂₁ = 0 := by
    ext i j
    simp [Matrix.toBlocks₂₁]
  have aux (A B C : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit A)
      (ha : A = 1) (hb : B = 0) (hc : C = 0) :
      matrixLift A B C h = LinearIsometryEquiv.refl ℂ _ := by
    subst A B C
    exact LinearIsometryEquiv.ext (fun u => matrixLift_one u h)
  exact aux _ _ _ hA h11 h12 h21

theorem pathLift_initial (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1) :
    pathLift x e he ho P hNear 0 = LinearIsometryEquiv.refl ℂ _ := by
  have h0 : P.matrix (pathTime 0) = 1 := by
    rw [show ((pathTime 0 : Set.Icc (0 : ℝ) 1) : ℝ) = 0 from
      congrArg Subtype.val (Set.projIcc_of_mem zero_le_one (Set.left_mem_Icc.mpr zero_le_one)),
      P.initial]
  let S := P.matrix (pathTime 0)
  let W : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
    matrixLift S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ (pathTopLeft P hNear 0)
  have hW : W = LinearIsometryEquiv.refl ℂ _ := matrixLift_blocks_one S _ h0
  exact (congrArg (onFock x e he ho) hW).trans (LinearIsometryEquiv.ext (onFock_one x e he ho))

theorem pathLift_weyl (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : PhaseLabel n) (v : x.H.E) :
    pathLift x e he ho P hNear t (x.F.D (finiteLabel e (oscillatorLabel z)) v) =
      x.F.D (finiteLabel e (oscillatorLabel (P.matrix t *ᵥ z))) (pathLift x e he ho P hNear t v) := by
  let S := P.matrix (pathTime t)
  have hSt : S = P.matrix t := congrArg (fun s : Set.Icc (0 : ℝ) 1 => P.matrix s) (Set.projIcc_of_mem zero_le_one ht)
  have hS := P.symplectic (pathTime t) (pathTime t).property
  have hBlocks := fromBlocks_toBlocks S
  have hS' : (fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂)ᵀ *
      positionMomentumJ * fromBlocks S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ S.toBlocks₂₂ =
      positionMomentumJ := by simpa only [hBlocks] using hS
  let W : Unitary (oscillatorSpace n) (oscillatorSpace n) :=
    matrixLift S.toBlocks₁₁ S.toBlocks₁₂ S.toBlocks₂₁ (pathTopLeft P hNear t)
  refine onFock_weyl x e he ho W (oscillatorLabel z)
    (oscillatorLabel (P.matrix t *ᵥ z)) (fun u => ?_) v
  exact (matrixLift_weyl _ _ _ _ (pathTopLeft P hNear t) hS' z u).trans
    (congrArg (fun R => oscillatorWeyl (oscillatorLabel (R *ᵥ z)) (W u))
      (hBlocks.trans hSt))

/-- The endpoint Weyl labels are the corrected compact frame, as given
by the one-body flow equation. -/
theorem pathLift_frame (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : E) (v : x.H.E) :
    pathLift x e he ho P hNear t
        (x.F.D (finiteLabel e (oscillatorLabel ((L 0 a).ofLp))) v) =
      x.F.D (finiteLabel e (oscillatorLabel ((L t a).ofLp))) (pathLift x e he ho P hNear t v) := by
  have hMove : P.matrix t *ᵥ (L 0 a).ofLp = (L t a).ofLp := by
    rw [← Matrix.ofLp_toEuclideanCLM]
    exact congrArg WithLp.ofLp (DFunLike.congr_fun (P.move t ht) a)
  rw [pathLift_weyl x e he ho P hNear t ht, hMove]

/-- Read the physical labels represented by the initial and corrected
finite frame in the realization's own Planck convention. -/
theorem pathLift_physical (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (a : E) (z w : Label)
    (hz : ampLp (amplitude c.hbar z) = ampLp (finiteLabel e (oscillatorLabel ((L 0 a).ofLp))))
    (hw : ampLp (amplitude c.hbar w) = ampLp (finiteLabel e (oscillatorLabel ((L t a).ofLp))))
    (v : x.H.E) :
    pathLift x e he ho P hNear t (x.F.D (amplitude c.hbar z) v) =
      x.F.D (amplitude c.hbar w) (pathLift x e he ho P hNear t v) := by
  rw [physicalWeyl_congr x.F (amplitude_valid c.quantum z) (finiteLabel_valid e he _) hz,
    physicalWeyl_congr x.F (amplitude_valid c.quantum w) (finiteLabel_valid e he _) hw]
  exact pathLift_frame x e he ho P hNear t ht a v

theorem pathLift_spectator (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)
    (t : ℝ) (r : RemainderAmplitude e) (v : x.H.E) :
    pathLift x e he ho P hNear t (x.F.D r.val.val v) =
      x.F.D r.val.val (pathLift x e he ho P hNear t v) :=
  onFock_spectator x e he ho _ r v

end PathLift

/-- A sharp cutoff of the original physical number observable. -/
def numberCut (x : Realized c) (m : ℕ) : Op x.H :=
  x.F.number.P (Set.Iic (m : ℝ))

theorem numberCut_tendsto (x : Realized c) (v : x.H.E) :
    Tendsto (fun m : ℕ => numberCut x m v) atTop (𝓝 v) :=
  spectrum_Iic_tendsto x.F.number v

private theorem numberCut_sector (x : Realized c) (m k : ℕ) (v : x.H.E) :
    x.F.number.P {(k : ℝ)} (numberCut x m v) =
      if k ≤ m then x.F.number.P {(k : ℝ)} v else 0 := by
  change (x.F.number.P {(k : ℝ)} * x.F.number.P (Set.Iic (m : ℝ))) v = _
  rw [← x.F.number.inter _ _ (measurableSet_singleton _) measurableSet_Iic]
  by_cases hk : k ≤ m
  · have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hInter : ({(k : ℝ)} : Set ℝ) ∩ Set.Iic (m : ℝ) = {(k : ℝ)} :=
      Set.inter_eq_left.mpr (Set.singleton_subset_iff.mpr hk')
    rw [ite_eq_left hk, hInter]
  · have hk' : ¬ (k : ℝ) ≤ m := by exact_mod_cast hk
    have hempty : ({(k : ℝ)} : Set ℝ) ∩ Set.Iic (m : ℝ) = ∅ :=
      Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_singleton_left.mpr hk')
    have hPempty : x.F.number.P ∅ = 0 := by
      rw [← boundedInd x.F.number MeasurableSet.empty, indEmpty]
      exact norm_eq_zero.mp (le_antisymm
        (boundedNorm x.F.number (bbConst 0) le_rfl (fun _ => by simp)) (norm_nonneg _))
    rw [ite_eq_right hk, hempty, hPempty, _root_.zero_apply]

/-- The sharp finite-number approximants stay on the original number graph
with no increase of its norm. -/
theorem numberCut_graph (x : Realized c) (m : ℕ) {v : x.H.E} {K : ℝ}
    (hv : numberGraph x v K) :
    ∃ K' ≤ K, numberGraph x (numberCut x m v) K' := by
  let f (k : ℕ) := (1 + (k : ℝ)) ^ 3 * ‖x.F.number.P {(k : ℝ)} v‖ ^ 2
  let w := ∑ k ∈ Finset.range (m + 1), f k
  let f' (k : ℕ) := (1 + (k : ℝ)) ^ 3 * ‖x.F.number.P {(k : ℝ)} (numberCut x m v)‖ ^ 2
  have hNonneg (k : ℕ) : 0 ≤ f k := by dsimp [f]; positivity
  have hw : 0 ≤ w := Finset.sum_nonneg fun k _ => hNonneg k
  have hle : w ≤ K ^ 2 := by
    rw [← hv.2.tsum_eq]
    exact hv.2.summable.sum_le_tsum _ (fun k _ => hNonneg k)
  have hzero (k : ℕ) (hk : k ∉ Finset.range (m + 1)) : f' k = 0 := by
    have hkm : ¬ k ≤ m := by simpa [Finset.mem_range, Nat.lt_succ_iff] using hk
    simp [f', numberCut_sector, hkm]
  have hEq : (∑' k, f' k) = w := by
    rw [tsum_eq_sum hzero]
    apply Finset.sum_congr rfl
    intro k hk
    have hkm := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp [f', f, numberCut_sector, hkm]
  refine ⟨Real.sqrt w, (Real.sqrt_le_iff.mpr ⟨hv.1, hle⟩), Real.sqrt_nonneg _, ?_⟩
  rw [Real.sq_sqrt hw, ← hEq]
  exact (summable_of_ne_finset_zero hzero).hasSum

section Comparison

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {J : (Phase n →L[ℝ] Phase n)ˣ} {J₀ : (E →L[ℝ] E)ˣ}
  {L V : ℝ → E →L[ℝ] Phase n} {b : ℝ≥0}
  (P : ClassicalPath J J₀ L V b) (hNear : gronwallBound 0 b b 1 < 1)

/-- The remaining analytic input is strong differentiability of the
adjoint of the prescribed three-factor lift on sharp finite-number
vectors, with a uniform derivative budget from the original number graph.
The norm is measured on the fixed input, before any transport. -/
def AdjointGeneratorBound (δ : ℝ) : Prop :=
  ∀ (m : ℕ) (v : x.H.E) (K : ℝ), numberGraph x (numberCut x m v) K →
    ∃ D : ℝ → x.H.E,
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt (fun s => (pathLift x e he ho P hNear s).symm (numberCut x m v))
          (D t) (Set.Icc 0 1) t) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) 1, ‖D t‖ ≤ δ * K

/-- The graph estimate on the fixed input follows from the adjoint
derivative bound on sharp cutoffs and their strong convergence. -/
theorem graph_comparison {δ : ℝ} (hδ : 0 ≤ δ)
    (hGen : AdjointGeneratorBound x e he ho P hNear δ)
    (v : x.H.E) (K : ℝ) (hv : numberGraph x v K) :
    ‖pathLift x e he ho P hNear 1 v - v‖ ≤ δ * K ∧
      ‖(pathLift x e he ho P hNear 1).symm v - v‖ ≤ δ * K := by
  let U := pathLift x e he ho P hNear 1
  have hcut (m : ℕ) : ‖U.symm (numberCut x m v) - numberCut x m v‖ ≤ δ * K := by
    obtain ⟨K', hK', hGraph⟩ := numberCut_graph x m hv
    obtain ⟨D, hD, hNorm⟩ := hGen m v K' hGraph
    have h := norm_image_sub_le_of_norm_deriv_le_segment_01' hD hNorm
    rw [pathLift_initial x e he ho P hNear] at h
    exact h.trans (mul_le_mul_of_nonneg_left hK' hδ)
  have hLim := numberCut_tendsto x v
  have hAdj : ‖U.symm v - v‖ ≤ δ * K :=
    le_of_tendsto' (((U.symm.continuous.tendsto _).comp hLim).sub hLim).norm hcut
  exact ⟨(TerminalCompactControl.symm_sub_norm U v).symm.le.trans hAdj, hAdj⟩

/-- The two marked phases remain in their prescribed order after the
ordinary symplectic transport. -/
def control {δ ε : ℝ} (hδ : 0 ≤ δ)
    (hGen : AdjointGeneratorBound x e he ho P hNear δ)
    (U Q : Unitary x.H x.H)
    (hPhase : ∀ v K, numberGraph x v K → ‖U v - Q v‖ ≤ ε * K) :
    Control x (δ + ε) :=
  TerminalCompactControl.control (pathLift x e he ho P hNear 1) U Q
    (fun v K hv => (graph_comparison x e he ho P hNear hδ hGen v K hv).1) hPhase

end Comparison

end QG.Scalar.Evaporation.TerminalQuadraticGraph
