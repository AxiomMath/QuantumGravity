import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingRigidMotion

/-! The corrected one-particle columns supply a pair of orthonormal
amplitude banks on the original Lebesgue momentum space. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Binding.PressureFillingPairAmplitude

open PressureFillingPairedPolar (pairHilbert side side_apply finiteMate finiteMate_involutive
  pairMate pairMate_side)
open PressureFillingOneParticle (screened embed embed_wave embed_other physicalAmp physicalAmp_valid
  physicalAmp_pair)
open PressureFillingPhysicalMotion (screenedMate embed_mate)
open PressureFillingWeylHilbert (ComponentSpace)
open private oneShell_preserving from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOneParticle
open private physicalAmp_mate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion
open private coordinateMate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPairedPolar

variable {H : Hilbert} [FiniteDimensional ℂ H.E]

/-- The two banks use the same coordinate set and a disjoint copy for the mate. -/
abbrev BankIndex (H : Hilbert) := Fin (Module.finrank ℂ H.E) ⊕ Fin (Module.finrank ℂ H.E)

/-- The canonical coordinate column of the pair in the indicated bank. -/
def bankVec (H : Hilbert) [FiniteDimensional ℂ H.E] (i : BankIndex H) : (pairHilbert H).E :=
  i.elim (fun j => side H false (stdOrthonormalBasis ℂ H.E j))
    (fun j => side H true (stdOrthonormalBasis ℂ H.E j))

theorem bankVec_inner (i j : BankIndex H) :
    ⟪bankVec H i, bankVec H j⟫_ℂ = if i = j then 1 else 0 := by
  have hb := orthonormal_iff_ite.mp (stdOrthonormalBasis ℂ H.E).orthonormal
  cases i <;> cases j <;> simp [bankVec, PiLp.inner_apply, hb]

set_option maxHeartbeats 600000 in
/-- Coordinate synthesis for the two banks, preserving the Hilbert norm. -/
def bankCoordinates (H : Hilbert) [FiniteDimensional ℂ H.E] :
    EuclideanSpace ℂ (BankIndex H) →ₗᵢ[ℂ] (pairHilbert H).E := by
  let b := EuclideanSpace.basisFun (BankIndex H) ℂ
  let L : EuclideanSpace ℂ (BankIndex H) →ₗ[ℂ] (pairHilbert H).E :=
    b.toBasis.constr ℂ (bankVec H)
  have hL (i : BankIndex H) : L (b i) = bankVec H i := Module.Basis.constr_basis _ _ _ _
  refine L.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (orthonormal_iff_ite.mpr ?_)
  intro i j
  change ⟪L (b i), L (b j)⟫_ℂ = _
  rw [hL, hL, bankVec_inner]

theorem bankCoordinates_basis (i : BankIndex H) :
    bankCoordinates H (EuclideanSpace.basisFun (BankIndex H) ℂ i) = bankVec H i :=
  Module.Basis.constr_basis _ _ _ _

private theorem finiteMate_basis (i : Fin (Module.finrank ℂ H.E)) :
    finiteMate H (stdOrthonormalBasis ℂ H.E i) = stdOrthonormalBasis ℂ H.E i := by
  let B := stdOrthonormalBasis ℂ H.E
  apply B.repr.injective
  change B.repr (B.repr.symm (coordinateMate _ (B.repr (B i)))) = B.repr (B i)
  rw [B.repr.apply_symm_apply, B.repr_self]
  apply PiLp.ext
  intro j
  change conj ((EuclideanSpace.single i (1 : ℂ)) j) = (EuclideanSpace.single i (1 : ℂ)) j
  by_cases h : j = i <;> simp [EuclideanSpace.single, PiLp.single_apply, h]

theorem pairMate_bankVec (i : Fin (Module.finrank ℂ H.E)) :
    pairMate (finiteMate H) (finiteMate_involutive H) (bankVec H (Sum.inl i)) =
      bankVec H (Sum.inr i) := by
  change pairMate (finiteMate H) (finiteMate_involutive H)
    (side H false (stdOrthonormalBasis ℂ H.E i)) = _
  rw [pairMate_side, finiteMate_basis]
  rfl

omit [FiniteDimensional ℂ H.E] in
/-- A Fock isometry whose range lies in the screened chart has a linear
isometric lift to that same chart. -/
theorem screened_lift {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (W : Iso (pairHilbert H) x.H) (hW : ∀ u, W u ∈ Set.range (embed x ha)) :
    ∃ S : (pairHilbert H).E →ₗᵢ[ℂ] screened, ∀ u, embed x ha (S u) = W u := by
  choose v hv using hW
  have hadd (u w : (pairHilbert H).E) : v (u + w) = v u + v w := by
    apply (embed x ha).injective
    rw [map_add, hv, hv, hv, W.map_add]
  have hsmul (z : ℂ) (u : (pairHilbert H).E) : v (z • u) = z • v u := by
    apply (embed x ha).injective
    rw [(embed x ha).map_smul, hv, hv, W.map_smul]
  have hnorm (u : (pairHilbert H).E) : ‖v u‖ = ‖u‖ := by
    calc
      _ = ‖embed x ha (v u)‖ := ((embed x ha).norm_map (v u)).symm
      _ = ‖W u‖ := congrArg norm (hv u)
      _ = _ := W.norm_map u
  let S : (pairHilbert H).E →ₗᵢ[ℂ] screened :=
    { toFun := v, map_add' := hadd, map_smul' := hsmul, norm_map' := hnorm }
  exact ⟨S, hv⟩

/-- The amplitude of the corresponding coefficient basis vector, in the
original physical momentum variable. -/
def bankAmplitude (a : ℝ) (S : (pairHilbert H).E →ₗᵢ[ℂ] screened) (i : BankIndex H) : Amp :=
  physicalAmp a (S (bankVec H i))

theorem bankAmplitude_valid {a : ℝ} (ha : 0 < a)
    (S : (pairHilbert H).E →ₗᵢ[ℂ] screened) (i : BankIndex H) :
    Amplitude (bankAmplitude a S i) := physicalAmp_valid ha _

theorem bankAmplitude_pair {a : ℝ} (ha : 0 < a)
    (S : (pairHilbert H).E →ₗᵢ[ℂ] screened) (i j : BankIndex H) :
    pairAmp (bankAmplitude a S i) (bankAmplitude a S j) = if i = j then 1 else 0 := by
  rw [bankAmplitude, bankAmplitude, physicalAmp_pair ha, ← Submodule.coe_inner,
    S.inner_map_map, bankVec_inner]

theorem bankAmplitude_mate {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (W : Iso (pairHilbert H) x.H) (S : (pairHilbert H).E →ₗᵢ[ℂ] screened)
    (hS : ∀ u, embed x ha (S u) = W u)
    (hMate : ∀ u, W (pairMate (finiteMate H) (finiteMate_involutive H) u) =
      x.θ.boundary.symmetry.mate (W u)) (i : Fin (Module.finrank ℂ H.E)) :
    bankAmplitude a S (Sum.inr i) =ᵐ[volume] realMate (bankAmplitude a S (Sum.inl i)) := by
  have h : S (bankVec H (Sum.inr i)) = screenedMate (S (bankVec H (Sum.inl i))) := by
    apply (embed x ha).injective
    rw [embed_mate, hS, hS, ← hMate, pairMate_bankVec]
  simpa only [bankAmplitude, h] using physicalAmp_mate ha (S (bankVec H (Sum.inl i)))

/-- The occupation constructor sees the amplitude in degree one and no
other sector. -/
theorem bankAmplitude_wave {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (W : Iso (pairHilbert H) x.H) (S : (pairHilbert H).E →ₗᵢ[ℂ] screened)
    (hS : ∀ u, embed x ha (S u) = W u) (i : BankIndex H) :
    (x.F.wave 1 (W (bankVec H i)) =ᵐ[volume] productSector (fun _ : Fin 1 => bankAmplitude a S i)) ∧
      ∀ n, n ≠ 1 → x.F.wave n (W (bankVec H i)) =ᵐ[volume] 0 := by
  rw [← hS]
  refine ⟨?_, fun _ hn => embed_other x ha _ hn⟩
  filter_upwards [embed_wave x ha (S (bankVec H i))] with k hk
  funext σ
  rw [hk]
  simp only [bankAmplitude, productSector, Fin.prod_univ_one]

/-- Exact frequency support of the amplitude follows from the support of
its original Fock column. -/
theorem bankAmplitude_band {c : Constants} (x : Realized c) {a : ℝ} (ha : 0 < a)
    (W : Iso (pairHilbert H) x.H) (S : (pairHilbert H).E →ₗᵢ[ℂ] screened)
    (hS : ∀ u, embed x ha (S u) = W u) (i : BankIndex H) (lo hi : ℝ)
    (hBand : QG.Canonical.BodyPlacement.Supported x (W (bankVec H i))
      (fun n k _ => n = 1 ∧ ∀ j, BH.frequency c (k j) ∈ Set.Ioo lo hi)) :
    ∀ᵐ k ∂volume, BH.frequency c k ∉ Set.Ioo lo hi → bankAmplitude a S i k = 0 := by
  have hWave := (bankAmplitude_wave x ha W S hS i).1
  filter_upwards [oneShell_preserving.quasiMeasurePreserving.ae hWave,
    oneShell_preserving.quasiMeasurePreserving.ae (hBand 1)] with k hk hh
  intro hOutside
  funext j
  specialize hh (fun _ => j)
  by_contra hNZ
  have hNonzero : x.F.wave 1 (W (bankVec H i)) (fun _ => k) (fun _ => j) ≠ 0 := by
    rw [hk]
    simpa only [productSector, Fin.prod_univ_one, Pi.zero_apply] using hNZ
  exact hOutside ((hh hNonzero).2 0)

end QG.Scalar.Binding.PressureFillingPairAmplitude
