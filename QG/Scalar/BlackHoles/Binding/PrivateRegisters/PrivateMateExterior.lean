import QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDilationRead
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion
import QG.Scalar.BlackHoles.Binding.PrivateRegisters.RowMate

/-! The physical mate acts on the fixed-degree position read by conjugation. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson
open scoped Classical ComplexConjugate

namespace QG.Scalar.Binding.PrivateMateExterior

open PressureFillingOccupationLocalization (PositionSector read test exterior exterior_ae_eq)
open PressureFillingClosedTensorRead (physicalAmp_surjective_ae)
open PressureFillingOneParticle (screened physicalAmp)
open PressureFillingPhysicalMotion (screenedMate)
open PressureFillingGateCovariance (componentRealMate_apply)
open PressureFillingWeylHilbert (ComponentSpace)
open private sectorRep from QG.Boson.Completion
open private ambient_eq from QG.Scalar.BlackHoles.Records.Release.PacketOccupationComparison
open private positionAmp orderedWave from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOccupationLocalization
open private orderedWave_rep from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingClosedTensorRead
open private physicalAmp_mate from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingPhysicalMotion
open private positionConjugation_ae from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingWeylConjugateMotion
open private read_exponential from QG.Scalar.BlackHoles.Binding.PrivateRegisters.PrivateDilationRead

private def fibreConjugation (n : ℕ) :
    EuclideanSpace ℂ (Spins n) →ₛₗᵢ[starRingEnd ℂ] EuclideanSpace ℂ (Spins n) where
  toFun u := WithLp.toLp 2 fun σ => conj (u σ)
  map_add' u v := by
    apply PiLp.ext
    intro σ
    exact map_add (starRingEnd ℂ) (u σ) (v σ)
  map_smul' z u := by
    apply PiLp.ext
    intro σ
    exact map_mul (starRingEnd ℂ) z (u σ)
  norm_map' u := by
    rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
    congr 1
    apply Finset.sum_congr rfl
    intro σ _
    change ‖conj (u σ)‖ ^ 2 = ‖u σ‖ ^ 2
    rw [Complex.norm_conj]

private def sectorConjugation (n : ℕ) : PositionSector n →SL[starRingEnd ℂ] PositionSector n :=
  (fibreConjugation n).toContinuousLinearMap.compLpL 2 volume

private theorem sectorConjugation_ae (n : ℕ) (u : PositionSector n) :
    ∀ᵐ k ∂volume, ∀ σ, sectorRep (sectorConjugation n u) k σ = conj (sectorRep u k σ) := by
  filter_upwards [(fibreConjugation n).toContinuousLinearMap.coeFn_compLpL u] with k hk
  exact fun σ => congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) hk

private theorem sectorConjugation_norm (n : ℕ) (u : PositionSector n) :
    ‖sectorConjugation n u‖ = ‖u‖ := by
  have h : ∀ᵐ k ∂volume, ‖sectorConjugation n u k‖ = ‖u k‖ := by
    filter_upwards [(fibreConjugation n).toContinuousLinearMap.coeFn_compLpL u] with k hk
    change sectorConjugation n u k = fibreConjugation n (u k) at hk
    rw [hk, (fibreConjugation n).norm_map]
  exact le_antisymm (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.le))
    (Lp.norm_le_norm_of_ae_le (h.mono fun _ hk => hk.ge))

private theorem exterior_conjugation (r : ℝ) (n : ℕ) (u : PositionSector n) :
    exterior r n (sectorConjugation n u) = sectorConjugation n (exterior r n u) := by
  apply ambient_eq
  filter_upwards [exterior_ae_eq r n (sectorConjugation n u), exterior_ae_eq r n u,
    sectorConjugation_ae n u, sectorConjugation_ae n (exterior r n u)] with k h₁ h₂ h₃ h₄
  funext σ
  have h₁' := congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) h₁
  have h₂' := congrArg (fun f : EuclideanSpace ℂ (Spins n) => f σ) h₂
  rw [h₄ σ]
  rw [show sectorRep (exterior r n (sectorConjugation n u)) k σ = _ from h₁',
    show sectorRep (exterior r n u) k σ = _ from h₂']
  by_cases hk : k ∈ {k : Shell n | ∃ j, r ≤ ‖k j‖}
  · simp only [indicator_of_mem hk]
    exact h₃ σ
  · simp [hk]

private theorem positionAmp_screenedMate (u : screened) :
    ∀ᵐ k ∂volume, ∀ i, positionAmp (screenedMate u) k i = conj (positionAmp u k i) := by
  apply ae_all_iff.mpr
  intro i
  change (fun k => (PressureFillingGateCovariance.componentRealMate
    (u : ComponentSpace Component) i) k) =ᵐ[volume]
      fun k => conj (positionAmp u k i)
  rw [componentRealMate_apply]
  exact positionConjugation_ae ((u : ComponentSpace Component) i)

private def positionWord (n : ℕ) (u : screened) : PositionSector n :=
  orderedWave (fun _ : Fin n => positionAmp (u : ComponentSpace Component))
    (fun _ i => Lp.memLp ((u : ComponentSpace Component) i))

private theorem positionWord_mate (n : ℕ) (u : screened) :
    positionWord n (screenedMate u) = sectorConjugation n (positionWord n u) := by
  have hRep (w : screened) :
      sectorRep (positionWord n w) =ᵐ[volume] productSector (fun _ : Fin n => positionAmp w) :=
    orderedWave_rep _ (fun _ i => Lp.memLp ((w : ComponentSpace Component) i))
  have hLeg : ∀ᵐ k : Shell n ∂volume, ∀ j, ∀ i,
      positionAmp (screenedMate u) (k j) i = conj (positionAmp u (k j) i) :=
    ae_all_iff.mpr fun j =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) j).ae
        (positionAmp_screenedMate u)
  apply ambient_eq
  filter_upwards [hRep (screenedMate u), hRep u, sectorConjugation_ae n (positionWord n u), hLeg]
    with k hMate hOrig hConj hk
  funext σ
  rw [hConj σ, congrFun hMate σ, congrFun hOrig σ]
  change (∏ j, positionAmp (screenedMate u) (k j) (σ j)) =
    conj (∏ j, positionAmp u (k j) (σ j))
  rw [map_prod]
  exact Finset.prod_congr rfl fun j _ => hk j (σ j)

private theorem read_mate {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (n : ℕ) (v : x.H.E) :
    read x hℓ n (x.θ.boundary.symmetry.mate v) = sectorConjugation n (read x hℓ n v) := by
  let T := x.θ.boundary.symmetry
  have h : (read x hℓ n).comp (RowMate.mateOp T) = (sectorConjugation n).comp (read x hℓ n) := by
    apply ContinuousLinearMap.ext_on x.F.total
    rintro _ ⟨f, hf, rfl⟩
    change read x hℓ n (T.mate (x.F.expVec f)) = sectorConjugation n (read x hℓ n (x.F.expVec f))
    obtain ⟨u, hu⟩ := physicalAmp_surjective_ae hℓ hf
    have hMate : physicalAmp ℓ (screenedMate u) =ᵐ[volume] realMate f := by
      refine (physicalAmp_mate hℓ u).trans ?_
      filter_upwards [(Measure.measurePreserving_neg (volume : Measure Space3)).quasiMeasurePreserving.ae hu]
        with k hk
      change physicalAmp ℓ u (-k) = f (-k) at hk
      funext i
      simp only [realMate, hk]
    rw [T.onMate f hf, read_exponential x hℓ (mate_valid hf) (screenedMate u) hMate n,
      read_exponential x hℓ hf u hu n, map_smulₛₗ, map_inv₀, Complex.conj_ofReal]
    exact congrArg ((Real.sqrt n.factorial : ℂ)⁻¹ • ·) (positionWord_mate n u)
  exact DFunLike.congr_fun h v

/-- The actual scalar mate preserves every fixed-degree physical exterior norm. -/
theorem test_mate_norm {c : Constants} (x : Realized c) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (r : ℝ) (n : ℕ) (v : x.H.E) :
    ‖test x hℓ r n (x.θ.boundary.symmetry.mate v)‖ = ‖test x hℓ r n v‖ := by
  change ‖exterior r n (read x hℓ n (x.θ.boundary.symmetry.mate v))‖ =
    ‖exterior r n (read x hℓ n v)‖
  rw [read_mate, exterior_conjugation, sectorConjugation_norm]


end QG.Scalar.Binding.PrivateMateExterior
