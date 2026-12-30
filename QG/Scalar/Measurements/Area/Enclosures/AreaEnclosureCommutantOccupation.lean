import QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
import Mathlib.Analysis.InnerProductSpace.ProdL2

/-! Every pure coherent occupation pair belongs to the actual commutant
vacuum Tomita graph. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.Boson QG.Recognition
open scoped ClosedSubmodule ComplexConjugate InnerProductSpace NNReal Topology

namespace QG.Scalar.Laboratory.Enlargement

set_option maxHeartbeats 1000000

open private screenExpOccupation_scale from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureCommutantCoherent
open private screenAmp screenAmp_valid from QG.Scalar.Measurements.Area.Enclosures.AreaEnclosureFock

variable {K : Hilbert} {hbar : ℝ}

private abbrev Pair (K : Hilbert) := WithLp 2 (K.E × K.E)

private def pairMap (F : Fock K hbar) : Op K →ₗ[ℝ] Pair K where
  toFun T := WithLp.toLp 2 (T F.o,T.adjoint F.o)
  map_add' T U := by
    change WithLp.toLp 2 ((T + U) F.o,(star (T + U)) F.o) =
      WithLp.toLp 2 ((T + U) F.o,(star T + star U) F.o)
    rw [star_add]
  map_smul' r T := by
    change WithLp.toLp 2 (((r : ℂ) • T) F.o,(star ((r : ℂ) • T)) F.o) =
      WithLp.toLp 2 (((r : ℂ) • T) F.o,((r : ℂ) • star T) F.o)
    simp [star_smul]

private def realCommutant (M : Algebra K) : Submodule ℝ (Op K) where
  carrier := commutant M
  zero_mem' := fun _ _ => Commute.zero_left _
  add_mem' hT hU := fun V hV => (hT V hV).add_left (hU V hV)
  smul_mem' := by
    intro r T hT V hV
    change ((r : ℂ) • T) * V = V * ((r : ℂ) • T)
    rw [smul_mul_assoc, mul_smul_comm, (hT V hV).eq]

private def pairedClosure (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) :
    Submodule ℝ (Pair K) :=
  (Submodule.map (pairMap F) (realCommutant (generated (screenWeylGenerators F S.toSubmodule)))).topologicalClosure

private theorem pairedClosure_mem_iff (F : Fock K hbar) (S : ClosedSubmodule ℝ dialScreen) (p : Pair K) :
    p ∈ pairedClosure F S ↔ p.ofLp ∈ commutantVacuumGraph F S := by
  let M := Submodule.map (pairMap F) (realCommutant (generated (screenWeylGenerators F S.toSubmodule)))
  let U := (WithLp.prodContinuousLinearEquiv 2 ℝ K.E K.E).toHomeomorph
  have h : U '' (M : Set (Pair K)) =
      (fun T : Op K => (T F.o,T.adjoint F.o)) '' commutant (generated (screenWeylGenerators F S.toSubmodule)) := by
    ext v
    constructor
    · rintro ⟨_,⟨T,hT,rfl⟩,rfl⟩
      exact ⟨T,hT,rfl⟩
    · rintro ⟨T,hT,rfl⟩
      exact ⟨pairMap F T,⟨T,hT,rfl⟩,rfl⟩
  change p ∈ closure (M : Set (Pair K)) ↔ U p ∈ closure _
  rw [← h, ← U.image_closure, U.injective.mem_set_image]

private theorem expOccupation_pair (F : Fock K hbar) (n : ℕ) (v : K.E) (a : dialScreen) :
    ⟪v,screenExpOccupation F n a⟫_ℂ =
      sectorInner (F.wave n v) (exponentialSector (screenAmp a) n) := by
  rw [← (F.inner v (screenExpOccupation F n a)).tsum_eq, tsum_eq_single n]
  · exact sectorInner_congr EventuallyEq.rfl (by simpa using screenExpOccupation_wave F n n a)
  · intro m hm
    rw [sectorInner_congr EventuallyEq.rfl (by simpa [hm] using screenExpOccupation_wave F n m a)]
    simp [sectorInner]

private theorem expOccupation_hasSum (F : Fock K hbar) (v : K.E) (a : dialScreen) (z : ℂ) :
    HasSum (fun n => z ^ n * ⟪v,screenExpOccupation F n a⟫_ℂ) ⟪v,screenExp F (z • a)⟫_ℂ := by
  refine (F.inner v (screenExp F (z • a))).congr_fun fun n => ?_
  change _ = sectorInner (F.wave n v) (F.wave n (F.expVec (screenAmp (z • a))))
  rw [sectorInner_congr EventuallyEq.rfl (F.exponential (screenAmp (z • a)) (screenAmp_valid _) n),
    ← expOccupation_pair F n v (z • a), screenExpOccupation_scale, inner_smul_right]

private theorem real_power_coeff_zero {a : ℕ → ℝ} (h : ∀ z : ℝ, HasSum (fun n => a n * z ^ n) 0)
    (n : ℕ) : a n = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℝ a
  have hs : Summable a := by simpa using (h 1).summable
  have hr : 1 ≤ p.radius := by
    have hn : Summable (fun j => ‖p j‖ * ((1 : ℝ≥0) : ℝ) ^ j) := by
      simpa only [p, FormalMultilinearSeries.ofScalars_norm, NNReal.coe_one, one_pow, mul_one]
        using hs.norm
    simpa using p.le_radius_of_summable hn
  have hp : HasFPowerSeriesAt 0 p 0 := by
    refine ⟨1, hr, by norm_num, ?_⟩
    intro z _
    simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, Pi.zero_apply] using h z
  simpa only [p, FormalMultilinearSeries.ofScalars_apply_eq, one_pow, smul_eq_mul, mul_one]
    using hp.apply_eq_zero n 1

/-- The pure physical (n)-particle part of a complementary coherent
column and the corresponding signed part of the adjoint are in the
actual closed commutant Tomita graph. -/
theorem commutantVacuumGraph_coherentOccupation (F : Fock K hbar)
    (S : ClosedSubmodule ℝ dialScreen) (a : S.symplComp) (n : ℕ) :
    (screenExpOccupation F n (a : dialScreen),
      (-1 : ℂ)^n • screenExpOccupation F n a) ∈ commutantVacuumGraph F S := by
  let : InnerProductSpace ℝ (Pair K) := InnerProductSpace.complexToReal
  let M := pairedClosure F S
  let v : dialScreen := a
  let p (n : ℕ) : Pair K := WithLp.toLp 2
    (screenExpOccupation F n v,screenExpOccupation F n (-v))
  have hNeg : screenExpOccupation F n (-v) = (-1 : ℂ)^n • screenExpOccupation F n v := by
    rw [← show (-1 : ℂ) • v = -v from neg_one_smul ℂ v]
    exact screenExpOccupation_scale F n v (-1)
  rw [← hNeg]
  apply (pairedClosure_mem_iff F S (p n)).mp
  change p n ∈ M
  have : CompleteSpace M := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← M.orthogonal_orthogonal]
  refine (Mᗮ.mem_orthogonal' _).mpr fun w hw => ?_
  rw [real_inner_comm]
  apply real_power_coeff_zero _ n
  intro r
  let q : Pair K := WithLp.toLp 2
    (screenExp F ((r : ℂ) • v),screenExp F ((r : ℂ) • (-v)))
  have hq : q ∈ M := by
    apply (pairedClosure_mem_iff F S q).2
    have he : ((r • a : S.symplComp) : dialScreen) = (r : ℂ) • v := rfl
    simpa only [q, he, smul_neg] using commutantVacuumGraph_coherent F S (r • a)
  have hz : ⟪w,q⟫_ℝ = 0 := (M.mem_orthogonal' w).mp hw q hq
  have hs := (expOccupation_hasSum F w.fst v (r : ℂ)).add
    (expOccupation_hasSum F w.snd (-v) (r : ℂ))
  have hr := hs.map Complex.reCLM Complex.reCLM.continuous
  have hTerm (j : ℕ) :
      ((r : ℂ)^j * ⟪w.fst,screenExpOccupation F j v⟫_ℂ +
        (r : ℂ)^j * ⟪w.snd,screenExpOccupation F j (-v)⟫_ℂ).re =
        ⟪w,p j⟫_ℝ * r^j := by
    change _ = (⟪w.fst,screenExpOccupation F j v⟫_ℂ +
      ⟪w.snd,screenExpOccupation F j (-v)⟫_ℂ).re * r^j
    rw [← mul_add, ← Complex.ofReal_pow, Complex.re_ofReal_mul, mul_comm]
  have hResult : HasSum (fun j => ⟪w,p j⟫_ℝ * r^j) ⟪w,q⟫_ℝ :=
    hr.congr_fun fun j => (hTerm j).symm
  rwa [hz] at hResult

end QG.Scalar.Laboratory.Enlargement
