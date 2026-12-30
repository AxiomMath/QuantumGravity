import QG.Scalar.Measurements.Stations.Recovery.StationInnerStock
import QG.Scalar.Measurements.Stations.Recovery.StationSingleBand

/-! The occupied writer input in tensor products of one-band number columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Canonical QG.Canonical.Stations

open private stationLevel_pos from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorNumber

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2500000

abbrev StationBandPattern {N : ℕ} (k : Scale N) :=
  StationLetterIndex (stationSingleScale k).Ports

def stationBandNumber {N : ℕ} (k : Scale N) (t : Fin k.s → StationBandPattern k)
    (p : k.Ports) : ℕ := k.level * (t p.2.1 (p.1,0,p.2.2)).val

def stationBandWeight {N : ℕ} (k : Scale N) (C : Encoder) (x : StationBandBits k)
    (t : StationBandPattern k) : ℂ :=
  ∑ b : (stationSingleScale k).Codewords,
    ⟪ket b,stationInnerIso (stationSingleScale k) C (ket x)⟫_ℂ * stationLetterWeight k.level b t

/-- The coefficients of each individual band have squared norm one. -/
theorem stationBandWeight_unit {N : ℕ} (k : Scale N) (C : Encoder) (x : StationBandBits k) :
    ∑ t, ‖stationBandWeight k C x t‖^2 = 1 := by
  let k₁ := stationSingleScale k
  let u (b : k₁.Codewords) : (Register (StationBandPattern k)).E :=
    WithLp.toLp 2 (stationLetterWeight k.level b)
  have hu : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    intro b d
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
    change (∑ t, stationLetterWeight k.level d t * conj (stationLetterWeight k.level b t)) = _
    convert stationLetterWeight_gram (stationLevel_pos k) b d using 1
    · refine Finset.sum_congr ?_ fun t _ => mul_comm _ _
      ext t
      simp
  let W := registerColumnIsometry u hu
  let v := stationInnerIso k₁ C (ket x)
  have hw (t : StationBandPattern k) : ⟪ket t, W v⟫_ℂ = stationBandWeight k C x t := by
    rw [register_ket_inner, register_isometry_entry_sum]
    apply Finset.sum_congr rfl
    intro b _
    change v b * registerColumnIsometry u hu (ket b) t = _
    rw [registerColumnIsometry_ket, ← register_ket_inner b v]
  calc
    _ = ∑ t : StationBandPattern k, ‖⟪ket t, W v⟫_ℂ‖ ^ 2 :=
      Finset.sum_congr rfl fun t _ => by rw [hw]
    _ = ‖W v‖ ^ 2 := (EuclideanSpace.basisFun (StationBandPattern k) ℂ).sum_sq_norm_inner_right _
    _ = 1 := by
      rw [W.norm_map]
      change ‖stationInnerIso k₁ C (ket x)‖ ^ 2 = _
      have hx : ‖ket x‖ = 1 := (EuclideanSpace.basisFun (StationBandBits k) ℂ).norm_eq_one x
      rw [(stationInnerIso k₁ C).norm_map, hx, one_pow]

private def bandPortsEquiv {N : ℕ} (k : Scale N) :
    k.Ports ≃ Fin k.s × (stationSingleScale k).Ports where
  toFun p := (p.2.1, (p.1,0,p.2.2))
  invFun p := (p.2.1,p.1,p.2.2.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨j,p,l,d⟩
    rw [Subsingleton.elim l 0]

private def bandPi {N : ℕ} (k : Scale N) (α : Type) :
    (k.Ports → α) ≃ (Fin k.s → (stationSingleScale k).Ports → α) where
  toFun b j p := b ((bandPortsEquiv k).symm (j,p))
  invFun b p := b ((bandPortsEquiv k) p).1 ((bandPortsEquiv k) p).2
  left_inv b := by
    funext p
    change b ((bandPortsEquiv k).symm ((bandPortsEquiv k) p)) = b p
    rw [Equiv.symm_apply_apply]
  right_inv b := by
    funext j p
    change b ((bandPortsEquiv k) ((bandPortsEquiv k).symm (j,p))).1
      ((bandPortsEquiv k) ((bandPortsEquiv k).symm (j,p))).2 = b j p
    rw [Equiv.apply_symm_apply]

private theorem innerEntry_bands {N : ℕ} (k : Scale N) (C : Encoder)
    (i : k.Places → Shares.String k.s) (b : k.Codewords) :
    ⟪ket b, stationInnerIso k C (ket i)⟫_ℂ =
      ∏ j, ⟪ket (bandPi k Bit b j), stationInnerIso (stationSingleScale k) C
        (ket (stationBandBits k i j))⟫_ℂ := by
  rw [stationInnerIso_entry k C i b, Finset.prod_comm]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [stationInnerIso_entry (stationSingleScale k) C (stationBandBits k i j) (bandPi k Bit b j)]
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [Fintype.prod_unique]
  rfl

private theorem letterWeight_bands {N : ℕ} (k : Scale N) (b : k.Codewords) (r : StationLetterIndex k.Ports) :
    stationLetterWeight k.level b r =
      ∏ j, stationLetterWeight k.level (bandPi k Bit b j) (bandPi k (Fin 3) r j) := by
  let f (p : k.Ports) : ℂ := letterCoeff k.level (b p) (stationLetterNumber k.level r p)
  change (∏ p, f p) = ∏ j, ∏ p : (stationSingleScale k).Ports, f ((bandPortsEquiv k).symm (j,p))
  calc
    _ = ∏ p : Fin k.s × (stationSingleScale k).Ports, f ((bandPortsEquiv k).symm p) :=
      Fintype.prod_equiv (bandPortsEquiv k) _ _ fun p => congrArg f ((bandPortsEquiv k).symm_apply_apply p).symm
    _ = _ := Fintype.prod_prod_type _

private theorem sum_bandWeights {N : ℕ} (k : Scale N) (C : Encoder)
    (i : k.Places → Shares.String k.s) (r : StationLetterIndex k.Ports) :
    (∑ b : k.Codewords, ⟪ket b, stationInnerIso k C (ket i)⟫_ℂ * stationLetterWeight k.level b r) =
      ∏ j, stationBandWeight k C (stationBandBits k i j) (bandPi k (Fin 3) r j) := by
  let g (j : Fin k.s) (b : (stationSingleScale k).Codewords) :=
    ⟪ket b, stationInnerIso (stationSingleScale k) C (ket (stationBandBits k i j))⟫_ℂ *
      stationLetterWeight k.level b (bandPi k (Fin 3) r j)
  calc
    _ = ∑ b : Fin k.s → (stationSingleScale k).Codewords, ∏ j, g j (b j) := by
      refine Fintype.sum_equiv (bandPi k Bit) _ _ fun b => ?_
      rw [innerEntry_bands, letterWeight_bands, Finset.prod_mul_distrib]
    _ = _ := (Fintype.prod_sum g).symm

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

/-- Reindex the actual occupied writer column by its separate band patterns. -/
theorem innerStock_bands (i : k.Places → Shares.String k.s) :
    B.innerStock (ket i) =
      ∑ t : Fin k.s → StationBandPattern k,
        (∏ j, stationBandWeight k C₅ (stationBandBits k i j) (t j)) •
          stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
            ((stationBandNumber k t,fun _ => true),B.writer.nominal) := by
  have hStock : B.innerStock (ket i) =
      ∑ b : k.Codewords, ⟪ket b, stationInnerIso k C₅ (ket i)⟫_ℂ •
        stationLetterWord (Key := Key k) B.writer.nominal k.level b :=
    stationLetterEncode_apply (ι := k.Ports) (Key := Key k) B.writer.nominal (stationLevel_pos k)
      (stationInnerIso k C₅ (ket i))
  rw [hStock]
  simp only [stationLetterWord, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, sum_bandWeights]
  let : Fintype (StationLetterIndex k.Ports) :=
    @Pi.instFintype k.Ports (fun _ => Fin 3) (Classical.decEq k.Ports) inferInstance inferInstance
  refine Fintype.sum_equiv (M := B.writeLab.equipment.E) (bandPi k (Fin 3)) _ _ fun r => ?_
  rfl

end StationSharpRows

end QG.Scalar.Measurements.Stations
