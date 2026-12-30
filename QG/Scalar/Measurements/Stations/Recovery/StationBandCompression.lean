import QG.Scalar.Measurements.Stations.Recovery.StationBandWeight

/-! Compress factorized number entries to the actual logical writer columns. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open scoped Classical BigOperators ComplexConjugate InnerProductSpace
open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Witness QG.Canonical QG.Canonical.Stations

open private stationLogicalInner_expand from QG.Scalar.Measurements.Stations.Recovery.StationSurvivorLogical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000

variable {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics}
    {P : Prior e χ b H} {S : History → Tangent} {N : ℕ} {k : Scale N}
    {C₅ : Encoder} {L C : ℝ} {A : Slots P k} {E : Code k C₅}
    {T : PilotPlan w P N L C}

namespace StationSharpRows

variable {D : Reader w S A T} {W : ∀ θ, Writer w S P A E θ L C}
    {β : P.box} {Y : Hilbert} (B : StationSharpRows D W β Y)

def bandInput (y : B.idle.E) (a : Fin k.s → StationBandPattern k) : B.rest.E :=
  B.U.pair (B.X.pair
    (stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit
      ((stationBandNumber k a,fun _ => true),B.writer.nominal))
    (stationEquipmentBasis A.layout.Ports A.layout.Keys (StationRows.Group k A.layout.rows)
      (StationReaderSlot T.records) ((0,fun _ => true),B.reader.nominal))) y

/-- A product read in the occupied number basis compresses to the product of its separate band reads. -/
theorem bandCompression (y : B.idle.E) (F : Fin k.s → Op B.rest)
    (f : Fin k.s → StationBandPattern k → StationBandPattern k → ℂ)
    (hs : ∀ j a b, ⟪B.bandInput y a,F j (B.bandInput y b)⟫_ℂ =
      if ∀ i, i ≠ j → a i = b i then f j (a j) (b j) else 0)
    (hp : ∀ a b, ⟪B.bandInput y a,
      ((Finset.univ : Finset (Fin k.s)).toList.map F).prod (B.bandInput y b)⟫_ℂ =
        ∏ j, f j (a j) (b j)) :
    let e := stationBandBits k
    let u := fun i => B.innerInput y (ket i)
    let embed := fun j x => e.symm (Function.update (fun _ => (0 : StationBandBits k)) j x)
    ∀ i h, ⟪u i,((Finset.univ : Finset (Fin k.s)).toList.map F).prod (u h)⟫_ℂ =
      ∏ j, ⟪u (embed j (e i j)),F j (u (embed j (e h j)))⟫_ℂ := by
  intro e u embed i h
  let Pattern := StationBandPattern k
  let weight := stationBandWeight k C₅
  let K (x z : StationBandBits k) (g : Pattern → Pattern → ℂ) : ℂ :=
    ∑ a, ∑ b, weight z b * (conj (weight x a) * g a b)
  have hInput (p : k.Places → Shares.String k.s) :
      u p = ∑ a : Fin k.s → Pattern,
        (∏ j, weight (e p j) (a j)) • B.bandInput y a := by
    let reader := stationEquipmentBasis A.layout.Ports A.layout.Keys
      (StationRows.Group k A.layout.rows) (StationReaderSlot T.records) ((0,fun _ => true),B.reader.nominal)
    let lift := (pairWith B.U y).comp (pairWith B.X reader)
    change lift (B.innerStock (ket p)) = _
    rw [B.innerStock_bands p, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_smul]
    rfl
  have hFactor (G : Op B.rest) (g : Fin k.s → Pattern → Pattern → ℂ)
      (hg : ∀ a b, ⟪B.bandInput y a, G (B.bandInput y b)⟫_ℂ = ∏ j, g j (a j) (b j))
      (p q : k.Places → Shares.String k.s) :
      ⟪u p, G (u q)⟫_ℂ = ∏ j, K (e p j) (e q j) (g j) := by
    rw [hInput p, hInput q, stationLogicalInner_expand]
    let term (j : Fin k.s) (a b : Pattern) := weight (e q j) b * (conj (weight (e p j) a) * g j a b)
    calc
      _ = ∑ a : Fin k.s → Pattern, ∑ b : Fin k.s → Pattern, ∏ j, term j (a j) (b j) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [hg, map_prod, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      _ = ∑ a : Fin k.s → Pattern, ∏ j, ∑ b : Pattern, term j (a j) b := by
        exact Finset.sum_congr rfl fun a _ => (Fintype.prod_sum (fun j b => term j (a j) b)).symm
      _ = _ := (Fintype.prod_sum (fun j a => ∑ b : Pattern, term j a b)).symm
  have hDiag (x : StationBandBits k) : K x x (fun a b => if a = b then 1 else 0) = 1 := by
    have hRow (a : Pattern) :
        (∑ b : Pattern, weight x b * (conj (weight x a) * (if a = b then 1 else 0))) =
          weight x a * conj (weight x a) := by
      rw [Finset.sum_eq_single a]
      · rw [ite_eq_left rfl, mul_one]
      · intro b _ hba
        rw [ite_eq_right (Ne.symm hba), mul_zero, mul_zero]
      · simp
    change (∑ a : Pattern, ∑ b : Pattern,
      weight x b * (conj (weight x a) * (if a = b then 1 else 0))) = 1
    simp_rw [hRow, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← Complex.ofReal_sum, stationBandWeight_unit, Complex.ofReal_one]
  have hSingle (j : Fin k.s) (x z : StationBandBits k) :
      ⟪u (embed j x), F j (u (embed j z))⟫_ℂ = K x z (f j) := by
    let g (l : Fin k.s) (a b : Pattern) : ℂ :=
      if l = j then f j a b else if a = b then 1 else 0
    have hg (a b : Fin k.s → Pattern) :
        ⟪B.bandInput y a, F j (B.bandInput y b)⟫_ℂ = ∏ l, g l (a l) (b l) := by
      rw [hs]
      by_cases hab : ∀ l, l ≠ j → a l = b l
      · rw [ite_eq_left hab, Finset.prod_eq_single j]
        · rw [show g j (a j) (b j) = f j (a j) (b j) by simp only [g, ite_eq_left rfl]]
        · intro l _ hl
          simp only [g, ite_eq_right hl, ite_eq_left (hab l hl)]
        · simp
      · obtain ⟨l, hl⟩ := not_forall.mp hab
        obtain ⟨hlj, hne⟩ := not_imp.mp hl
        rw [ite_eq_right hab]
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ l)
        simp only [g, ite_eq_right hlj, ite_eq_right hne]
    rw [hFactor (F j) g hg, Finset.prod_eq_single j]
    · simp only [embed, Equiv.apply_symm_apply, Function.update_self, g, ite_true]
    · intro l _ hl
      simp only [embed, Equiv.apply_symm_apply, Function.update_of_ne hl, g, ite_eq_right hl]
      exact hDiag 0
    · simp
  rw [hFactor _ f hp]
  exact Finset.prod_congr rfl fun j _ => (hSingle j (e i j) (e h j)).symm

end StationSharpRows

end QG.Scalar.Measurements.Stations
