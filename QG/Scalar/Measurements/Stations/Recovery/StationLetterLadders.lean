import QG.Scalar.Measurements.Stations.Writing.StationBattery
import QG.Scalar.Fields.Operators.HermiteAxes
import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
import QG.Approximation.Symbols.Axes

/-! The two exact quadrature spectra on the installed number columns. -/

noncomputable section
open scoped Classical

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Spectral QG.Oscillator QG.Approximation
open QG.Scalar.Laboratory (faceCombinedEnergy_exists)

set_option autoImplicit false

private abbrev lineSpace := oscillatorSpace 1
private abbrev lineIso : lineSpace.E ≃ₗᵢ[ℂ] Osc (1 + 0) := LinearIsometryEquiv.refl ℂ _
private def lineFrame : Resolution 1 0 :=
  splitResolution dense_axes.choose dense_axes.choose_spec 1 0
private abbrev lineBasis := occupationBasis (zero_lt_one : (0 : ℝ) < 1) lineIso

private def lineSpectrum (b : Bool) : Spectrum lineSpace :=
  fields zero_lt_one lineFrame lineIso
    (if b then phaseTurn (axisKick lineFrame 0) else axisKick lineFrame 0)

private theorem lineSpectrum_ladder (b : Bool) (n : ℕ) :
    let v := fun j : ℕ => lineBasis (fun _ => j)
    let plus := Real.sqrt ((n : ℝ) + 1) • v (n + 1)
    let minus := Real.sqrt (n : ℝ) • v (n - 1)
    Graph (lineSpectrum b).operator (v n)
      ((Real.sqrt 2)⁻¹ • (if b then Complex.I • (plus - minus) else plus + minus)) := by
  have h := QG.Scalar.Fields.hermiteAxis_graphs lineFrame lineIso (fun _ => n) 0
  have hc (l : ℕ) : changeNumber (fun _ : Fin (1+0) => n) 0 l = fun _ => l := by
    funext j
    have hj : j = 0 := Fin.ext (by omega)
    simp [hj, changeNumber]
  dsimp only at h ⊢
  rw [hc, hc] at h
  cases b
  · exact h.1
  · simpa only [lineSpectrum, ite_true, smul_comm ((Real.sqrt 2)⁻¹) Complex.I,
      ← Complex.coe_smul, smul_smul, Complex.ofReal_inv, div_eq_mul_inv, mul_comm] using h.2

private theorem graph_finset {H : Hilbert} {A : PartialOp H} {ι : Type} (s : Finset ι)
    (a b : ι → H.E) (h : ∀ i ∈ s, Graph A (a i) (b i)) :
    Graph A (∑ i ∈ s, a i) (∑ i ∈ s, b i) := by
  apply graphMem.mpr
  have he : ((∑ i ∈ s, a i), ∑ i ∈ s, b i) = ∑ i ∈ s, (a i, b i) := by
    apply Prod.ext
    · exact (Prod.fst_sum (s := s) (f := fun i => (a i, b i))).symm
    · exact (Prod.snd_sum (s := s) (f := fun i => (a i, b i))).symm
  rw [he]
  exact A.graph.sum_mem fun i hi => graphMem.mp (h i hi)

theorem stationLetterGraph_sum {H : Hilbert} {A : PartialOp H} {ι : Type} [Fintype ι]
    (a b : ι → H.E) (z : ι → ℂ) (h : ∀ i, Graph A (a i) (b i)) :
    Graph A (∑ i, z i • a i) (∑ i, z i • b i) :=
  graph_finset Finset.univ _ _ fun i _ => graphMem.mpr (A.graph.smul_mem (z i) (graphMem.mp (h i)))

private theorem zeroSpectrum_wave {α : Type} [Countable α] (v : (StationCountRegister α).E) (t : ℝ) :
    (basisSpectrum (stationCountBasis α) (fun _ => 0)).bounded (wave t) v = v := by
  refine DFunLike.congr_fun (onTotal (basisTotal (stationCountBasis α))
    (T := (basisSpectrum (stationCountBasis α) (fun _ => 0)).bounded (wave t)) (U := 1) ?_) v
  intro i
  rw [(basisDiagonal (stationCountBasis α) (fun _ => (0 : ℝ))).boundedAt (waveBB t) i]
  simp [wave]

private theorem scaledCombined_graph {α : Type} [Countable α] {H : Hilbert}
    (J : Split lineSpace (StationCountRegister α) H) (b : Bool) :
    ∃ A : Spectrum H, ∀ v z u, Graph (lineSpectrum b).operator v z →
      Graph A.operator (J.pair v u) (J.pair (Real.sqrt 2 • z) u) := by
  let D := basisSpectrum (stationCountBasis α) (fun _ => 0)
  obtain ⟨A, _, hA⟩ := faceCombinedEnergy_exists J (lineSpectrum b) D
  let f : ℝ → ℝ := fun r => Real.sqrt 2 * r
  have hf : Measurable f := by fun_prop
  refine ⟨(marginal A hf).spectral, fun v z u h => ?_⟩
  apply (marginalGraph A hf freqMeas _ _).mpr
  let U (t : ℝ) := unitaryPhase A (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hSt : Stone A U := stoneOfGroup A (fun _ _ => rfl)
  let V (t : ℝ) := unitaryPhase (lineSpectrum b) (waveBB t)
    (by rw [← waveNeg, ← waveAdd, neg_add_cancel, waveZero])
  have hLine : Stone (lineSpectrum b) V := stoneOfGroup _ (fun _ _ => rfl)
  have hCombined : Graph A.operator (J.pair v u) (J.pair z u) := by
    apply (hSt.2 _ _).mp
    have hd := ((pairWith J u).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 ((hLine.2 _ _).mpr h)
    change HasDerivAt (fun t => (pairWith J u) (V t v)) ((pairWith J u) (Complex.I • z)) 0 at hd
    rw [map_smul] at hd
    refine hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_)
    change A.bounded (wave t) (J.pair v u) = J.pair ((lineSpectrum b).bounded (wave t) v) u
    rw [hA, zeroSpectrum_wave]
  change Graph (A.mult (fun r => ((Real.sqrt 2 * r : ℝ) : ℂ))) (J.pair v u) _
  rw [show J.pair (Real.sqrt 2 • z) u = (Real.sqrt 2 : ℂ) • J.pair z u from
    (pairWith J u).map_smul (Real.sqrt 2 : ℂ) z]
  exact (scaledGraph A (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne' _ _).mpr hCombined

variable {ι Key Group Slot : Type} [Fintype ι] [Fintype Key] [Fintype Group] [Fintype Slot]

private abbrev RestTag (i : ι) := ({j : ι // j ≠ i} → ℕ) × (Key → Bool) × (Group → Slot)

private def letterReindex (i : ι) :
    StationBatteryTag ι Key Group Slot ≃ Occupation (1+0) × RestTag (Key := Key) (Group := Group) (Slot := Slot) i where
  toFun p := (fun _ => p.1.1 i, fun j => p.1.1 j, p.1.2, p.2)
  invFun p := ((fun j => if h : j = i then p.1 0 else p.2.1 ⟨j,h⟩, p.2.2.1), p.2.2.2)
  left_inv p := by
    rcases p with ⟨⟨n,y⟩,s⟩
    simp only [Prod.mk.injEq, and_true]
    funext j
    split
    · rename_i h
      rw [h]
    · rfl
  right_inv p := by
    rcases p with ⟨n,r,y,s⟩
    apply Prod.ext
    · funext j
      have hj : j = 0 := Fin.ext (by omega)
      simp [hj]
    · apply Prod.ext
      · funext j
        simp [j.property]
      · rfl

private def letterSplit (i : ι) : Split lineSpace
    (StationCountRegister (RestTag (Key := Key) (Group := Group) (Slot := Slot) i))
    (StationEquipment ι Key Group Slot) :=
  stationBasisSplit lineBasis (stationCountBasis _) (stationEquipmentBasis ι Key Group Slot)
    (letterReindex i).symm

private theorem stationLetterBasis_graphs (i : ι) (b : Bool) :
    ∃ A : Spectrum (StationEquipment ι Key Group Slot), ∀ (p : StationBatteryTag ι Key Group Slot),
      let B := stationEquipmentBasis ι Key Group Slot
      let plus := (Real.sqrt ((p.1.1 i : ℝ) + 1) : ℂ) • B ((changeNumber p.1.1 i (p.1.1 i + 1), p.1.2), p.2)
      let minus := (Real.sqrt (p.1.1 i : ℝ) : ℂ) • B ((changeNumber p.1.1 i (p.1.1 i - 1), p.1.2), p.2)
      Graph A.operator (B p) (if b then Complex.I • (plus - minus) else plus + minus) := by
  let J := letterSplit (Key := Key) (Group := Group) (Slot := Slot) i
  obtain ⟨A, hA⟩ := scaledCombined_graph J b
  refine ⟨A, fun p => ?_⟩
  let u := stationCountBasis _ ((letterReindex i p).2)
  have hPair (p : StationBatteryTag ι Key Group Slot) :
      J.pair (lineBasis (letterReindex i p).1) (stationCountBasis _ (letterReindex i p).2) =
        stationEquipmentBasis ι Key Group Slot p := by
    rw [show J = letterSplit i by rfl, letterSplit, stationBasisSplit_pair, Equiv.symm_apply_apply]
  have hNum (k : ℕ) :
      J.pair (lineBasis (fun _ => k)) u =
        stationEquipmentBasis ι Key Group Slot ((changeNumber p.1.1 i k, p.1.2), p.2) := by
    let q := ((changeNumber p.1.1 i k, p.1.2), p.2)
    have hFirst : (letterReindex i q).1 = fun _ => k := by
      funext j
      simp [q, letterReindex, changeNumber]
    have hRest : (letterReindex i q).2 = (letterReindex i p).2 := by
      apply Prod.ext
      · funext j
        change changeNumber p.1.1 i k j = p.1.1 j
        exact Function.update_of_ne j.property k p.1.1
      · rfl
    rw [← hPair q, hFirst, hRest]
  have h := hA _ _ u (lineSpectrum_ladder b (p.1.1 i))
  rw [show J.pair (lineBasis (fun _ => p.1.1 i)) u =
    stationEquipmentBasis ι Key Group Slot p from hPair p] at h
  have hroot := (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  rw [smul_inv_smul₀ hroot] at h
  let F := pairWith J u
  change Graph A.operator (stationEquipmentBasis ι Key Group Slot p)
    (F (if b then Complex.I • _ else _)) at h
  have hAct (k : ℕ) := hNum k
  change ∀ k, F (lineBasis (fun _ => k)) = _ at hAct
  cases b
  · simpa only [Bool.false_eq_true, ite_false, ← Complex.coe_smul, map_add, map_smul, hAct] using h
  · simpa only [ite_true, ← Complex.coe_smul, map_sub, map_smul, hAct] using h

theorem stationLetterQuadratures : ∃ A : ι × Bool → Spectrum (StationEquipment ι Key Group Slot),
    ∀ j (n : ι → ℕ) (y : Key → Bool) (v : (Register (Group → Slot)).E),
      let R := stationEquipmentColumns ι Key Group Slot
      let plus := Real.sqrt ((n j.1 : ℝ) + 1) • R.V (changeNumber n j.1 (n j.1 + 1), y) v
      let minus := Real.sqrt (n j.1 : ℝ) • R.V (changeNumber n j.1 (n j.1 - 1), y) v
      Graph (A j).operator (R.V (n,y) v) (if j.2 then Complex.I • (plus - minus) else plus + minus) := by
  choose A hA using fun j : ι × Bool => stationLetterBasis_graphs (Key := Key) (Group := Group)
    (Slot := Slot) j.1 j.2
  refine ⟨A, fun j n y v => ?_⟩
  let B := EuclideanSpace.basisFun (Group → Slot) ℂ
  let R := stationEquipmentColumns ι Key Group Slot
  let U := (R.V (n,y)).toLinearMap
  let plus := ((Real.sqrt ((n j.1 : ℝ) + 1) : ℝ) : ℂ) •
    (R.V (changeNumber n j.1 (n j.1 + 1), y)).toLinearMap
  let minus := ((Real.sqrt (n j.1 : ℝ) : ℝ) : ℂ) •
    (R.V (changeNumber n j.1 (n j.1 - 1), y)).toLinearMap
  let Z := if j.2 then Complex.I • (plus - minus) else plus + minus
  dsimp only
  simp only [RCLike.real_smul_eq_coe_smul (K := ℂ)]
  have hZ (z : (Register (Group → Slot)).E) :
      Z z = if j.2 then Complex.I • (plus z - minus z) else plus z + minus z := by
    cases hb : j.2 <;> simp [Z, hb]
  change Graph (A j).operator (U v) (if j.2 then Complex.I • (plus v - minus v) else plus v + minus v)
  rw [← hZ v]
  have hv : v = ∑ s, B.repr v s • ket s := (B.sum_repr v).symm
  rw [hv, map_sum, map_sum]
  simp only [map_smul]
  apply stationLetterGraph_sum
  intro s
  rw [show U (ket s) = stationEquipmentBasis ι Key Group Slot ((n,y),s) from
    stationEquipmentColumns_ket (n,y) s, hZ (ket s)]
  have hp : plus (ket s) = (Real.sqrt ((n j.1 : ℝ) + 1) : ℂ) •
      stationEquipmentBasis ι Key Group Slot ((changeNumber n j.1 (n j.1 + 1), y),s) := by
    change (Real.sqrt ((n j.1 : ℝ) + 1) : ℂ) • R.V (changeNumber n j.1 (n j.1 + 1), y) (ket s) = _
    rw [stationEquipmentColumns_ket]
  have hm : minus (ket s) = (Real.sqrt (n j.1 : ℝ) : ℂ) •
      stationEquipmentBasis ι Key Group Slot ((changeNumber n j.1 (n j.1 - 1), y),s) := by
    change (Real.sqrt (n j.1 : ℝ) : ℂ) • R.V (changeNumber n j.1 (n j.1 - 1), y) (ket s) = _
    rw [stationEquipmentColumns_ket]
  rw [hp, hm]
  exact hA j ((n,y),s)

end QG.Scalar.Measurements.Stations
