import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalOrderedCoefficientMap

/-! The ordered sector used by the physical Fock insertion of the synthesized read. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.Canonical QG.Canonical.PolygonView
open QG.ScalarModel.BH.IdleLaw (Shape41 Order)
open QG.Canonical.BH.IdleLaw (Opening Feed polygonMeasure)
open scoped Classical ENNReal

namespace QG.Scalar.Microscopic.PhysicalOrderedCarrier

open PhysicalPolygonRead (Coefficients coordinatesOnly jacobianWeight rowMask)
open PhysicalPolygonEmbedding
  (OrderedCarrier orderedRaw orderedRaw_memLp orderedImage orderedImage_measurable
    orderedRow orderedRow_preserving laboratoryWeight polygonCoefficient polygonCoefficient_insert rowProduct)
open PhysicalPolygonJointWave (selectedRealized selectedRealized_joint polygonCoefficient_aemeasurable)
open PhysicalPolygonOccupationScreen (ScalarClockBand Admitted uniquePlacement)
open PhysicalPolygonPackedNorm (branchSet)
open PhysicalPolygonResidualSupport (ClockFree)
open private branchTotal branchTotal_eq residualTotal residualTotal_tsum_eq
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonPackedNorm
open private tailPerm tailPerm_fixed length_pos from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonEmbedding
open private splitCoordinates splitTuple prefixCoordinates insert_splitCoordinates ae_eq_prod_of_slices
  from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonReconstruction
open private coordinates_restrict_qmp from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalPolygonLinearity

set_option maxHeartbeats 550000

local notation "Slot" => QG.ScalarModel.BH.IdleLaw.Slot

private abbrev count (odd : Bool) := 16 + scalarCount odd

private def tail {d n : ℕ} {V : Type*} (p : Fin (d+n) → V) : Fin n → V :=
  fun i => p (Fin.natAdd d i)

private def head {d n : ℕ} {V : Type*} (p : Fin (d+n) → V) : Fin d → V :=
  fun i => p (Fin.castAdd n i)

private theorem castAdd_ne_natAdd {d n : ℕ} (i : Fin d) (j : Fin n) :
    Fin.castAdd n i ≠ Fin.natAdd d j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [Fin.val_natAdd, Fin.val_castAdd] at hv
  omega

private theorem head_update_left {d n : ℕ} (σ : Spins (d+n)) (i : Fin d) (a : Component) :
    head (Function.update σ (Fin.castAdd n i) a) = Function.update (head σ) i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [head]
  · simp [head, h]

private theorem tail_update_right {d n : ℕ} (σ : Spins (d+n)) (i : Fin n) (a : Component) :
    tail (Function.update σ (Fin.natAdd d i) a) = Function.update (tail σ) i a := by
  funext j
  by_cases h : j = i
  · subst j
    simp [tail]
  · simp [tail, h]

private def carrierFibre {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} (A : Chart s μ shape) (odd : Bool) (a : Row) :
    Fin (count odd) → Fibre :=
  Fin.addCases
    (fun j => Sum.elim (fun τ => (A.polarization a j τ : ℂ)) (fun _ => 0))
    (fun _ t => if t = sc then (A.scalarWave a.scalar : ℂ) else 0)

private theorem carrierFibre_screen {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} (A : Chart s μ shape) (c : Constants) (odd : Bool) (n : ℕ)
    {a : Row} (ha : a ∈ A.domain odd) (k : Shell n) (i : Fin (count odd)) :
    Screen (insertMomenta c odd (A.momenta a) k (Fin.castAdd n i)) (carrierFibre A odd a i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    simp only [insertMomenta, Fin.addCases_left, carrierFibre]
    apply QG.Scalar.Scattering.screen_of_smul (length_pos c).ne'
    rw [smul_smul, mul_inv_cancel₀ (length_pos c).ne', one_smul]
    exact PhysicalPolygonPolarization.polarization_screen A ha j
  · intro j
    simp [carrierFibre, Screen, tt, sc]

private theorem polygonCoefficient_product {s : QG.ScalarModel.BH.IdleLaw.Setting} {μ : Measure Mat3}
    {shape : Shape41 → Order} (A : Chart s μ shape) {c : Constants} {x : Realized c}
    (odd : Bool) (n : ℕ) (z : Slot) (V : PhysicalPolygonRead.Base → x.H.E)
    (a : Row) (k : Shell n) (σ : Spins (count odd+n)) :
    polygonCoefficient A c odd n z V σ (a,k) =
      if A.armAt a.shape = arm z then
        (∏ i : Fin (count odd), carrierFibre A odd a i (head σ i)) *
          x.F.wave n (V (coordinatesOnly a)) k (tail σ)
      else 0 := by
  let τ (j : Fin 16) := Sum.elim id (fun _ => (0,0))
    (head (head σ) j)
  by_cases htt : ∀ j : Fin 16, head (head σ) j = Sum.inl (τ j)
  · by_cases hs : ∀ j : Fin (scalarCount odd), tail (head σ) j = sc
    · have hσ : insertSpins odd τ (tail σ) = σ := by
        funext i
        refine Fin.addCases ?_ ?_ i
        · intro l
          refine Fin.addCases ?_ ?_ l
          · intro j
            simpa only [insertSpins, Fin.addCases_left, head] using (htt j).symm
          · intro j
            simpa only [insertSpins, Fin.addCases_left, Fin.addCases_right, head, tail] using (hs j).symm
        · intro j
          simp only [insertSpins, Fin.addCases_right, tail]
      have he := polygonCoefficient_insert A (c := c) odd n z V a k τ (tail σ)
      rw [hσ] at he
      rw [he, Fin.prod_univ_add]
      have hT (i : Fin 16) : carrierFibre A odd a (Fin.castAdd (scalarCount odd) i)
          (head σ (Fin.castAdd (scalarCount odd) i)) = (A.polarization a i (τ i) : ℂ) := by
        change carrierFibre A odd a (Fin.castAdd (scalarCount odd) i) (head (head σ) i) = _
        rw [htt i]
        simp only [carrierFibre, Fin.addCases_left, Sum.elim_inl]
      have hS (i : Fin (scalarCount odd)) : carrierFibre A odd a (Fin.natAdd 16 i)
          (head σ (Fin.natAdd 16 i)) = (A.scalarWave a.scalar : ℂ) := by
        change carrierFibre A odd a (Fin.natAdd 16 i) (tail (head σ) i) = _
        rw [hs i]
        simp only [carrierFibre, Fin.addCases_right, ite_true]
      simp only [hT, hS, Chart.profile, Complex.ofReal_mul, Complex.ofReal_prod]
      have hCard : (Finset.univ : Finset (Fin (scalarCount odd))).card = scalarCount odd :=
        Fintype.card_fin _
      simp only [Finset.prod_const, hCard]
      cases odd <;> simp [scalarCount]
    · obtain ⟨i, hi⟩ := not_forall.mp hs
      have hz : carrierFibre A odd a (Fin.natAdd 16 i) (head σ (Fin.natAdd 16 i)) = 0 := by
        change carrierFibre A odd a (Fin.natAdd 16 i) (tail (head σ) i) = _
        simp only [carrierFibre, Fin.addCases_right, ite_eq_right hi]
      have hp := Finset.prod_eq_zero (f := fun i : Fin (count odd) => carrierFibre A odd a i (head σ i))
        (Finset.mem_univ (Fin.natAdd 16 i)) hz
      have hn (j : (Fin 16 → Axis × Axis) × Spins n) : insertSpins odd j.1 j.2 ≠ σ := by
        intro h
        apply hi
        rw [← h]
        simp [tail, head, insertSpins]
      simp [polygonCoefficient, hp, hn]
  · obtain ⟨i, hi⟩ := not_forall.mp htt
    have hbad : head (head σ) i = sc := by
      cases he : head (head σ) i with
      | inl t => exact False.elim (hi (by simp [τ, he]))
      | inr t => cases t; rfl
    have hz : carrierFibre A odd a (Fin.castAdd (scalarCount odd) i)
        (head σ (Fin.castAdd (scalarCount odd) i)) = 0 := by
      change carrierFibre A odd a (Fin.castAdd (scalarCount odd) i) (head (head σ) i) = _
      simp [carrierFibre, hbad, sc]
    have hp := Finset.prod_eq_zero (f := fun i : Fin (count odd) => carrierFibre A odd a i (head σ i))
      (Finset.mem_univ (Fin.castAdd (scalarCount odd) i)) hz
    have hn (j : (Fin 16 → Axis × Axis) × Spins n) : insertSpins odd j.1 j.2 ≠ σ := by
      intro h
      rw [← h] at hbad
      simp [head, insertSpins, sc] at hbad
    simp [polygonCoefficient, hp, hn]

private theorem joined_screen {d n : ℕ} (p : Shell (d+n)) (L : Fin d → Fibre)
    (R : Spins n → ℂ) (hL : ∀ i, Screen (head p i) (L i))
    (hR : ∀ σ i, Screen (tail p i) (fun a => R (Function.update σ i a)))
    (σ : Spins (d+n)) (i : Fin (d+n)) :
    Screen (p i) fun a => (∏ j : Fin d, L j (head (Function.update σ i a) j)) *
      R (tail (Function.update σ i a)) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    have ht (a : Component) : tail (Function.update σ (Fin.castAdd n j) a) = tail σ := by
      funext k
      exact Function.update_of_ne (castAdd_ne_natAdd j k).symm _ _
    let C := (∏ k ∈ Finset.univ.erase j, L k (head σ k)) * R (tail σ)
    have he : (fun a => (∏ k : Fin d, L k (head (Function.update σ (Fin.castAdd n j) a) k)) *
        R (tail (Function.update σ (Fin.castAdd n j) a))) = C • L j := by
      funext a
      rw [ht, head_update_left, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j)]
      simp only [Function.update_self, Pi.smul_apply, smul_eq_mul]
      rw [show (∏ k ∈ Finset.univ.erase j, L k (Function.update (head σ) j a k)) =
          ∏ k ∈ Finset.univ.erase j, L k (head σ k) from
        Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]]
      unfold C
      ring
    rw [he]
    exact QG.Boson.screen_smul C (hL j)
  · intro j
    have hh (a : Component) : head (Function.update σ (Fin.natAdd d j) a) = head σ := by
      funext k
      exact Function.update_of_ne (castAdd_ne_natAdd k j) _ _
    simp only [hh, tail_update_right]
    exact QG.Boson.screen_smul (∏ k : Fin d, L k (head σ k)) (hR (tail σ) j)


private theorem head_tailPerm {d n : ℕ} {V : Type*} (σ : Fin (d+n) → V)
    (ρ : Equiv.Perm (Fin n)) : head (σ ∘ tailPerm ρ) = head σ :=
  funext fun i => congrArg σ (tailPerm_fixed ρ i)

private theorem tail_tailPerm {d n : ℕ} {V : Type*} (σ : Fin (d+n) → V)
    (ρ : Equiv.Perm (Fin n)) : tail (σ ∘ tailPerm ρ) = tail σ ∘ ρ := by
  funext i
  change σ (tailPerm ρ (finSumFinEquiv (.inr i))) = σ (finSumFinEquiv (.inr (ρ i)))
  simp [tailPerm, Equiv.permCongr_apply]

variable {c : Constants} {x : Realized c} {w : Field x} {f : Factors x} {J : ℝ} {F : Barrier}
  {B : QG.Canonical.BH.System w f J F} {s : QG.ScalarModel.BH.IdleLaw.Setting} {P : Opening B s}
  {b : Radius} {p : Body.Calibration b}

private abbrev sectorWave (V : Coefficients P) (n : ℕ)
    (q : PhysicalPolygonRead.Base × Shell n) (σ : Spins n) :=
  (selectedRealized x).F.wave n (V q.1) q.2 σ

private theorem selected_screen (V : Coefficients P) (n : ℕ) :
    ∀ᵐ q : PhysicalPolygonRead.Base × Shell n ∂(polygonMeasure P.frame.μ).prod volume,
      ∀ (σ : Spins n) (i : Fin n), Screen (q.2 i) (fun a => sectorWave V n q (Function.update σ i a)) := by
  let f (σ : Spins n) (i : Fin n) (a : Component) (q : PhysicalPolygonRead.Base × Shell n) :=
    sectorWave V n q (Function.update σ i a)
  have hm (σ : Spins n) (i : Fin n) (a : Component) : AEMeasurable (f σ i a)
      ((polygonMeasure P.frame.μ).prod volume) :=
    selectedRealized_joint x (Lp.memLp V) n _
  have hsym (σ : Spins n) (i : Fin n) (a b : Axis) :
      f σ i (tt a b) =ᵐ[(polygonMeasure P.frame.μ).prod volume] f σ i (tt b a) := by
    apply ae_eq_prod_of_slices (hm _ _ _) (hm _ _ _)
    exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
      fun k hk => (hk σ i).1 a b
  have htrace (σ : Spins n) (i : Fin n) :
      (fun q => ∑ a : Axis, f σ i (tt a a) q) =ᵐ[(polygonMeasure P.frame.μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices (Finset.aemeasurable_fun_sum _ fun a _ => hm _ _ _) aemeasurable_const
    exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
      fun k hk => (hk σ i).2.1
  have htrans (σ : Spins n) (i : Fin n) (j : Axis) :
      (fun q => ∑ a : Axis, (q.2 i a : ℂ) * f σ i (tt a j) q)
        =ᵐ[(polygonMeasure P.frame.μ).prod volume] 0 := by
    apply ae_eq_prod_of_slices
      (Finset.aemeasurable_fun_sum _ fun a _ => (?_ : AEMeasurable _ _).mul (hm _ _ _)) aemeasurable_const
    · exact ae_of_all _ fun q => ((selectedRealized x).F.valid n (V q)).2.2.mono
        fun k hk => (hk σ i).2.2 j
    · apply Measurable.aemeasurable
      fun_prop
  have h₁ := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i =>
    ae_all_iff.mpr fun a => ae_all_iff.mpr (hsym σ i a)
  have h₂ := ae_all_iff.mpr fun σ => ae_all_iff.mpr (htrace σ)
  have h₃ := ae_all_iff.mpr fun σ => ae_all_iff.mpr fun i => ae_all_iff.mpr (htrans σ i)
  filter_upwards [h₁, h₂, h₃] with q h₁q h₂q h₃q σ i
  exact ⟨h₁q σ i, h₂q σ i, h₃q σ i⟩

private theorem selected_tail_permute (V : Coefficients P) (n : ℕ) (ρ : Equiv.Perm (Fin n)) :
    ∀ᵐ q : PhysicalPolygonRead.Base × Shell n ∂(polygonMeasure P.frame.μ).prod volume,
      ∀ σ, sectorWave V n (q.1,q.2 ∘ ρ) (σ ∘ ρ) = sectorWave V n q σ := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SFinite (polygonMeasure P.frame.μ) := by unfold polygonMeasure; infer_instance
  apply ae_all_iff.mpr
  intro σ
  have hp := (MeasurePreserving.id (polygonMeasure P.frame.μ)).prod
    (QG.Boson.shell_perm_preserving ρ)
  apply ae_eq_prod_of_slices
    ((selectedRealized_joint x (Lp.memLp V) n (σ ∘ ρ)).comp_quasiMeasurePreserving hp.quasiMeasurePreserving)
    (selectedRealized_joint x (Lp.memLp V) n σ)
  exact ae_of_all _ fun q => (((selectedRealized x).F.valid n (V q)).2.1 ρ).mono
    fun k hk => hk σ

private theorem orderedRow_pull (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    {E : PhysicalPolygonRead.Base × Shell n → Prop}
    (h : ∀ᵐ q ∂(polygonMeasure P.frame.μ).prod volume, E q) :
    ∀ᵐ k ∂volume, k ∈ orderedImage P.polygonChart c odd n →
      (orderedRow P.polygonChart c odd n k).1 ∈ P.polygonChart.domain odd ∧
        E (coordinatesOnly (orderedRow P.polygonChart c odd n k).1,
          (orderedRow P.polygonChart c odd n k).2) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let : SFinite (scalarMeasure odd) := by
    cases odd <;> unfold scalarMeasure <;> dsimp <;> infer_instance
  let : SFinite ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)) := by
    unfold rows
    infer_instance
  have hp := QuasiMeasurePreserving.prodMap (coordinates_restrict_qmp P.polygonChart odd)
    (MeasurePreserving.id (volume : Measure (Shell n))).quasiMeasurePreserving
  have hDom := (Measure.quasiMeasurePreserving_fst (ν := (volume : Measure (Shell n)))
    (μ := (rows P.frame.μ odd).restrict (P.polygonChart.domain odd))).ae
      (ae_restrict_mem (P.polygonChart.measurableDomain odd))
  have hBoth := hDom.and (hp.ae h)
  exact (ae_restrict_iff' (orderedImage_measurable P.polygonChart c odd n)).mp
    ((orderedRow_preserving P.polygonChart c odd n hJ).quasiMeasurePreserving.ae
      ((withDensity_absolutelyContinuous _ _).ae_le hBoth))

private theorem orderedRow_momenta (odd : Bool) (n : ℕ)
    {k : Shell (count odd+n)} (hk : k ∈ orderedImage P.polygonChart c odd n) :
    insertMomenta c odd (P.polygonChart.momenta (orderedRow P.polygonChart c odd n k).1)
      (orderedRow P.polygonChart c odd n k).2 = k := by
  change insertMomenta c odd (P.polygonChart.momenta (P.polygonChart.read odd (splitCoordinates c odd n k).1))
    (splitCoordinates c odd n k).2 = k
  have he : P.polygonChart.momenta (P.polygonChart.read odd (splitCoordinates c odd n k).1) =
      (splitCoordinates c odd n k).1 := P.polygonChart.rightInverse odd hk
  rw [he, insert_splitCoordinates]

private theorem orderedRaw_screen (V : Coefficients P) (z : Slot) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))) :
    ∀ᵐ k : Shell (count odd+n) ∂volume, ∀ σ i, Screen (k i) fun t =>
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V
          (Function.update σ i t)) k := by
  filter_upwards [orderedRow_pull (P := P) odd n hJ (selected_screen V n)] with k hk σ i
  by_cases hm : k ∈ orderedImage P.polygonChart c odd n
  · let a := (orderedRow P.polygonChart c odd n k).1
    let p := (orderedRow P.polygonChart c odd n k).2
    let R (σ : Spins n) := sectorWave V n (coordinatesOnly a,p) σ
    let C := (Real.sqrt (laboratoryWeight P.polygonChart c odd a).toReal : ℂ)⁻¹
    have he : (fun t => orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V
          (Function.update σ i t)) k) =
        fun t => C * (if P.polygonChart.armAt a.shape = arm z then
          (∏ j : Fin (count odd), carrierFibre P.polygonChart odd a j (head (Function.update σ i t) j)) *
            R (tail (Function.update σ i t)) else 0) := by
      funext t
      rw [orderedRaw, ite_eq_left hm]
      change C * polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V
        (Function.update σ i t) (a,p) = _
      exact congrArg (C * ·)
        (polygonCoefficient_product P.polygonChart odd n z (x := selectedRealized x) V a p _)
    rw [he]
    by_cases ha : P.polygonChart.armAt a.shape = arm z
    · simp only [ite_eq_left ha]
      have hK := orderedRow_momenta (P := P) odd n hm
      have hL (j : Fin (count odd)) : Screen (head k j) (carrierFibre P.polygonChart odd a j) := by
        rw [← hK]
        exact carrierFibre_screen P.polygonChart c odd n (hk hm).1 p j
      have hR (σ : Spins n) (j : Fin n) :
          Screen (tail k j) (fun t => R (Function.update σ j t)) := by
        rw [← hK]
        simpa only [tail, insertMomenta, Fin.addCases_right] using (hk hm).2 σ j
      exact QG.Boson.screen_smul C (joined_screen k _ R hL hR σ i)
    · simp only [ite_eq_right ha, mul_zero]
      exact QG.Boson.screen_zero (k i)
  · simp only [orderedRaw, ite_eq_right hm]
    exact QG.Boson.screen_zero (k i)

private theorem splitCoordinates_tailPerm (c : Constants) (odd : Bool) (n : ℕ)
    (ρ : Equiv.Perm (Fin n)) (k : Shell (count odd+n)) :
    splitCoordinates c odd n (k ∘ tailPerm ρ) =
      ((splitCoordinates c odd n k).1, (splitCoordinates c odd n k).2 ∘ ρ) := by
  change (prefixCoordinates c odd (head (k ∘ tailPerm ρ)), tail (k ∘ tailPerm ρ)) =
    (prefixCoordinates c odd (head k), tail k ∘ ρ)
  rw [head_tailPerm, tail_tailPerm]

private theorem orderedRaw_tailPerm (V : Coefficients P) (z : Slot) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))) (ρ : Equiv.Perm (Fin n)) :
    ∀ᵐ k : Shell (count odd+n) ∂volume, ∀ σ,
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V (σ ∘ tailPerm ρ))
        (k ∘ tailPerm ρ) =
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V σ) k := by
  filter_upwards [orderedRow_pull (P := P) odd n hJ (selected_tail_permute V n ρ)] with k hk σ
  have hp := splitCoordinates_tailPerm c odd n ρ k
  have hI : k ∘ tailPerm ρ ∈ orderedImage P.polygonChart c odd n ↔
      k ∈ orderedImage P.polygonChart c odd n := by
    unfold orderedImage
    simp only [mem_preimage, Function.comp_apply, hp]
  have hRow : orderedRow P.polygonChart c odd n (k ∘ tailPerm ρ) =
      ((orderedRow P.polygonChart c odd n k).1, (orderedRow P.polygonChart c odd n k).2 ∘ ρ) := by
    simp only [orderedRow, Function.comp_apply, hp]
    rfl
  by_cases hm : k ∈ orderedImage P.polygonChart c odd n
  · rw [orderedRaw, orderedRaw, ite_eq_left (hI.mpr hm), ite_eq_left hm, hRow]
    let a := (orderedRow P.polygonChart c odd n k).1
    let p := (orderedRow P.polygonChart c odd n k).2
    let C := (Real.sqrt (laboratoryWeight P.polygonChart c odd a).toReal : ℂ)⁻¹
    change C * polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V
        (σ ∘ tailPerm ρ) (a, p ∘ ρ) =
      C * polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V σ (a,p)
    rw [polygonCoefficient_product P.polygonChart odd n z (x := selectedRealized x) V a (p ∘ ρ),
      polygonCoefficient_product P.polygonChart odd n z (x := selectedRealized x) V a p,
      head_tailPerm, tail_tailPerm]
    have he : (selectedRealized x).F.wave n (V (coordinatesOnly a)) (p ∘ ρ) (tail σ ∘ ρ) =
        (selectedRealized x).F.wave n (V (coordinatesOnly a)) p (tail σ) := (hk hm).2 (tail σ)
    rw [he]

  · rw [orderedRaw, orderedRaw, ite_eq_right (mt hI.mp hm), ite_eq_right hm]

private theorem coefficient_memLp (V : Coefficients P) (z : Slot)
    (hfibre : ∀ᵐ q ∂polygonMeasure P.frame.μ, V q ≠ 0 →
      P.polygonChart.armAt q.2.2.2 = arm z ∧
        P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)) (odd : Bool) (n : ℕ)
    (σ : Spins (count odd+n)) :
    MemLp (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V σ) 2
      (rowProduct P.polygonChart odd n) := by
  let : IsProbabilityMeasure P.frame.μ := P.frame.uniform.1
  let A := P.polygonChart
  let X := selectedRealized x
  have hJoint (n : ℕ) (j : Spins n) := selectedRealized_joint x (Lp.memLp V) n j
  have hRows (odd : Bool) (n : ℕ) (σ : Spins (count odd+n)) :=
    polygonCoefficient_aemeasurable A x z (Lp.memLp V) odd (hPole odd) (hSet odd) n σ
  have htot : (∑' n, residualTotal X V n (μ := P.frame.μ)) ≠ ⊤ := by
    rw [residualTotal_tsum_eq X V hJoint]
    change (∫⁻ q, ENNReal.ofReal (‖V q‖ ^ 2) ∂polygonMeasure P.frame.μ) ≠ ⊤
    have hf := ((Lp.memLp V).integrable_norm_pow (by decide : (2 : ℕ) ≠ 0)).hasFiniteIntegral
    unfold HasFiniteIntegral at hf
    simpa only [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)] using hf.ne
  have hBranch : branchTotal A X z V odd n ≠ ⊤ := by
    rw [branchTotal_eq A X z V hJoint hfibre hSet hRows odd n]
    apply ne_top_of_le_ne_top (ENNReal.ne_top_of_tsum_ne_top htot n)
    exact lintegral_mono fun _ => Set.indicator_le_self' (fun _ _ => zero_le) _
  apply (memLp_two_iff_integrable_sq_norm (hRows odd n σ).aestronglyMeasurable).2
  refine ⟨(hRows odd n σ).norm.pow_const _ |>.aestronglyMeasurable, ?_⟩
  have hnorm (a : ℝ) : ‖a ^ 2‖ₑ = ENNReal.ofReal (a ^ 2) := by
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
  unfold HasFiniteIntegral
  simp_rw [hnorm]
  apply lt_top_iff_ne_top.mpr
  apply ne_top_of_le_ne_top hBranch
  exact Finset.single_le_sum (f := fun σ => ∫⁻ p,
      ENNReal.ofReal (‖polygonCoefficient A c odd n (x := X) z V σ p‖^2) ∂rowProduct A odd n)
    (fun _ _ => zero_le) (Finset.mem_univ σ)

/-- The original ordered row construction gives a full carrier for any
square-integrable coefficient with the original scalar fibres and clock screen. -/
theorem orderedCarrier (V : Coefficients P) (z : Slot)
    (hfibre : ∀ᵐ q ∂polygonMeasure P.frame.μ, V q ≠ 0 →
      P.polygonChart.armAt q.2.2.2 = arm z ∧
        P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hClock : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q))
    (hband : ScalarClockBand P.polygonChart)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd))) :
    OrderedCarrier (Admitted P.polygonChart c odd n) (fun k σ =>
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z V σ) k) where
  ordered := ⟨fun σ => orderedRaw_memLp P.polygonChart c odd n _ hJ
    (coefficient_memLp V z hfibre hPole hSet odd n σ), orderedRaw_screen V z odd n hJ⟩
  support := PhysicalPolygonResidualCoefficients.orderedRaw_admitted z hband hClock odd n hJ
  uniquePlacement := fun _ _ π => uniquePlacement P.polygonChart c odd n π
  residualPermute := orderedRaw_tailPerm V z odd n hJ

private theorem rowMask_support {S : Set Four} (hS : MeasurableSet S) (V : Coefficients P) :
    ∀ᵐ a ∂polygonMeasure P.frame.μ,
      PhysicalPolygonRowClosure.rowMaskCLM hS V a ≠ 0 →
        PhysicalPolygonRowClosure.rowMaskCLM hS V a = V a := by
  filter_upwards [PhysicalPolygonRowClosure.rowMaskCLM_ae hS V] with a ha hn
  rw [ha] at hn ⊢
  by_cases h : PhysicalPolygonRead.baseCharge a ∈ S
  · exact ite_eq_left h
  · exact False.elim (hn (ite_eq_right h))

private theorem clockFree_zero : ClockFree x s (0 : x.H.E) := by
  apply (PhysicalPolygonResidualSupport.clockFree_iff_fixed _).mpr
  rw [map_zero]

/-- The same carrier theorem holds for every measurable mask of the
original polygon charge coordinates. -/
theorem orderedCarrier_masked (V : Coefficients P) (z : Slot)
    (hfibre : ∀ᵐ q ∂polygonMeasure P.frame.μ, V q ≠ 0 →
      P.polygonChart.armAt q.2.2.2 = arm z ∧
        P.polygonChart.hasScalarFiber q.1 q.2.1 q.2.2.1 q.2.2.2)
    (hClock : ∀ᵐ q ∂polygonMeasure P.frame.μ, ClockFree x s (V q))
    (hband : ScalarClockBand P.polygonChart)
    (hPole : ∀ odd j, AEMeasurable (fun a : Row => P.polygonChart.pole a.shape j)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    (hSet : ∀ odd, MeasurableSet (branchSet P.polygonChart z odd)) (odd : Bool) (n : ℕ)
    (hJ : AEMeasurable (jacobianWeight P.polygonChart)
      ((rows P.frame.μ odd).restrict (P.polygonChart.domain odd)))
    {S : Set Four} (hS : MeasurableSet S) :
    OrderedCarrier (Admitted P.polygonChart c odd n) (fun k σ =>
      orderedRaw P.polygonChart c odd n
        (polygonCoefficient P.polygonChart c odd n (x := selectedRealized x) z
          (PhysicalPolygonRowClosure.rowMaskCLM hS V) σ) k) := by
  apply orderedCarrier _ z _ _ hband hPole hSet odd n hJ
  · filter_upwards [hfibre, rowMask_support hS V] with q hq hMask hn
    exact hq ((hMask hn) ▸ hn)
  · filter_upwards [hClock, rowMask_support hS V] with q hq hMask
    by_cases h : PhysicalPolygonRowClosure.rowMaskCLM hS V q = 0
    · rw [h]
      exact clockFree_zero
    · rwa [hMask h]


section Opening

open PhysicalOpeningFrames (frameHaar_uniform)
open PhysicalOrderedCoefficientMap (orderedCoefficientMap orderedCoefficientMap_signedSupport
  orderedCoefficientMap_clockFree)
open PhysicalShapeDyads (residueRegions)
open private reserveAllocation from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads
open private patches_disjoint from QG.Scalar.BlackHoles.Microscopic.AngularPacking.PhysicalShapeDyads

variable {copies : ℕ} (D : PhysicalShapeDyads.Family B copies) (q : Fin copies) (l : D.Late)
  (E : PhysicalStationaryOpening.Inputs B l.val.val)
local notation "O" => (PhysicalStationaryOpening.opening D q l E)

private theorem opening_geometry :
    (∀ odd j, AEMeasurable (fun a : Row => (O).polygonChart.pole a.shape j)
      ((rows (O).frame.μ odd).restrict ((O).polygonChart.domain odd))) ∧
    (∀ z odd, MeasurableSet (branchSet (O).polygonChart z odd)) ∧
    (∀ odd, AEMeasurable (jacobianWeight (O).polygonChart)
      ((rows (O).frame.μ odd).restrict ((O).polygonChart.domain odd))) := by
  let d := D.dyad l.val.val.1 l.property
  let key : PhysicalShapeDemand.LiveKey B l.val.val.1 := ⟨l.val,rfl⟩
  let col := PhysicalPolygonDyadColours.colour D.positive l.val.val.1
  let : Countable (PhysicalShapeDemand.LiveKey B l.val.val.1) := d.countable
  let A := PhysicalQuantitativeShapes.allocation d.grid (reserveAllocation d)
    (PhysicalPolygonArmPatches.Allocation.region_subset (residueRegions D.period)
      (col, Arm.live 0, false))
    (PhysicalPolygonArmPatches.Allocation.region_subset (residueRegions D.period)
      (col, Arm.live 0, true))
    (patches_disjoint col)
  exact ⟨fun _ j => (PhysicalPolygonCarrier.pole_measurable A (q,key) (d.window key)
      frameHaar_uniform j).aemeasurable,
    PhysicalPolygonCarrier.branchSet_measurable A (q,key) (d.window key) frameHaar_uniform,
    PhysicalPolygonCarrier.jacobianWeight_aemeasurable A (q,key) (d.window key) frameHaar_uniform⟩

private theorem opening_fibre (G : Feed p O) (z : Slot) (v : x.H.E) :
    ∀ᵐ a ∂polygonMeasure (O).frame.μ, orderedCoefficientMap D q l E G z v a ≠ 0 →
      (O).polygonChart.armAt a.2.2.2 = arm z ∧
        (O).polygonChart.hasScalarFiber a.1 a.2.1 a.2.2.1 a.2.2.2 := by
  let : IsProbabilityMeasure (O).frame.μ := (O).frame.uniform.1
  filter_upwards [orderedCoefficientMap_signedSupport D q l E G z v,
    (Measure.quasiMeasurePreserving_fst (μ := (O).frame.μ)
      (ν := (volume : Measure Space3).prod ((volume : Measure ℝ).prod (volume : Measure Shape41)))).ae
      (O).frame.uniform.2.1] with a ha hg hn
  obtain ⟨hArm, _, hCut, hCoord⟩ := ha.2 hn
  exact ⟨hArm, hCoord _ hCut _ hg⟩

/-- The actual synthesized coefficient gives the literal ordered carrier
in every physical branch and residual sector, under the residual windows. -/
theorem orderedCoefficient_carrier (G : Feed p O) (z : Slot) (v : x.H.E)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C) (odd : Bool) (n : ℕ) :
    OrderedCarrier (Admitted (O).polygonChart c odd n) (fun k σ =>
      orderedRaw (O).polygonChart c odd n
        (polygonCoefficient (O).polygonChart c odd n (x := selectedRealized x) z
          (orderedCoefficientMap D q l E G z v) σ) k) := by
  obtain ⟨hPole, hSet, hJ⟩ := opening_geometry D q l E
  exact orderedCarrier _ z (opening_fibre D q l E G z v)
    (orderedCoefficientMap_clockFree D q l E G z v hw) (D.scalarClockBand frameHaar_uniform q l)
    hPole (hSet z) odd n (hJ odd)

/-- The measurable charge mask gives the same literal ordered carrier on
the original sector, with the selected charge rows retained. -/
theorem orderedCoefficient_masked_carrier (G : Feed p O) (z : Slot) (v : x.H.E)
    (hw : PhysicalPolygonResidualSupport.Windows l.val.val G.bodies.C) (odd : Bool) (n : ℕ)
    {S : Set Four} (hS : MeasurableSet S) :
    OrderedCarrier (Admitted (O).polygonChart c odd n) (fun k σ =>
      orderedRaw (O).polygonChart c odd n
        (polygonCoefficient (O).polygonChart c odd n (x := selectedRealized x) z
          (PhysicalPolygonRowClosure.rowMaskCLM hS (orderedCoefficientMap D q l E G z v)) σ) k) := by
  obtain ⟨hPole, hSet, hJ⟩ := opening_geometry D q l E
  exact orderedCarrier_masked _ z (opening_fibre D q l E G z v)
    (orderedCoefficientMap_clockFree D q l E G z v hw) (D.scalarClockBand frameHaar_uniform q l)
    hPole (hSet z) odd n (hJ odd) hS

end Opening

end QG.Scalar.Microscopic.PhysicalOrderedCarrier
