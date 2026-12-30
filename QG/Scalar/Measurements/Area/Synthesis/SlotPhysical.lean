import QG.Scalar.Measurements.Area.Synthesis.SlotPrice
import QG.Scalar.Measurements.Area.Synthesis.MeshPhysical

/-! The finite-choice column on the actual pulled interval commutant.
The centre, exterior left symbols, and exterior conditional symbols
can use different coordinate families. -/

noncomputable section

open Filter MeasureTheory Set Finset QG.ScalarModel QG.ScalarModel.Null QG.Canonical.Null
open QG.Boson QG.Recognition QG.Scalar.Measurements.Area.Physical
open QG.Scalar.Geometry.NativeCoherentAnalytic
open scoped InnerProductSpace ENNReal

namespace QG.Scalar.Measurements.Area.Synthesis

abbrev SlotMeshLabel (ι : Type) (N k n : ℕ) :=
  (ι → MeshCoordinate N) × SlotChoice k n × Finset (SlotLeg k)

def slotVertexPoint {ι : Type} [Fintype ι] {N k n : ℕ} (U R : ℝ)
    (r s : Fin k → Fin n → ι → ℝ) (ℓ : SlotMeshLabel ι N k n) : ι → ℝ :=
  meshPoint (slotSpacing U R) ℓ.1 +
    ∑ t ∈ ℓ.2.2, slotStep U R • slotDirection r s ℓ.2.1 t

def slotCentreBox {ι : Type} (P : ℝ) : Set (ι → ℝ) :=
  {a | ∀ i, |a i| ≤ P}

theorem slotCentreBox_measurable {ι : Type} [Countable ι] (P : ℝ) :
    MeasurableSet (slotCentreBox (ι := ι) P) := by
  rw [show slotCentreBox (ι := ι) P = ⋂ i, {z | |z i| ≤ P} by ext; simp [slotCentreBox]]
  exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).abs measurable_const

/-- The quantitative derivative and reconstruction bounds at one
Gaussian point in the good event. -/
structure SlotGoodJets {ι : Type} [Fintype ι] {k n : ℕ}
    (U R L B : ℝ) (F : AffineQuadratic (ι → ℝ)) (a : ι → ℝ)
    (r s : Fin k → Fin n → ι → ℝ) (w : Fin k → ℂ)
    (c j : Fin k → Fin n → ℂ) (q : ℂ) : Prop where
  slope : ‖F.slope a‖ ≤ 1/2
  hessian : ‖F.hessian‖ ≤ 1/2
  centre : ‖F.value a‖ ≤ Real.exp (-R/2)
  principal : ∀ i m, ‖j i m‖ ≤ 2
  first : ∀ i m, ‖F.slope a (r i m)‖ ≤ Real.exp (-(U^16*R)/2)
  own : ∀ i m, ‖F.hessian (r i m) (s i m) - j i m‖ ≤ Real.exp (-(U^16*R)/2)
  off : ∀ i m t p, i ≠ t → ∀ b : Bool,
    ‖F.hessian (r i m) (if b then s t p else r t p)‖ ≤ Real.exp (-(U^16*R)/2)
  slots : ∀ i, ‖reconstructedSlot L w c j i‖ ≤ B
  target : ‖q‖ ≤ B
  fit : ∀ i, ‖reconstructedSlot L w c j i - q‖ ≤ Real.exp (-U^4)

private theorem slotChoiceWeight_measurable {κ : Type} {k n : ℕ}
    (L : ℝ) (w₀ : Fin k → (κ → ℝ) → ℂ) (hw : ∀ i, Measurable (w₀ i))
    (c₀ : Fin k → Fin n → ℂ) (ν : SlotChoice k n) :
    Measurable (fun a => slotChoiceWeight L (fun i => w₀ i a) c₀ ν) := by
  unfold slotChoiceWeight
  apply Finset.measurable_prod
  intro i _
  cases hi : ν i with
  | none => simpa only [hi, slotChoiceFactor] using hw i
  | some j => simpa only [hi, slotChoiceFactor] using
      (measurable_const (a := -Complex.I * (L : ℂ) * c₀ i j))

variable {c : Constants} {x : Realized c} {e : QG.Canonical.Background x}
  {H : Harmonics} {I : Band}

/-- The specified coordinates and physical Weyls produce the projected
white monomial with a bounded operator in the pulled interval commutant.
The failure probability pays the full deterministic-label fourth moment. -/
theorem projected_white_monomial_of_physical_slots
    {ι κ : Type} [Fintype ι] [DecidableEq ι] {k n N : ℕ}
    (w : Field x) (B : FlatInverse e H I) (species : Set Species)
    (A : Shear c) (b : WhiteBasis)
    (hBoundary : x.θ.boundary = A.boundary (sectors x.F) b)
    {Y : Profile} (hY : B.Admitted Y) {L U T R C M P B₀ p₄ pTarget D : ℝ}
    (hL : 0 < L) (hU : 16 ≤ U) (hR : 12*U^2 ≤ R) (hC : 16*C ≤ U^7)
    (hk : (k : ℝ) ≤ U) (hB₀ : 1 ≤ B₀) (hBU : B₀ ≤ Real.exp U)
    (hBox : P ≤ slotSpacing U R * N)
    (hN : 2 * (N : ℝ) + 1 ≤ 2*P / slotSpacing U R + 3)
    (u : ι → realFrameSpace) (ex : κ → realFrameSpace)
    (hex : ∀ i Y, chosen species Y → smoothList Y I.range → ⟪ex i, shift (B.test Y)⟫_ℝ = 0)
    (r s : Fin k → Fin n → ι → ℝ) (hr : ∀ i m, ‖r i m‖ ≤ 1) (hs : ∀ i m, ‖s i m‖ ≤ 1)
    (w₀ : Fin k → (κ → ℝ) → ℂ) (hw : ∀ i, Measurable (w₀ i))
    (c₀ : Fin k → Fin n → ℂ) (j₀ : (ℕ → ℝ) → Fin k → Fin n → ℂ)
    (leftBox : Set (κ → ℝ)) (hLeftBox : MeasurableSet leftBox)
    (hLeftCap : ∀ a ∈ leftBox,
      (∏ i, (‖w₀ i a‖ + L * ∑ m, ‖c₀ i m‖)) ≤ Real.exp (C*U^9*R))
    (uU uV corrected : SlotMeshLabel ι N k n → realFrameSpace)
    (Q : SlotMeshLabel ι N k n → WickForm)
    (ψ : SlotMeshLabel ι N k n → (κ → ℝ) → ℂ) (hψ : ∀ ℓ, Measurable (ψ ℓ))
    (F : (ℕ → ℝ) → AffineQuadratic (ι → ℝ))
    (G : Set (ℕ → ℝ)) (hG : MeasurableSet G) :
    let support := whiteVariables b u ⁻¹' slotCentreBox P
    let cells := fun i => meshCell N (slotSpacing U R) (whiteVariables b u) i ∩ support
    let target := whiteMonomialCoordinate b (projectedAmplitude c hY.1 T)
      (projectedAmplitude_valid c hY.1 T) (max 1 (normAmp (B.test Y)))
    let price := Fintype.card ι * (2*P+3+U^16*R/4) + (k : ℝ)*(n+1) +
      (2*k : ℝ) * (Real.log 2 + U^16*R/8) + C*U^9*R
    (∀ ℓ, unitaryOp (pulledWeyl w L (whiteShiftAmplitude (uV ℓ))) ∈
       commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L)) →
    (∀ ℓ, ∀ᵐ y ∂Gaussian.law, y ∈ cells ℓ.1 →
      -whiteLinear b (uU ℓ) y / 2 + ‖uV ℓ‖^2 / 4 ≤ M) →
    (∀ ℓ, ∀ᵐ y ∂Gaussian.law, ψ ℓ (whiteVariables b ex y) =
      conditionalLeftMultiplier A hL b (uU ℓ) (uV ℓ) (corrected ℓ) (Q ℓ) (cells ℓ.1) y) →
    (∀ ℓ, ∀ᵐ y ∂Gaussian.law, conditionalExponent A hL b (uU ℓ) (uV ℓ) (corrected ℓ) (Q ℓ) y =
      (F y).value (slotVertexPoint U R r s ℓ)) →
    (∀ ℓ, ‖uV ℓ - uU ℓ‖^2 / 2 ≤ p₄) →
    (∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ support ∧ whiteVariables b ex y ∈ leftBox ∧
      SlotGoodJets U R L B₀ (F y) (whiteVariables b u y) r s
        (fun i => w₀ i (whiteVariables b ex y)) c₀ (j₀ y) (target y)) →
    (0 ≤ price + M) →
    (Real.log 2 + (price + M) ≤ U^D) →
    (lpNorm (fun y => target y ^ k) 4 Gaussian.law ≤ Real.exp pTarget) →
    (Gaussian.law.real Gᶜ ≤ Real.exp (-4*(Real.log 2 + max pTarget (price + p₄) + U^2 + Real.log 2))) →
    ∃ Q : Op x.H, Q ∈ commutant (pullOp (intervalTransport x L) '' intervalAlgebra w B species L) ∧
      ‖((sectors x.F).gaussian b).symm (sqRep Gaussian.law (fun y => target y ^ k)) - Q x.F.o‖ ≤
        Real.exp (-U^2) ∧ Real.log (1 + ‖Q‖) ≤ U^D := by
  classical
  intro support cells target price hW hCut hRep hExact hFourth hGood hPrice₀ hPrice hTarget hMass
  have hR₁ : 1 ≤ R := by nlinarith only [hR, hU, sq_nonneg (U-16)]
  obtain ⟨hδ, hδ₂, hρ, _, _⟩ := slot_schedule hU hR₁
  let ψLeft (ν : SlotChoice k n) := leftBox.indicator
    (fun a => slotChoiceWeight L (fun i => w₀ i a) c₀ ν)
  have hψLeft (ν : SlotChoice k n) : Measurable (ψLeft ν) :=
    (slotChoiceWeight_measurable L w₀ hw c₀ ν).indicator hLeftBox
  have hCap (ν : SlotChoice k n) (a : κ → ℝ) : ‖ψLeft ν a‖ ≤ Real.exp (C*U^9*R) := by
    dsimp only [ψLeft]
    by_cases ha : a ∈ leftBox
    · rw [indicator_of_mem ha]
      refine (single_le_sum (f := fun ν => ‖slotChoiceWeight L (fun i => w₀ i a) c₀ ν‖)
        (fun j _ => norm_nonneg _) (mem_univ ν)).trans ?_
      exact (slot_choice_abs_sum hL.le _ _).trans_le (hLeftCap a ha)
    · rw [indicator_of_notMem ha, norm_zero]
      positivity
  obtain ⟨Left, hLeft, hLeftNorm, hLeftRead⟩ := mesh_physical_left w B species A (sectors x.F)
    b hBoundary hL ex hex ψLeft hψLeft (fun _ => Real.exp (C*U^9*R))
    (fun _ => (Real.exp_pos _).le) (fun ν => ae_of_all _ (fun y => hCap ν (whiteVariables b ex y)))
  let raw ℓ y := Complex.exp (conditionalExponent A hL b (uU ℓ) (uV ℓ) (corrected ℓ) (Q ℓ) y)
  obtain ⟨Vertex, hVertex, hVertexNorm, hVertexRead, hVertexLp, hVertexFourth⟩ :=
    mesh_physical_vertices w B species A (sectors x.F) b hBoundary hL ex hex uU uV corrected Q
      (fun ℓ => cells ℓ.1) (fun _ => M) hCut ψ hψ hRep hW
  have hGrid := slot_grid_count_le (ι := ι) (by linarith : 0 ≤ R) hN
  have hChoice := slot_choice_count_le k n
  have hStep := (slot_step_count (U := U) (R := R)).le
  have hδ' : slotStep U R ≤ 2 := hδ₂.trans (by norm_num)
  have hNormSum := slot_mesh_sum_budget hδ hδ' (κ := ι → MeshCoordinate N) (fun _ ν => ‖Left ν‖)
    (fun _ _ => Real.exp M) _ _ _ _ _ hGrid hChoice hStep
    (fun _ ν => hLeftNorm ν) (fun _ _ => (Real.exp_pos _).le) (fun _ _ => le_rfl)
  have hNormPrice : Real.log (1 + ∑ i : ι → MeshCoordinate N, ∑ ν : SlotChoice k n,
      ‖Left ν‖ * ((2 / slotStep U R) ^ (slotLegs ν).card * Real.exp M)) ≤ U^D := by
    refine (Real.log_le_log (by positivity) (slot_exp_add_budget ?_ hNormSum)).trans ?_
    · exact Real.one_le_exp_iff.mpr hPrice₀
    · rw [Real.log_exp]
      exact hPrice
  have hFourthSum := slot_mesh_sum_budget hδ hδ' (κ := ι → MeshCoordinate N)
    (fun _ _ => Real.exp (C*U^9*R)) (fun _ _ => Real.exp p₄) _ _ _ _ _
    hGrid hChoice hStep (fun _ _ => le_rfl) (fun _ _ => (Real.exp_pos _).le) (fun _ _ => le_rfl)
  have hFourthPrice : (lpNorm (fun y => target y ^ k) 4 Gaussian.law +
      ∑ i : ι → MeshCoordinate N, ∑ ν : SlotChoice k n,
        Real.exp (C*U^9*R) * ((2 / slotStep U R) ^ (slotLegs ν).card * Real.exp p₄)) ≤
        Real.exp (Real.log 2 + max pTarget (price + p₄)) :=
    slot_exp_add_budget
      (hTarget.trans (Real.exp_le_exp.mpr (le_max_left _ _)))
      (hFourthSum.trans (Real.exp_le_exp.mpr (le_max_right _ _)))
  have hSupport : MeasurableSet support :=
    (slotCentreBox_measurable P).preimage (whiteVariables_measurable b u)
  have hGoodSupport : ∀ᵐ y ∂Gaussian.law, y ∈ G → y ∈ support := by
    filter_upwards [hGood] with y hy hGy
    exact (hy hGy).1
  refine projected_white_monomial_of_gaussian_mesh w B species b hY L U T D k hδ u
    slotLegs (fun _ => Left) (fun i j V => Vertex (i,j,V))
    (fun i j V => raw (i,j,V)) (fun _ ν y => ψLeft ν (whiteVariables b ex y))
    (fun _ _ => Real.exp M) (fun _ _ => Real.exp (C*U^9*R)) (fun _ _ => Real.exp p₄)
    support G hSupport hG hGoodSupport (by positivity) (by positivity)
    (show Real.exp (-U^2) / 2 + Real.exp (-U^2) / 2 ≤ Real.exp (-U^2) by linarith)
    hNormPrice (fun _ => hLeft) (fun i j V _ => hVertex (i,j,V))
    (fun i j V _ => hVertexNorm (i,j,V)) (fun _ => hLeftRead)
    (fun i j V _ => hVertexRead (i,j,V)) (fun _ _ => (Real.exp_pos _).le)
    (fun _ j => ((hψLeft j).comp (whiteVariables_measurable b ex)).aestronglyMeasurable)
    (fun _ j => ae_of_all _ (fun y => hCap j (whiteVariables b ex y)))
    (fun i j V _ => hVertexLp (i,j,V)) ?_ ?_
    (mesh_exceptional_exp_budget hFourthPrice hMass)
  · intro i j V _
    exact (hVertexFourth (i,j,V)).le.trans (Real.exp_le_exp.mpr (hFourth (i,j,V)))
  · intro i
    filter_upwards [ae_all_iff.mpr hExact, hGood] with y hy hyG hGy hyCell
    obtain ⟨hySupport, hyBox, hj⟩ := hyG hGy
    have hClose : ‖meshPoint (slotSpacing U R) i - whiteVariables b u y‖ ≤ slotSpacing U R :=
      meshCell_norm_error hρ hyCell.1 (fun j => (hySupport j).trans hBox)
    have hLocal := slot_gaussian_large_scale_error hU hR hC hk hL.le hB₀ hBU (F y)
      (whiteVariables b u y) (meshPoint (slotSpacing U R) i) r s
      (fun j => w₀ j (whiteVariables b ex y)) (fun _ => target y) c₀ (j₀ y)
      hClose hr hs hj.slope hj.hessian hj.centre hj.principal hj.first hj.own hj.off
      (hLeftCap _ hyBox) hj.slots (fun _ => hj.target) hj.fit
    rw [norm_sub_rev]
    simpa only [raw, hy, ψLeft, indicator_of_mem hyBox, slotVertexPoint,
      prod_const, card_univ, Fintype.card_fin] using hLocal

end QG.Scalar.Measurements.Area.Synthesis
