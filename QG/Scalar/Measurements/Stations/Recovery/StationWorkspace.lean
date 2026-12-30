import QG.Scalar.Measurements.Stations.Recovery.StationInstrumentCost
import QG.Scalar.Measurements.Stations.Recovery.StationWorkspaceSlices

/-! The same finite receiver support is transported by the three actual
decoder maps. The final partial read uses the right slices of that image. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Witness QG.Recognition QG.Canonical QG.Canonical.Stations
open QG.Scalar.Records (postChannel postChannel_pull)
open private stationChannel_mono from QG.Scalar.Measurements.Stations.Recovery.StationReceiverSpace
open private isometry_mono isometry_one from QG.Scalar.Measurements.Stations.Writing.StationFlagPrefix

set_option autoImplicit false

private theorem stationIsometry_projector_comp {H K Z : Hilbert} (U : Iso K Z) (V : Iso H K) :
    isometry U (projector (U.comp V)) = projector V := by
  have h (v : K.E) : (U.comp V).toContinuousLinearMap.adjoint (U v) =
      V.toContinuousLinearMap.adjoint v := by
    apply ext_inner_left ℂ
    intro u
    rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.adjoint_inner_right]
    exact U.inner_map_map (V u) v
  apply ContinuousLinearMap.ext
  intro v
  change U.toContinuousLinearMap.adjoint (U (V ((U.comp V).toContinuousLinearMap.adjoint (U v)))) =
    V (V.toContinuousLinearMap.adjoint v)
  rw [h, adjointIso]

private def stationUndoIso {H K Z : Hilbert} (J : Split H K Z) (U : Unitary K K) : Iso Z Z :=
  (QG.Scalar.Integration.splitUnitary J (LinearIsometryEquiv.refl ℂ H.E) U).toLinearIsometry

private theorem stationUndoOp {H K Z : Hilbert} (J : Split H K Z) (U : Unitary K K) :
    J.right.pull (unitaryOp U) = (stationUndoIso J U).toContinuousLinearMap := by
  apply onTotal (pairTotal J)
  rintro ⟨x,y⟩
  rw [J.second]
  change J.pair x (U y) =
    QG.Scalar.Integration.splitUnitary J (LinearIsometryEquiv.refl ℂ H.E) U (J.pair x y)
  rw [QG.Scalar.Integration.splitUnitary_pair]
  rfl

variable {c : Constants} {x : Realized c} {w : Field x} {S : History → Tangent}
  {e : Canonical.Background x} {b : ℝ} {χ : Test} {H : Harmonics} {P : Prior e χ b H}
  {N : ℕ} {L C : ℝ} {k : Scale N} {A : Slots P k} {C₅ : Encoder} {E : Code k C₅}
  {T : PilotPlan w P N L C} {θ : P.box}

private theorem stationCollected_channel (D : Reader w S A T) (W : Writer w S P A E θ L C)
    (M : Mask) : IsChannel (received D W M) := by
  obtain ⟨J, hJ⟩ := W.initial.1
  let F := postChannel J (postChannel (rotation (W.U (3*L*W.σ)))
    (postChannel W.lab.split.left (postChannel (rotation (x.wait (L*(T.ready-3*W.σ)))) (D.collect M))))
  refine ⟨F, fun B => ?_⟩
  dsimp only [F, postChannel_pull]
  rw [rotationPull, rotationPull, ← hJ]
  rfl

/-- A common support gives all four exact workspace conclusions with
slack equal to the logarithm of the message dimension. -/
theorem stationDecoderWorkspace (D : Reader w S A T)
    (write : ∀ β : P.box, Writer w S P A E β L C)
    (M Q : Mask) (R : ReadDecoder D E M Q) {n : ℕ} (hn : 0 < n)
    (V : Iso (Dits n) D.output) (hV : ∀ β, received D (write β) M (projector V) = 1)
    {bits : ℝ} (hBits : log2 n + log2 (Fintype.card k.Data) ≤ bits) :
    let collect := fun β => received D (write β) M
    let aligned := fun β => collect β ∘ oneKraus (D.record.right.pull (unitaryOp R.undo))
    let finish := fun β => collect β ∘ R.run A.layout
    reachedSpace (P := P) (k := k) aligned bits ∧
    reachedSpace (P := P) (k := k) (fun β => aligned β ∘ isometry R.checked.read) bits ∧
    reachedSpace (P := P) (k := k) finish bits ∧
    reachedSpace (P := P) (k := k) (fun β => finish β ∘ R.checked.split.right.pull) bits := by
  intro collect aligned finish
  let V₁ := (stationUndoIso D.record R.undo).comp V
  let V₂ := R.checked.read.comp V₁
  let V₃ := R.checked.correction.comp V₂
  have h₁ (β : P.box) : aligned β (projector V₁) = 1 := by
    change collect β (oneKraus (D.record.right.pull (unitaryOp R.undo)) (projector V₁)) = 1
    rw [stationUndoOp]
    change collect β (isometry (stationUndoIso D.record R.undo) (projector V₁)) = 1
    rw [stationIsometry_projector_comp]
    exact hV β
  have h₂ (β : P.box) : aligned β (isometry R.checked.read (projector V₂)) = 1 := by
    rw [stationIsometry_projector_comp]
    exact h₁ β
  have h₃ (β : P.box) : finish β (projector V₃) = 1 := by
    change aligned β (isometry R.checked.read (isometry R.checked.correction (projector V₃))) = 1
    rw [stationIsometry_projector_comp]
    exact h₂ β
  have hm : 0 < Fintype.card k.Data := Fintype.card_pos
  have hmR : (0:ℝ) < Fintype.card k.Data := by exact_mod_cast hm
  have hm₁ : (1:ℝ) ≤ Fintype.card k.Data := by exact_mod_cast hm
  have hLogm : 0 ≤ log2 (Fintype.card k.Data) :=
    div_nonneg (Real.log_nonneg hm₁) (Real.log_nonneg (by norm_num))
  have hBits₀ : log2 n ≤ bits := (le_add_of_nonneg_right hLogm).trans hBits
  refine ⟨⟨n, hBits₀, hn, V₁, h₁⟩, ⟨n, hBits₀, hn, V₂, h₂⟩, ⟨n, hBits₀, hn, V₃, h₃⟩, ?_⟩
  obtain ⟨m, hm', hcard, U, hLower, hUpper⟩ :=
    stationWorkspaceSlices hn V₃ R.checked.split (EuclideanSpace.basisFun k.Data ℂ)
  have hLogProd : log2 ((n * Fintype.card k.Data : ℕ) : ℝ) =
      log2 n + log2 (Fintype.card k.Data) := by
    rw [log2, Nat.cast_mul, Real.log_mul (by exact_mod_cast hn.ne') hmR.ne', add_div]
    rfl
  refine ⟨m, (stationSpace_log_mono hm' hcard).trans (hLogProd ▸ hBits), hm', U, fun β => ?_⟩
  obtain ⟨J, hJ⟩ := stationCollected_channel D (write β) M
  have hCollect : Monotone (collect β) := by
    intro X Y h
    change received D (write β) M X ≤ received D (write β) M Y
    rw [hJ, hJ]
    exact stationChannel_mono J h
  have hMono : Monotone (finish β) := by
    intro X Y h
    apply hCollect
    change oneKraus (D.record.right.pull (unitaryOp R.undo))
        (isometry R.checked.read (isometry R.checked.correction X)) ≤
      oneKraus (D.record.right.pull (unitaryOp R.undo))
        (isometry R.checked.read (isometry R.checked.correction Y))
    rw [stationUndoOp]
    exact isometry_mono _ (isometry_mono _ (isometry_mono _ h))
  have hOne : finish β 1 = 1 := by
    change received D (write β) M (oneKraus (D.record.right.pull (unitaryOp R.undo))
      (isometry R.checked.read (isometry R.checked.correction 1))) = 1
    rw [stationUndoOp, isometry_one, isometry_one]
    change received D (write β) M (isometry (stationUndoIso D.record R.undo) 1) = 1
    rw [isometry_one, hJ, J.total]
  change finish β (R.checked.split.right.pull (projector U)) = 1
  exact le_antisymm ((hMono hUpper).trans_eq hOne) ((h₃ β).symm.trans_le (hMono hLower))

/-- Fill the four workspace clauses from one actual receiver prefix space
per disk and a budget for its right Schmidt slices. -/
theorem stationInstallation_workspace (U : Installation w S P k E L C)
    (hReceiver : ∀ d, ∃ n : ℕ, log2 n + log2 (Fintype.card k.Data) ≤ C*(N:ℝ)^3 ∧ 0 < n ∧
      ∃ V : Iso (Dits n) (U.get d).output, ∀ β M, (U.pilot d).disk ∈ M →
        ∀ t ∈ Icc (L*(U.pilot d).finish) (L*P.time),
          receivedAt (U.get d) (U.write β) M t (projector V) = 1) :
    ∀ d M Q hd hs hc,
      let R := U.decode d M Q hd hs hc
      let bits := C*(N:ℝ)^3
      let collect := fun β => received (U.get d) (U.write β) M
      let aligned := fun β => collect β ∘ oneKraus ((U.get d).record.right.pull (unitaryOp R.undo))
      let finish := fun β => collect β ∘ R.run U.ports.layout
      reachedSpace (P := P) (k := k) aligned bits ∧
      reachedSpace (P := P) (k := k) (fun β => aligned β ∘ isometry R.checked.read) bits ∧
      reachedSpace (P := P) (k := k) finish bits ∧
      reachedSpace (P := P) (k := k) (fun β => finish β ∘ R.checked.split.right.pull) bits := by
  intro d M Q hd hs hc
  obtain ⟨n, hBits, hn, V, hV⟩ := hReceiver d
  apply stationDecoderWorkspace (U.get d) U.write M Q (U.decode d M Q hd hs hc) hn V _ hBits
  intro β
  rw [← receivedAt_final]
  exact hV β M hd _ (stationReader_terminal_mem (U.get d))

end QG.Scalar.Measurements.Stations
