import QG.Scalar.BlackHoles.Records.Outgoing.PostdriveContactResidual
import QG.Scalar.BlackHoles.Records.OpticalTransport.FreshCountExactPulses

/-! Exact transport between literal active sampled emit blocks. -/

noncomputable section
open Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven Recognition
open QG.Canonical.BH.Driven QG.Canonical.RelayBank

open private installedContactUnitary installedContactUnitary_apply
  from QG.Scalar.BlackHoles.Records.Outgoing.PostdriveBodyContact
open private emitted_at_total write_at write_twice
  from QG.Scalar.BlackHoles.Records.Outgoing.SampledContactGate

variable {c : Constants} {x : Realized c} {F : Barrier} {d : Mesh} {R : ℝ} {s₀ : ℕ}
  {t : Schedule F d R s₀} {E : Base x d R} {f : Factors x} {b : Radius}
  {p : Body.Calibration b} {M : Body.Assignment f p} {C δ : ℝ}
  {G : Housing M d R s₀ C δ} {T : Ports E t} {H : HousingTensor G} {P : PortBank T}

abbrev ContactBlockIndex (u : t.Port) (a label : ℕ) :=
  Fin (stored d R a (t.freq u) label + 1)

/-- The literal housed field, armed bit and stock occupation on a selected
active contact row. Only the other stock slots and the three spectators
vary between copies of this block. -/
def contactBlockColumn (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (number : PortOccupations t)
    (soft : H.modes.E) (rest : P.spectators.E) (rotor : E.frame.body.E)
    (k : ContactBlockIndex u a label) : JointColumn H P :=
  ⟨some (contactRowLevel u ha hl k), true, number.write u 0 k.val, soft, rest, rotor⟩

/-- The literal nonzero-occupation emit comparison uses these same rows. -/
theorem bodyContactRow_eq_contactBlockColumn (u : t.Port) (j : JointColumn H P)
    (r : LevelIndex d R s₀) (hj : j.armed = true)
    (ha : r.1.val + t.freq u * j.number u 0 ≤ s₀) (k : ContactBlockIndex u _ r.2.val) :
    bodyContactRow u j r ha k = contactBlockColumn u ha
      (contact_input_occupation (m := j.number u 0) (contact_freq_pos t u) r.2.isLt).1
      j.number j.soft j.rest j.rotor k := by
  cases j
  simp_all [bodyContactRow, contactBlockColumn]

private theorem contactBlockColumn_total (u : t.Port) {a label : ℕ}
    (ha : a ≤ s₀) (hl : label < D d R a) (k : ContactBlockIndex u a label) :
    (contactRowLevel u ha hl k).1.val + t.freq u * k.val = a := by
  have hk := ((contact_occupation_iff (contact_freq_pos t u) hl).mp (Nat.le_of_lt_succ k.isLt)).1
  change a - t.freq u * k.val + t.freq u * k.val = a
  rw [Nat.mul_comm (t.freq u), Nat.sub_add_cancel hk]

/-- The installed gate has exactly the same matrix on every copy of the
active block with the given total and label. -/
theorem installedContactUnitary_contactBlockColumn (hR : 0 < R) (u : t.Port) (draw : Draw t)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a) (number : PortOccupations t)
    (soft : H.modes.E) (rest : P.spectators.E) (rotor : E.frame.body.E)
    (k : ContactBlockIndex u a label) :
    let row := contactBlockColumn u ha hl number soft rest rotor
    installedContactUnitary (H := H) (P := P) hR u draw (row k).vector =
      ∑ j, drivenContactBlock t u draw a label j k • (row j).vector := by
  dsimp only
  rw [installedContactUnitary_apply]
  let row := contactBlockColumn u ha hl number soft rest rotor
  rw [emitted_at_total u draw (row k) (contactRowLevel u ha hl k) rfl rfl
    (by change (contactRowLevel u ha hl k).1.val + t.freq u * (number.write u 0 k.val) u 0 = a
        rw [write_at, contactBlockColumn_total]) ha hl rfl k (write_at number u k.val)]
  apply Finset.sum_congr rfl
  intro j _
  simp only [row, contactBlockColumn, write_twice]

private theorem map_row_span {K : Hilbert} {ι : Type*} [Fintype ι] (L : Op K)
    (a b : ι → K.E) (hL : ∀ i, L (a i) ∈ Submodule.span ℂ (range b))
    {v : K.E} (hv : v ∈ Submodule.span ℂ (range a)) :
    L v ∈ Submodule.span ℂ (range b) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hv
  rw [map_sum]
  simp only [map_smul]
  exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hL i))

private theorem finite_span_projection_commute {K : Hilbert} {ι : Type*} [Fintype ι]
    (U : Unitary K K) (row : ι → K.E)
    (hU : ∀ i, U (row i) ∈ Submodule.span ℂ (range row)) :
    let S := Submodule.span ℂ (range row)
    letI : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range row)
    letI : CompleteSpace S := FiniteDimensional.complete ℂ S
    Commute S.starProjection (unitaryOp U) := by
  let S := Submodule.span ℂ (range row)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range row)
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  change Commute S.starProjection (unitaryOp U)
  have hm (v : K.E) (hv : v ∈ S) : U v ∈ S := map_row_span (unitaryOp U) row row hU hv
  let T := (unitaryOp U).toLinearMap.restrict (fun v hv => hm v hv)
  have hs : Function.Surjective T := LinearMap.injective_iff_surjective.mp
    (fun a b h => Subtype.ext (U.injective (congrArg Subtype.val h)))
  apply ContinuousLinearMap.ext
  intro v
  change S.starProjection (U v) = U (S.starProjection v)
  apply S.eq_starProjection_of_mem_orthogonal
  · exact hm _ (S.orthogonalProjectionOnto v).property
  · rw [← U.map_sub]
    let w := v - S.starProjection v
    have hw : w ∈ Sᗮ := S.sub_starProjection_mem_orthogonal v
    apply (S.mem_orthogonal' (U w)).mpr
    intro z hz
    obtain ⟨a, ha⟩ := hs ⟨z, hz⟩
    have he : U (a : K.E) = z := congrArg Subtype.val ha
    rw [← he, U.inner_map_map]
    exact (S.mem_orthogonal' w).mp hw a a.property

private theorem commute_with_pulse {K : Hilbert} (U : Unitary K K) (L : Op K)
    (hL : Commute L (unitaryOp U)) {a b : ℝ} (hab : a < b) {φ : ℝ → ℝ}
    (hφ : smoothDensity φ a b) (q : ℝ) :
    Commute L ((positivePulse U hab φ hφ).op q) := by
  have hi : Commute L (unitaryOp U).adjoint := by
    rw [show (unitaryOp U).adjoint = unitaryOp U.symm from U.adjoint_eq_symm]
    apply ContinuousLinearMap.ext
    intro v
    change L (U.symm v) = U.symm (L v)
    apply U.injective
    have hh := DFunLike.congr_fun hL.eq (U.symm v)
    change L (U (U.symm v)) = U (L (U.symm v)) at hh
    simpa only [LinearIsometryEquiv.apply_symm_apply] using hh.symm
  have hmem := positivePulse_op_mem_generated U (A := {unitaryOp U}) (mem_singleton _) hab φ hφ q
  apply (hmem L ?_).symm
  rintro S (hS | ⟨B, hB, rfl⟩)
  · rwa [mem_singleton_iff.mp hS]
  · rwa [mem_singleton_iff.mp hB]

/-- A bounded operator taking every literal row to the corresponding row
of another copy intertwines the exact contact gate and all positive pulse
generators on the source span, including zero spectators. -/
theorem contactBlock_transport (hR : 0 < R) (u : t.Port) (draw : Draw t)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number number' : PortOccupations t) (soft soft' : H.modes.E)
    (rest rest' : P.spectators.E) (rotor : E.frame.body.E) (L : Op E.kit.H)
    (hL : ∀ k, L (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl number' soft' rest' rotor k).vector) :
    let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
    let row' := fun k => (contactBlockColumn u ha hl number' soft' rest' rotor k).vector
    let U := installedContactUnitary (H := H) (P := P) hR u draw
    let g := installedContactPulse (H := H) (P := P) hR u draw
    ∀ v ∈ Submodule.span ℂ (range row),
      L v ∈ Submodule.span ℂ (range row') ∧
      L (U v) = U (L v) ∧
      ∀ q, g.op q v ∈ Submodule.span ℂ (range row) ∧ L (g.op q v) = g.op q (L v) := by
  dsimp only
  let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
  let row' := fun k => (contactBlockColumn u ha hl number' soft' rest' rotor k).vector
  let U := installedContactUnitary (H := H) (P := P) hR u draw
  let g := installedContactPulse (H := H) (P := P) hR u draw
  let S := Submodule.span ℂ (range row)
  let : FiniteDimensional ℂ S := FiniteDimensional.span_of_finite ℂ (finite_range row)
  let : CompleteSpace S := FiniteDimensional.complete ℂ S
  have hL' (k : ContactBlockIndex u a label) : L (row k) = row' k := hL k
  have hMat k : U (row k) = ∑ j, drivenContactBlock t u draw a label j k • row j :=
    installedContactUnitary_contactBlockColumn hR u draw ha hl number soft rest rotor k
  have hMat' k : U (row' k) = ∑ j, drivenContactBlock t u draw a label j k • row' j :=
    installedContactUnitary_contactBlockColumn hR u draw ha hl number' soft' rest' rotor k
  have hU k : U (row k) ∈ S := by
    rw [hMat]
    exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i)))
  have hcomm (v : E.kit.H.E) (hv : v ∈ S) : L (U v) = U (L v) := by
    have hspan : S ≤ (L * unitaryOp U - unitaryOp U * L).ker := by
      apply Submodule.span_le.mpr
      rintro _ ⟨k, rfl⟩
      change L (U (row k)) - U (L (row k)) = 0
      rw [hMat, hL', hMat', map_sum]
      simp only [map_smul, hL', sub_self]
    exact sub_eq_zero.mp (hspan hv)
  let P₀ := S.starProjection
  have hp : Commute P₀ (unitaryOp U) := finite_span_projection_commute U row hU
  have hLP : Commute (L * P₀) (unitaryOp U) := by
    apply ContinuousLinearMap.ext
    intro v
    change L (P₀ (U v)) = U (L (P₀ v))
    rw [show P₀ (U v) = U (P₀ v) from DFunLike.congr_fun hp.eq v]
    exact hcomm _ (S.orthogonalProjectionOnto v).property
  intro v hv
  have hvS : v ∈ S := hv
  refine ⟨map_row_span L row row' (fun i => by rw [hL']; exact Submodule.subset_span (mem_range_self i)) hv,
    hcomm v hvS, fun q => ?_⟩
  have hPg : Commute P₀ (g.op q) := commute_with_pulse U P₀ hp
    (contactMiddle_lt_date t hR u) (contactEnvelope_smoothDensity _) q
  have hLPg : Commute (L * P₀) (g.op q) := commute_with_pulse U (L * P₀) hLP
    (contactMiddle_lt_date t hR u) (contactEnvelope_smoothDensity _) q
  have hfix : P₀ v = v := S.starProjection_eq_self_iff.mpr hvS
  have hout : P₀ (g.op q v) = g.op q v := by
    change (P₀ * g.op q) v = _
    rw [hPg.eq]
    change g.op q (P₀ v) = _
    rw [hfix]
  refine ⟨S.starProjection_eq_self_iff.mp hout, ?_⟩
  have he := DFunLike.congr_fun hLPg.eq v
  change L (P₀ (g.op q v)) = g.op q (L (P₀ v)) at he
  rwa [hout, hfix] at he

/-- The positive-swap generator maps into the sum of the source and target
spans and intertwines the sampled contact generator on the source span. -/
theorem contactBlock_swap_transport (hR : 0 < R) (u : t.Port) (draw : Draw t)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number number' : PortOccupations t) (soft soft' : H.modes.E)
    (rest rest' : P.spectators.E) (rotor : E.frame.body.E) (g : Pulse E.kit.H)
    (hg : positiveSwap g) (q : ℝ)
    (hL : ∀ k, g.applied q (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl number' soft' rest' rotor k).vector) :
    let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
    let row' := fun k => (contactBlockColumn u ha hl number' soft' rest' rotor k).vector
    let emit := installedContactPulse (H := H) (P := P) hR u draw
    ∀ v ∈ Submodule.span ℂ (range row),
      g.op q v ∈ Submodule.span ℂ (range row) ⊔ Submodule.span ℂ (range row') ∧
      ∀ s, g.op q (emit.op s v) = emit.op s (g.op q v) := by
  dsimp only
  intro v hv
  obtain ⟨hout, _, hc⟩ := contactBlock_transport hR u draw ha hl number number' soft soft'
    rest rest' rotor (g.applied q) hL v hv
  constructor
  · rw [hg]
    change (Real.pi / 2 * g.shape q) • (v - g.applied q v) ∈ _
    exact Submodule.smul_mem _ _
      (Submodule.sub_mem _ (Submodule.mem_sup_left hv) (Submodule.mem_sup_right hout))
  · intro s
    rw [hg]
    let L := (installedContactPulse (H := H) (P := P) hR u draw).op s
    let e := Real.pi / 2 * g.shape q
    change e • (L v - g.applied q (L v)) = L (e • (v - g.applied q v))
    rw [show L (e • (v - g.applied q v)) = e • L (v - g.applied q v) from
      (L.restrictScalars ℝ).map_smul _ _, map_sub, (hc s).2]

/-- If a guarded exchange transports the same two literal copies in
both directions, their sum is invariant and the generators commute there. -/
theorem contactBlock_swap_invariant (hR : 0 < R) (u : t.Port) (draw : Draw t)
    {a label : ℕ} (ha : a ≤ s₀) (hl : label < D d R a)
    (number number' : PortOccupations t) (soft soft' : H.modes.E)
    (rest rest' : P.spectators.E) (rotor : E.frame.body.E) (g : Pulse E.kit.H)
    (hg : positiveSwap g) (q : ℝ)
    (hL : ∀ k, g.applied q (contactBlockColumn u ha hl number soft rest rotor k).vector =
      (contactBlockColumn u ha hl number' soft' rest' rotor k).vector)
    (hR' : ∀ k, g.applied q (contactBlockColumn u ha hl number' soft' rest' rotor k).vector =
      (contactBlockColumn u ha hl number soft rest rotor k).vector) :
    let row := fun k => (contactBlockColumn u ha hl number soft rest rotor k).vector
    let row' := fun k => (contactBlockColumn u ha hl number' soft' rest' rotor k).vector
    let S := Submodule.span ℂ (range row) ⊔ Submodule.span ℂ (range row')
    let emit := installedContactPulse (H := H) (P := P) hR u draw
    ∀ v ∈ S, g.op q v ∈ S ∧ ∀ s, g.op q (emit.op s v) = emit.op s (g.op q v) := by
  dsimp only
  intro v hv
  obtain ⟨w, hw, w', hw', rfl⟩ := Submodule.mem_sup.mp hv
  obtain ⟨h₁, h₂⟩ := contactBlock_swap_transport hR u draw ha hl number number' soft soft' rest rest'
    rotor g hg q hL w hw
  obtain ⟨h₃, h₄⟩ := contactBlock_swap_transport hR u draw ha hl number' number soft' soft rest' rest
    rotor g hg q hR' w' hw'
  refine ⟨?_, fun s => ?_⟩
  · rw [map_add]
    rw [sup_comm] at h₃
    exact Submodule.add_mem _ h₁ h₃
  · simp only [map_add, h₂, h₄]

end QG.Scalar.Records
