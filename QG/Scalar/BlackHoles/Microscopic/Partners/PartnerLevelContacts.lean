import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelFrame

/-! Assemble the partner frames over strictly separated source prices. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical ComplexConjugate InnerProductSpace Matrix

namespace QG.Scalar.Microscopic

open private unitary_decEq_congr from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryGates
open private partnerSlotColumn_orthogonal partnerContactUnitary_inner from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerContact
open private partnerLevelVacuum_injective from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerLevelFrame

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {g : Gates F d}
variable {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
variable {P : PartnerPorts.Data x H F d D}

/-- The finite matrix at one source level, indexed by incoming vacuum
rows and by the active outgoing edges with their carried labels. -/
structure PartnerLevelGate (P : PartnerPorts.Data x H F d D) (g : Gates F d) (m : ℕ) where
  Out : Type
  finite : Fintype Out
  output : Out ↪ PartnerOutputIndex P m
  nonempty : ∀ j, (output j).edge.word.val ≠ 0
  active : ∀ j, ∃ k : Fin (dimension d m), g.C (output j).edge.address (m,k.val,0) ≠ 0
  gate : Matrix (PartnerLevelRows d D m ⊕ Out) (PartnerLevelRows d D m ⊕ Out) ℂ
  unitary : let _ := finite; gate ∈ Matrix.unitaryGroup (PartnerLevelRows d D m ⊕ Out) ℂ
  symmetric : gateᵀ = gate

private structure ChargedFrame (d : Mesh s) (D : PartnerFrame.Data s μ) (p : ℝ) where
  Index : Type
  finite : Fintype Index
  coordinates : Index → PartnerSlotIndex d D →₀ ℂ
  price : ∀ i j, j ∈ (coordinates i).support → (partnerSlotAddress j).price = p
  real : ∀ i j, conj (coordinates i j) = coordinates i j
  gram : let _ := finite; (partnerFrameMatrix coordinates)ᴴ * partnerFrameMatrix coordinates = 1
  gate : Matrix Index Index ℂ
  unitary : let _ := finite; gate ∈ Matrix.unitaryGroup Index ℂ
  symmetric : gateᵀ = gate

private def emptyChargedFrame (p : ℝ) : ChargedFrame d D p where
  Index := Fin 0
  finite := inferInstance
  coordinates := Fin.elim0
  price i := i.elim0
  real i := i.elim0
  gram := Subsingleton.elim _ _
  gate := 1
  unitary := by
    have h : (1 : Matrix (Fin 0) (Fin 0) ℂ) ∈ Matrix.unitaryGroup (Fin 0) ℂ := one_mem _
    convert h using 1
    exact unitary_decEq_congr _ _ _
  symmetric := Matrix.transpose_one

variable (Y : Walk x H g) (hs : 0 < spacing s) (v₀ : Y.slot.rem.E)
variable (hv₀ : Y.slot.V PartnerWalk.vacuumWord v₀ = x.F.o)
variable (hreal : ∀ a w, conj (P.angle a w) = P.angle a w)
variable (L : ∀ m, PartnerLevelGate P g m)

private def levelChargedFrame (m : ℕ) {p : ℝ} (hp : PartnerWalk.levelPrice d m = p) :
    ChargedFrame d D p where
  Index := PartnerLevelRows d D m ⊕ (L m).Out
  finite := by let _ := (L m).finite; infer_instance
  coordinates := partnerLevelFrame (L m).output hs
  price i j hj := (partnerLevelFrame_price (L m).output hs (L m).active i j hj).trans hp
  real := partnerLevelFrame_real (L m).output hs hreal
  gram := by
    let _ := (L m).finite
    exact partnerLevelFrame_gram Y _ hs (L m).nonempty v₀ hv₀
  gate := (L m).gate
  unitary := by
    let _ := (L m).finite
    have h := (L m).unitary
    convert h using 1
  symmetric := (L m).symmetric

private def chargedFrameAt (p : ℝ) : ChargedFrame d D p :=
  if h : ∃ m, PartnerWalk.levelPrice d m = p then
    levelChargedFrame Y hs v₀ hv₀ hreal L h.choose h.choose_spec
  else emptyChargedFrame p

private theorem chargedFrameAt_level (m : ℕ) :
    chargedFrameAt Y hs v₀ hv₀ hreal L (PartnerWalk.levelPrice d m) =
      levelChargedFrame Y hs v₀ hv₀ hreal L m rfl := by
  have h : ∃ n, PartnerWalk.levelPrice d n = PartnerWalk.levelPrice d m := ⟨m,rfl⟩
  have he : h.choose = m := (partnerLevelPrice_strictMono (d := d) hs).injective h.choose_spec
  rw [chargedFrameAt, dite_eq_left h]
  congr 1

/-- The symmetric unitary blocks are installed at their exact
augmented prices using the full legal address decomposition. -/
def partnerLevelContactFrames : PartnerContactFrames d D where
  Index p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).Index
  finite p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).finite
  coordinates p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).coordinates
  price p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).price
  real p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).real
  gram p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).gram
  gate p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).gate
  unitary p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).unitary
  symmetric p := (chargedFrameAt Y hs v₀ hv₀ hreal L p).symmetric

private theorem action_on_levelFrame (m : ℕ)
    (i : PartnerLevelRows d D m ⊕ (L m).Out) (v : Y.slot.rem.E) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    let _ := (L m).finite
    partnerContactUnitary Y B.toBlocks.toMatrix
      (Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
        (partnerLevelFrame (L m).output hs i)) =
      ∑ j, (L m).gate j i • Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
        (partnerLevelFrame (L m).output hs j) := by
  dsimp only
  let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
  let p := PartnerWalk.levelPrice d m
  have h (A : ChargedFrame d D p) (hA : chargedFrameAt Y hs v₀ hv₀ hreal L p = A) :
      ∀ i : A.Index, let _ := A.finite
        partnerContactUnitary Y B.toBlocks.toMatrix
          (Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v) (A.coordinates i)) =
        ∑ j, A.gate j i • Finsupp.linearCombination ℂ (fun k => partnerSlotColumn Y k v)
          (A.coordinates j) := by
    subst A
    exact fun j => B.contact_frame_action Y p j v
  exact h _ (chargedFrameAt_level Y hs v₀ hv₀ hreal L m) i

/-- Contact on each incoming spectator column is the exact vacuum
part plus the finite sum of the physical outgoing columns. -/
theorem partnerLevelContact_vacuum_action (m : ℕ) (i : PartnerLevelRows d D m) (v : Y.slot.rem.E) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    let _ := (L m).finite
    partnerContactUnitary Y B.toBlocks.toMatrix (partnerSlotColumn Y (partnerLevelVacuum i) v) =
      (∑ j : PartnerLevelRows d D m, (L m).gate (.inl j) (.inl i) •
        partnerSlotColumn Y (partnerLevelVacuum j) v) +
      ∑ j : (L m).Out, (L m).gate (.inr j) (.inl i) •
        PartnerWalk.output Y P (partnerBody x d D) m ((L m).output j).carried
          ((L m).output j).edge v := by
  let _ := (L m).finite
  have h := action_on_levelFrame Y hs v₀ hv₀ hreal L m (.inl i) v
  dsimp only at h
  simpa only [Fintype.sum_sum_type, partnerLevelFrame_vacuum Y (L m).output hs,
    partnerLevelFrame_output Y (L m).output hs v₀ hv₀] using h

theorem partnerLevelContact_vacuum_read (m : ℕ) (i j : PartnerLevelRows d D m) :
    let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
    B.toBlocks.entry (partnerSlotAddress (partnerLevelVacuum i))
      (partnerSlotAddress (partnerLevelVacuum j)) = (L m).gate (.inl i) (.inl j) := by
  let B := partnerLevelContactFrames Y hs v₀ hv₀ hreal L
  let _ := (L m).finite
  have hv : ⟪v₀,v₀⟫_ℂ = 1 := by
    rw [← (Y.slot.V PartnerWalk.vacuumWord).inner_map_map, hv₀, QG.Boson.vacuum_unit]
  have h := partnerContactUnitary_inner Y B.toBlocks.toMatrix
    (partnerLevelVacuum i) (partnerLevelVacuum j) v₀ v₀
  rw [hv, mul_one] at h
  change B.toBlocks.toMatrix.entry _ _ = _
  rw [← h, partnerLevelContact_vacuum_action Y hs v₀ hv₀ hreal L m j v₀]
  simp only [inner_add_right, inner_sum, inner_smul_right]
  have hout (k : (L m).Out) :
      ⟪partnerSlotColumn Y (partnerLevelVacuum i) v₀,
        PartnerWalk.output Y P (partnerBody x d D) m ((L m).output k).carried
          ((L m).output k).edge v₀⟫_ℂ = 0 :=
    partnerLevelFrame_output_vacuum_inner Y (L m).output hs (L m).nonempty v₀ hv₀ v₀ v₀ i k
  simp_rw [hout, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single i]
  · rw [LinearIsometry.inner_map_map, hv, mul_one]
  · intro k _ hk
    have hne : partnerLevelVacuum i ≠ partnerLevelVacuum k := fun h' =>
      hk (partnerLevelVacuum_injective h'.symm)
    rw [partnerSlotColumn_orthogonal Y hne v₀ v₀, mul_zero]
  · simp

end QG.Scalar.Microscopic
