import QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryMean
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerControlledSplit
import QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryGrid
import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorInstalled
import QG.Witness.Split

/-! The canonical history columns on the installed stationary visit walk. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical QG.Recognition QG.Boson
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic

open private portBand_apart from QG.Scalar.BlackHoles.Microscopic.Partners.PhysicalPartnerHistoryMean
open private phase_eigenProjection from QG.Scalar.BlackHoles.Microscopic.Partners.PartnerHistoryGrid

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
variable {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3}
variable {D : PartnerFrame.Data s μ} (P : PartnerPorts.Data x H F d D)

private def historyVisitWord (u : IdleLaw.Word) : VisitSlotWord :=
  if h : ∀ i ∈ u.support, 0 < i.2 then ⟨u, h⟩ else ⟨0, by simp⟩

private theorem historyVisitWord_val {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) {k : ℕ} (hk : k < N) :
    (historyVisitWord (u k)).val = u k :=
  congrArg Subtype.val (dite_eq_left fun i hi => (hu k hk i hi).1)

private theorem historyVisitWord_disjoint {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) (k : ℕ) (hk : k < N) :
    PartnerWalk.disjointLines P (historyVisitWord (u k)).val := by
  rw [historyVisitWord_val P hu hk]
  intro i hi l hl
  exact portBand_apart (d := d) P.spacingPositive (fun h => (hu k hk i hi).2 (h.symm ▸ hl))

private theorem historyVisitWord_price {N : ℕ} {u : ℕ → IdleLaw.Word}
    (hu : PartnerHistory.Separated P N u) :
    PartnerHistory.price d N (fun k => (historyVisitWord (u k)).val) = PartnerHistory.price d N u := by
  unfold PartnerHistory.price
  congr 1
  exact Finset.sum_congr rfl fun k hk => congrArg (fun v => IdleLaw.mass s (index v))
    (historyVisitWord_val P hu (Finset.mem_range.mp hk))

private theorem visitGridPhase_empty (x : Realized c) (d : Mesh s) (t : ℝ) (v : x.H.E) :
    (visitGridEnergy x d).bounded (forward 1 t) (visitEmpty d x.H v) =
      visitEmpty d x.H ((gridFieldEnergy x s).bounded (forward 1 t) v) := by
  have htotal : Total (fun f : ValidAmp => x.F.expVec f.val) := by
    rw [totalSpan, coherent_range]
    exact x.F.total
  have h := onTotal htotal
    (T := ((visitGridEnergy x d).bounded (forward 1 t)).comp (visitEmpty d x.H).toContinuousLinearMap)
    (U := (visitEmpty d x.H).toContinuousLinearMap.comp ((gridFieldEnergy x s).bounded (forward 1 t)))
    (fun ⟨f, hf⟩ => by
      change (visitGridEnergy x d).bounded (forward 1 t) (visitEmpty d x.H (x.F.expVec f)) =
        visitEmpty d x.H ((gridFieldEnergy x s).bounded (forward 1 t) (x.F.expVec f))
      rw [gridFieldEnergy_exp x t hf]
      have hz : forward 1 t (IdleLaw.mass s 0) = 1 := by simp [forward, IdleLaw.mass]
      simpa only [visitEmpty, hz, one_smul] using
        visitGridEnergy_bounded x d 0 ⟨0, by simp [visit_dimension_zero]⟩ f hf t)
  exact DFunLike.congr_fun h v

/-- The empty-body embedding preserves the field's rounded energy atom. -/
theorem visitGridEnergy_empty_atom (x : Realized c) (d : Mesh s) {p : ℝ} {v : x.H.E}
    (hv : (gridFieldEnergy x s).P {p} v = v) :
    (visitGridEnergy x d).P {p} (visitEmpty d x.H v) = visitEmpty d x.H v := by
  apply phase_eigenProjection
  intro t
  have hae : ∀ᵐ e ∂(gridFieldEnergy x s).law v, e = p := by
    rw [← hv, projLaw _ (measurableSet_singleton _)]
    exact ae_restrict_mem (measurableSet_singleton _)
  have hp : (gridFieldEnergy x s).bounded (forward 1 t) v = forward 1 t p • v := by
    apply QG.Spectral.graphUnique (QG.Spectral.graphBounded _ (forwardBB 1 t) v)
    apply (QG.Spectral.graphCongr _ (forwardBB 1 t).1 measurable_const
      (hae.mono fun e he => congrArg (forward 1 t) he)).mpr
    exact QG.Spectral.graphConst _ v _
  rw [visitGridPhase_empty x d t v, hp, map_smul]

variable {K : Hilbert} (J : Split x.H x.H K)

/-- The literal history on a physical visit walk with its controlled
frequency split. All separated words are interpreted on their timed slots. -/
def physicalPartnerHistoryData (hs : 0 < spacing s) (g : Gates F d)
    (decay : ∀ m > 0, Tendsto (fun n : ℕ => ‖visitVacuumMatrix d g m ^ n‖) atTop (𝓝 0)) :
    PartnerHistory.Data (physicalWalk x H d hs g decay) (physicalPartnerSplit P J) where
  ordinary N u := physicalHistory x H d P.spacingPositive N (historyVisitWord ∘ u)
  ordinaryExpansion N u hu f hf := by
    rw [physicalHistory_coherent x H d P.spacingPositive N _ f hf]
    unfold PartnerHistory.ordinaryOverlap
    exact Finset.prod_congr rfl fun k hk =>
      congrArg (fun w => conj (PartnerPorts.wordOverlap c H d (-(k : ℤ)) w f))
        (historyVisitWord_val P hu (Finset.mem_range.mp hk))
  ordinaryNorm N u _ := physicalHistory_norm x H d P.spacingPositive N _
  vector N u a j := physicalPartnerHistory P J P.spacingPositive N (historyVisitWord ∘ u) a j
  product N u hu a _ j f hf := physicalPartnerHistory_product P J P.spacingPositive N _
    (historyVisitWord_disjoint P hu) a j f hf
  split N u hu a _ j := physicalPartnerHistory_split P J P.spacingPositive N _
    (historyVisitWord_disjoint P hu) a j
  grid N u hu a _ j := by
    let v := physicalPartnerHistory P J P.spacingPositive N (historyVisitWord ∘ u) a j
    change (visitGridEnergy x d).P {PartnerHistory.price d N u} (visitEmpty d x.H v) =
      visitEmpty d x.H v
    rw [← historyVisitWord_price P hu]
    exact visitGridEnergy_empty_atom x d
      (physicalPartnerHistory_grid_atom P J N _ (historyVisitWord_disjoint P hu) a j)
  actual N u hu a _ j := by
    rw [← historyVisitWord_price P hu]
    exact PhysicalPartnerHistoryMean.physicalPartnerHistory_mean P J N _
      (historyVisitWord_disjoint P hu) a j

private def historyTensorSpace (H : Hilbert) : Hilbert :=
  (QG.Witness.hasSplit H H).choose

private def historyTensor (H : Hilbert) : Split H H (historyTensorSpace H) :=
  (QG.Witness.hasSplit H H).choose_spec.some

/-- Use the maintained separable Hilbert tensor construction for the two
factors of the controlled split on the realized field. -/
def physicalHistoryAxes : PartnerSplit.Data P :=
  physicalPartnerSplit P (historyTensor x.H)

/-- The entire canonical history on the selected exterior walk. The only
walk inputs are the ones that construct that walk. -/
def stationaryPartnerHistoryData (G : StationaryContactData d) (A : Allocation d)
    (E : ExteriorFallbackMargins d) (decay : ∀ m > 0, Tendsto
      (fun n : ℕ => ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0)) :
    PartnerHistory.Data (StationaryExterior.walk (x := x) (H := H) G A E decay)
      (physicalHistoryAxes P) :=
  physicalPartnerHistoryData P (historyTensor x.H) G.spacing_pos
    (stationaryGatesWithExterior (F := F) G A E) (stationaryGatesWithExterior_decay G A E decay)

end QG.Scalar.Microscopic
