import QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixGram
import QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

/-! The ordinary selected first-zero effect acts on the augmented
body as the same effect on every initially occupied angular row. -/

noncomputable section

open Filter MeasureTheory Set QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.ScalarModel.BH.IdleLaw
open QG.Canonical
open scoped Classical Topology InnerProductSpace ComplexConjugate Matrix Matrix.Norms.L2Operator

namespace QG.Scalar.Microscopic.StationaryExterior

open StationaryFirstZeroTrace (target wordColumn slotWord vacuumWord UpperLevel upperTree)
open private Body from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private Z upperStep from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorFirstZero
open private Record recordWave load rootRecord rootRecord_wave from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private vacuum_past from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstArrival
open private U from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorTerminalTail
open private Q incident matrix_gram from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroEffect
open private Q_load from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryFirstZeroTrace
open private partnerLoad Aug from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixLoad
open private State loadState from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixTree
open private zeroPrefixCoefficient partnerLoad_orthogonal partnerLoad_inner_same from QG.Scalar.BlackHoles.Microscopic.Residence.StationaryExteriorPrefixGram
open private norm_sum_sq_of_orthogonal from QG.Scalar.BlackHoles.Microscopic.PhysicalColumns.PhysicalStrictSectionGram

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
  {s : IdleLaw.Setting} {d : Mesh s} {μ : Measure Mat3} {D : PartnerFrame.Data s μ}
  {P : PartnerPorts.Data x H F d D}
variable (G : StationaryContactData d) (A : Allocation d) (K : StationaryPartnerDesign P)
  (E : ExteriorFallbackMargins d)
  (hmargin : 3 * (P.C * PartnerPorts.bandScale s) + (7 / 2 : ℝ) * spacing s ≤ threshold s)
  (decay : ∀ m > 0, Tendsto (fun n : ℕ =>
    ‖visitVacuumMatrix d (stationaryGates G A F) m ^ n‖) atTop (𝓝 0))

variable {initial : ℕ} (root : UpperLevel (d := d) initial)

private theorem firstUpperZero_norm_sq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ‖firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n‖ ^ 2 =
      ∑ p : (upperTree A root).Node n,
        (∑ i, ‖zeroPrefixCoefficient G A (F := F) E root z n p i‖ ^ 2) * ‖u.remainder‖ ^ 2 := by
  have h := congrArg Complex.re (firstUpperZero_prefix_gram G A K E hmargin decay root hsep u u z z n)
  rw [ite_eq_left rfl] at h
  have hself : (⟪firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n,
      firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n⟫_ℂ).re =
        ‖firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n‖ ^ 2 :=
    inner_self_eq_norm_sq (𝕜 := ℂ) _
  refine hself.symm.trans (h.trans ?_)
  rw [Complex.re_sum]
  apply Finset.sum_congr rfl
  intro p _
  have hu : ⟪u.remainder,u.remainder⟫_ℂ = ((‖u.remainder‖ ^ 2 : ℝ) : ℂ) :=
    (inner_self_eq_norm_sq_to_K _).trans (Complex.ofReal_pow _ _).symm
  rw [hu]
  let w := zeroPrefixCoefficient G A (F := F) E root z n p
  have hw : (∑ i, conj (w i) * w i) = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [Complex.conj_mul', Complex.ofReal_pow]
  rw [show (∑ i, conj (w i) * w i) * ((‖u.remainder‖ ^ 2 : ℝ) : ℂ) =
      (((∑ i, ‖w i‖ ^ 2) * ‖u.remainder‖ ^ 2 : ℝ) : ℂ) by rw [hw, Complex.ofReal_mul]]
  rfl

private def ordinaryRecord (u : State (D := D) (x := x) (H := H) G A E decay root.val) :
    Record (d := d) x H G.spacing_pos :=
  ⟨u.remainder,u.past⟩

/-- The augmented first-zero loss with any fixed legal partner label
is exactly the ordinary first-zero loss with the same physical
spectator and coherent body coefficients. -/
theorem firstUpperZero_eq_ordinary_norm_sq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (u : State (D := D) (x := x) (H := H) G A E decay root.val)
    (z : Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ‖firstUpperZero G A K E hmargin decay (loadState G A E decay z u) n‖ ^ 2 =
      ‖StationaryUpperResidence.firstZero x H G A F E
        (load x root.val z (recordWave x H G.spacing_pos (ordinaryRecord G A E decay root u))) n‖ ^ 2 := by
  rw [firstUpperZero_norm_sq G A K E hmargin decay root hsep u z n]
  exact (StationaryFirstZeroTrace.firstZero_prefix_born x H A root (F := F) G E hsep
    (ordinaryRecord G A E decay root u) z n).symm

private def vacuumState (hroot : threshold s < mass s root.val) (a : D.Index) :
    State (D := D) (x := x) (H := H) G A E decay root.val :=
  let u := rootRecord x H G
  ⟨some a, hroot, u.val, u.property⟩

private theorem vacuumState_load (hroot : threshold s < mass s root.val)
    (z : Fin (dimension d root.val) → ℂ) (a : D.Index) :
    loadState G A E decay z (vacuumState (D := D) (x := x) (H := H) G A E decay root hroot a) =
      partnerLoad root.val (some a) z x.o := by
  unfold vacuumState loadState
  exact congrArg (partnerLoad root.val (some a) z) (rootRecord_wave x H G)

private def jointInitial (z : D.Index → Fin (dimension d root.val) → ℂ) :
    Aug (x := x) (d := d) (D := D) :=
  ∑ a, partnerLoad root.val (some a) (z a) x.o

private theorem mem_initial_joint (v : Aug (x := x) (d := d) (D := D))
    (hv : v ∈ PartnerComparison.initial (data G A K E hmargin decay) root.val) :
    ∃ z : D.Index → Fin (dimension d root.val) → ℂ, jointInitial (x := x) root z = v := by
  change v ∈ Submodule.span ℂ (range fun p : Fin (dimension d root.val) × D.Index =>
    partnerBody x d D root.val p.1 (some p.2) x.o) at hv
  induction hv using Submodule.span_induction with
  | mem u hu =>
      obtain ⟨⟨i,a⟩,rfl⟩ := hu
      refine ⟨fun b j => if b = a ∧ j = i then 1 else 0, ?_⟩
      simp [jointInitial,partnerLoad,ite_and,ite_smul]
  | zero => exact ⟨0,by simp [jointInitial,partnerLoad]⟩
  | add v w _ _ hv hw =>
      obtain ⟨z,rfl⟩ := hv
      obtain ⟨t,rfl⟩ := hw
      refine ⟨z+t,?_⟩
      simp only [jointInitial,partnerLoad,Pi.add_apply,add_smul,Finset.sum_add_distrib]
  | smul k v _ hv =>
      obtain ⟨z,rfl⟩ := hv
      refine ⟨k • z,?_⟩
      simp only [jointInitial,partnerLoad,Pi.smul_apply,Finset.smul_sum,smul_smul,smul_eq_mul]

private def strictUpperOp : ℕ → Op (Body (x := x) (d := d) (D := D))
  | 0 => upperProjection
  | n + 1 => ((1 - Z (H := H)).comp (upperStep G A K E hmargin decay)).comp (strictUpperOp n)

private theorem strictUpperOp_apply (v : Aug (x := x) (d := d) (D := D)) (n : ℕ) :
    strictUpperOp G A K E hmargin decay n v = strictUpper G A K E hmargin decay v n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change (1 - Z (H := H)) (upperStep G A K E hmargin decay (strictUpperOp G A K E hmargin decay n v)) = _
      rw [ih]
      rfl

private def firstUpperZeroOp (n : ℕ) : Op (Body (x := x) (d := d) (D := D)) :=
  (Z (H := H)).comp ((upperStep G A K E hmargin decay).comp (strictUpperOp G A K E hmargin decay n))

private theorem firstUpperZeroOp_apply (v : Aug (x := x) (d := d) (D := D)) (n : ℕ) :
    firstUpperZeroOp G A K E hmargin decay n v = firstUpperZero G A K E hmargin decay v n := by
  unfold firstUpperZeroOp firstUpperZero
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, strictUpperOp_apply]

/-- On the full angular superposition, there is one copy of the
ordinary loss for each angular input. The sum has no angular
dimension factor. -/
theorem jointInitial_firstUpperZero_norm_sq
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val)
    (z : D.Index → Fin (dimension d root.val) → ℂ) (n : ℕ) :
    ‖firstUpperZero G A K E hmargin decay (jointInitial (x := x) root z) n‖ ^ 2 =
      ∑ a : D.Index, ‖StationaryUpperResidence.firstZero x H G A F E
        (load x root.val (z a) x.o) n‖ ^ 2 := by
  rw [← firstUpperZeroOp_apply, jointInitial, map_sum]
  let L := firstUpperZeroOp G A K E hmargin decay n
  change ‖∑ a : D.Index, L (partnerLoad root.val (some a) (z a) x.o)‖ ^ 2 = _
  rw [norm_sum_sq_of_orthogonal]
  · apply Finset.sum_congr rfl
    intro a _
    rw [← vacuumState_load G A E decay root hroot (z a) a, firstUpperZeroOp_apply,
      firstUpperZero_eq_ordinary_norm_sq G A K E hmargin decay root hsep]
    exact congrArg (fun r : x.H.E =>
      ‖StationaryUpperResidence.firstZero x H G A F E (load x root.val (z a) r) n‖ ^ 2) (rootRecord_wave x H G)
  · intro a b hab
    change ⟪firstUpperZeroOp G A K E hmargin decay n (partnerLoad root.val (some a) (z a) x.o),
      firstUpperZeroOp G A K E hmargin decay n (partnerLoad root.val (some b) (z b) x.o)⟫_ℂ = 0
    rw [← vacuumState_load G A E decay root hroot (z a) a, ← vacuumState_load G A E decay root hroot (z b) b,
      firstUpperZeroOp_apply, firstUpperZeroOp_apply, firstUpperZero_prefix_gram G A K E hmargin decay root hsep]
    exact ite_eq_right (fun he => hab (Option.some.inj he))

private theorem jointInitial_norm_sq (hroot : threshold s < mass s root.val)
    (z : D.Index → Fin (dimension d root.val) → ℂ) :
    ‖jointInitial (x := x) root z‖ ^ 2 = ∑ a, ∑ j, ‖z a j‖ ^ 2 := by
  unfold jointInitial
  rw [norm_sum_sq_of_orthogonal]
  · apply Finset.sum_congr rfl
    intro a _
    have h := congrArg Complex.re (partnerLoad_inner_same (x := x) root.val
      (some a) hroot (z a) (z a) x.o x.o)
    have hVac : ⟪x.o,x.o⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, QG.Cutoffs.vacuumNorm x.D]
      norm_num
    rw [hVac, mul_one] at h
    refine (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm.trans (h.trans ?_)
    simp only [Complex.re_sum, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  · intro a b hab
    exact partnerLoad_orthogonal _ _ _ _ (Or.inl (fun he => hab (Option.some.inj he)))

private theorem ordinary_loss_form (z : Fin (dimension d root.val) → ℂ) (N : ℕ) :
    (dotProduct (star z) (StationaryFirstZeroEffect.effect x H G A F E root.val N *ᵥ z)).re =
      ∑ n ∈ Finset.range N, ‖StationaryUpperResidence.firstZero x H G A F E
        (load x root.val z x.o) n‖ ^ 2 := by
  have h : Q (d := d) x H (incident x root.val z) = load x root.val z x.o :=
    (Q_load x H root.val z (vacuum_past x H (d := d))).trans (ite_eq_right root.property.2.2)
  rw [matrix_gram, h]
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun n _ => inner_self_eq_norm_sq (𝕜 := ℂ) _

/-- The original augmented coherent unit ball inherits any uniform
quadratic-form budget for the ordinary selected first-zero effect.
After the terminal delay the total residual adds only the terminal
reflection allowance. -/
theorem residual_of_ordinary_effect
    (hsep : d.C * Real.sqrt (length₂ s) < d.x₀ * s.2.1)
    (hroot : threshold s < mass s root.val) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (hret : ∀ m (hm : boundary d m) j, terminalRetention G F hm j ≤ ρ)
    (hbudget : ∀ z : Fin (dimension d root.val) → ℂ,
      (dotProduct (star z)
        (StationaryFirstZeroEffect.effect x H G A F E root.val (root.val + 1) *ᵥ z)).re ≤
      (ε^2 / ((root.val + 1 : ℕ) : ℝ)) * ∑ i, ‖z i‖ ^ 2)
    (k : ℕ) {v : Aug (x := x) (d := d) (D := D)}
    (hv : v ∈ PartnerComparison.initialBall (data G A K E hmargin decay) root.val) :
    let V := U G A K E hmargin decay
    ‖(1 - projector (partnerEmpty x d D)) (V^[root.val+1+k] v)‖ ≤ ε + ρ^k := by
  apply residual_of_firstUpperZero G A K E hmargin decay hρ hε hret root.val k hv
  obtain ⟨z,hz⟩ := mem_initial_joint G A K E hmargin decay root v hv.1
  rw [← hz]
  simp_rw [jointInitial_firstUpperZero_norm_sq G A K E hmargin decay root hsep hroot]
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ a, (ε^2 / ((root.val + 1 : ℕ) : ℝ)) * ∑ i, ‖z a i‖ ^ 2 :=
      Finset.sum_le_sum fun a _ => (ordinary_loss_form (x := x) (H := H) (F := F) G A E root
        (z a) (root.val + 1)).ge.trans (hbudget (z a))
    _ = (ε^2 / ((root.val + 1 : ℕ) : ℝ)) * ‖v‖ ^ 2 := by
      rw [← Finset.mul_sum, ← jointInitial_norm_sq (x := x) root hroot z, hz]
    _ ≤ _ := mul_le_of_le_one_right (by positivity)
      (pow_le_one₀ (norm_nonneg _) hv.2)

end QG.Scalar.Microscopic.StationaryExterior
