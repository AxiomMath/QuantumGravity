import QG.Scalar.Fields.Returns.Laws.FiniteCounts
import QG.Scalar.Fields.Returns.Laws.CoherentPowers
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFixedScaleGraphs
import QG.Scalar.Fields.Operators.Extension
import QG.Boson.Scale

/-! The ordinary comparison graph and the exact installed return word. -/

noncomputable section
open MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson Recognition QG.Spectral

/-- The ordinary displacement group preserves the first free graph for
amplitudes with the stated weighted norm. -/
theorem ordinary_displacement_energy_domain {H : Hilbert} (c : Constants) (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight 2) g))
    (t : ℝ) {v : H.E} (hv : v ∈ ((S.fock c.hbar).energy.power 1).domain) :
    S.displacement (t • g) v ∈ ((S.fock c.hbar).energy.power 1).domain := by
  let A := (S.fock c.hbar).energy
  have ha : PowerScale S c.hbar A := S.energyScale c.quantum
  obtain ⟨s, hs, hWaves⟩ := ha.inverse
  obtain ⟨_, _, hRealize⟩ :=
    Removal.realizes_linear S c.quantum hs _ (Removal.graphInverse_self ha.nonnegative) hWaves 1
  obtain ⟨X, hStone⟩ := stone_exists _ (ordinary_line S hg) (ordinary_continuous S hg)
  obtain ⟨T, _, Q, _, _, _, hT, _, hComm⟩ :=
    Removal.extend_realization c.quantum ha.nonnegative (ha.core zero_le_one)
      (hRealize g hg hw) fun u => by
        obtain ⟨y, hy, hs⟩ := ordinary_graph S hg (config_valid u) hStone
        exact ⟨y, hy, fun z => hs (config_valid z)⟩
  obtain ⟨w, hGraph⟩ := graphExists.mp hv
  have hGraph' : Graph (A.power (1 : ℕ)) v w := by simpa only [Nat.cast_one] using hGraph
  have hInv := (Removal.graphInverse_iff ha.nonnegative 1 _ _).mp hGraph'
  obtain ⟨y, hy, _⟩ :=
    Removal.propagate_inverse ha.nonnegative hStone (ordinary_line S hg) 1 Nat.one_pos
      T Q hT hComm t w
  rw [hInv]
  simpa only [Nat.cast_one] using ((Removal.graphInverse_iff ha.nonnegative 1 _ _).mpr hy).choose

private theorem free_power_graph {H : Hilbert} {h : ℝ} (F : Fock H h)
    (p t : ℝ) {v y : H.E} (hy : Graph (F.energy.power p) v y) :
    Graph (F.energy.power p) (F.free t v) (F.free t y) :=
  boundedPreserves (powerMeas p) (forwardBB h t) hy

/-- At fixed positive scale a free wait and ordinary displacement have a
first energy graph on the stated order-5/3 incident domain. -/
theorem ordinary_return_charge_domain {H : Hilbert} (c : Constants) (S : Sectors H)
    {g : Amp} (hg : Amplitude g) (hw : Amplitude (weightAmp (labelWeight 2) g))
    {L : ℝ} (hL : 0 < L) (t a : ℝ) {v : H.E}
    (hv : v ∈ ((S.fock c.hbar).energy.power (5/3)).domain) :
    S.displacement (a • g) ((S.fock c.hbar).free t (S.scaling L v)) ∈
      (S.fock c.hbar).energy.operator.domain := by
  have h₁ := powerDomainAnti (S.energyScale c.quantum).nonnegative
    (by norm_num : (1 : ℝ) ≤ 5/3) hv
  obtain ⟨y, hy⟩ := graphExists.mp h₁
  obtain ⟨z, hz, _⟩ := sharpReturn_scaling_power c S hL zero_le_one hy
  rw [← powerOneDomain]
  exact ordinary_displacement_energy_domain c S hg hw a (free_power_graph _ 1 t hz).choose

variable {c : Constants} {x : Realized c}

/-- All three spatial charge graph values exist on the physical energy
operator domain, with their norms bounded by the energy graph norm. -/
theorem physical_charge_graphs {v : x.H.E} (hv : v ∈ x.D.energy.operator.domain) :
    ∃ y, Graph x.D.energy.operator v y ∧
      ∀ i, ∃ z, Graph (x.C.momentum i) v z ∧ ‖z‖ ≤ ‖y‖ := by
  obtain ⟨y, hy⟩ := graphExists.mp hv
  exact ⟨y, hy, fun i => momentumControl x.C i hy⟩

theorem physical_spectral_wait (x : Realized c) (t : ℝ) (v : x.H.E) :
    x.energyMap (x.wait t v) = x.F.free t (x.energyMap v) := by
  rw [Realized.wait, ← x.C.time, x.C.translates]
  exact (transportBounded x.Q.charges (charBB c.hbar (-t, 0)) v).trans
    (translations_time x.F t (x.energyMap v))

/-- The physical spectral chart of the field unitary. -/
def returnFieldChart (x : Realized c) : Unitary x.H x.H := x.J.trans x.energyMap

theorem returnFieldChart_of_assigned {f : Factors x} (h : Assigned x f) :
    returnFieldChart x =
      (((((f.emission.trans f.occupied).trans f.clockRotation.symm).trans f.binding).trans
        f.placement).trans f.regular).trans f.radial := by
  ext v
  rw [returnFieldChart, h.1, h.2.1]
  simp only [Factors.finalMap, LinearIsometryEquiv.trans_apply,
    LinearIsometryEquiv.symm_apply_apply]

private def returnKickAmp (c : Constants) (L b : ℝ) (z : Label) : Amp :=
  (L * b) • dilate L (amplitude c.hbar z)

private theorem returnKickAmp_valid {L b : ℝ} (hL : 0 < L) (z : Label) :
    Amplitude (returnKickAmp c L b z) :=
  line_valid (dilate_valid hL (amplitude_valid c.quantum z)) (L * b)

private theorem returnKickAmp_scaled (c : Constants) (L b : ℝ) (z : Label) :
    L • dilate L (amplitude c.hbar (b • z)) = returnKickAmp c L b z := by
  rw [amplitude_smul_label]
  funext k a
  simp only [returnKickAmp, dilate, Pi.smul_apply, Complex.real_smul, Complex.ofReal_mul]
  ring

variable (w : Field x) (S : Sectors x.H) (A : Shear c) (B : WhiteBasis)
  (hx : x.θ.boundary = A.boundary S B)

include hx in
private theorem physical_spectral_kick {g : Amp} (hg : Amplitude g) (v : x.H.E) :
    x.energyMap (w.W g v) =
      returnFieldChart x (S.displacement g
        (A.twist S B (shift g) ((returnFieldChart x).symm (x.energyMap v)))) := by
  have hk := field_action x A S B hx w hg (x.J.symm v)
  rw [x.J.apply_symm_apply] at hk
  rw [hk, A.W_apply]
  simp only [returnFieldChart, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_trans,
    LinearIsometryEquiv.symm_apply_apply]

private def returnSpectralStep (x : Realized c) (S : Sectors x.H) (A : Shear c)
    (B : WhiteBasis) (L b : ℝ) (u : x.H.E) (e : Label × ℝ) : x.H.E :=
  let g := returnKickAmp c L b e.1
  x.F.free (L * e.2) (returnFieldChart x
    (S.displacement g (A.twist S B (shift g) ((returnFieldChart x).symm u))))

include hx in
private theorem return_foldl_spectral {L b : ℝ} (hL : 0 < L) (d : History)
    (P : Unitary x.H x.H) (v : x.H.E) :
    x.energyMap ((d.foldl (fun U e =>
      (U.trans (w.W (L • dilate L (amplitude c.hbar (b • e.1))))).trans
        (x.wait (L * e.2))) P) v) =
      d.foldl (returnSpectralStep x S A B L b) (x.energyMap (P v)) := by
  induction d generalizing P with
  | nil => rfl
  | cons e d ih =>
    simp only [List.foldl_cons]
    rw [ih, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.trans_apply,
      physical_spectral_wait, returnKickAmp_scaled]
    rw [physical_spectral_kick w S A B hx (returnKickAmp_valid hL e.1)]
    rfl

include hx in
/-- The exact finite signed word in the physical charge resolution. The
positive scale changes the dates and labels without changing their order. -/
theorem return_spectral_word {L b : ℝ} (hL : 0 < L) (d : History) (v : x.H.E) :
    x.energyMap (exitRun w d L b v) =
      d.foldl (returnSpectralStep x S A B L b) (x.energyMap v) := by
  unfold exitRun run scaled
  rw [List.foldl_map]
  exact return_foldl_spectral w S A B hx hL d _ v

/-- The ordinary comparison in the physical chart starts with the signed
free flight, then displaces, dilates and returns through the spectral map. -/
def physicalOrdinaryReturn (x : Realized c) (d : History) (r : Amp) (L b : ℝ)
    (v : x.H.E) : x.H.E :=
  x.energyMap.symm (x.F.scaling L (x.F.D ((L * b ^ 2) • r) (x.F.free (duration d) v)))

/-- In the vacuum comparison, the original physical charge is the comoving
compound Poisson charge divided by the dilation scale. -/
theorem physicalOrdinaryReturn_law (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) (r : Amp) {L : ℝ} (hL : 0 < L) (b : ℝ) :
    x.C.charge.law (physicalOrdinaryReturn x d r L b x.o) =
      (poissonLaw c S r (L * b ^ 2)).map (fun p => L⁻¹ • p) := by
  have hVac : x.o = S.vac := by rw [show x.o = x.F.o from x.Q.vacuum, hF]; rfl
  let v := S.displacement ((L * b ^ 2) • r) S.vac
  rw [← transportLaw x.Q.charges, physicalOrdinaryReturn, LinearIsometryEquiv.apply_symm_apply,
    free_vacuum, hVac, hF, show x.θ.boundary.fock = S.fock c.hbar from hF]
  change ((S.fock c.hbar).charge.law (S.scaling L v)) =
    ((S.fock c.hbar).charge.law v).map (fun p => L⁻¹ • p)
  have h := congrArg (Measure.map (fun p : Four => L⁻¹ • p))
    (scaled_charge_law c S hL (S.scaling L v))
  rw [LinearIsometryEquiv.symm_apply_apply, Measure.map_map (by fun_prop) (by fun_prop)] at h
  have hid : (fun p : Four => L⁻¹ • p) ∘ (fun p : Four => L • p) = id := by
    funext p
    simp [Function.comp_apply, smul_smul, hL.ne']
  rw [hid, Measure.map_id] at h
  exact h

/-- Normalize the ordinary vacuum comparison by the actual physical scale
and drift. This yields precisely the comoving Poisson law centered by
`s² meanCharge` and divided by `s = L*b²`. -/
theorem physicalOrdinaryReturn_centered_law (S : Sectors x.H) (hF : x.F = S.fock c.hbar)
    (d : History) (r : Amp) {L b : ℝ} (hL : 0 < L) :
    let s := L * b ^ 2
    (x.C.charge.law (physicalOrdinaryReturn x d r L b x.o)).map
      (fun p => (b ^ 2)⁻¹ • (p - (L * b ^ 4) • meanCharge c r)) =
      (poissonLaw c S r s).map (fun p => s⁻¹ • (p - s^2 • meanCharge c r)) := by
  dsimp only
  rw [physicalOrdinaryReturn_law S hF d r hL b, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext p
  simp only [Function.comp_apply, smul_sub, smul_smul]
  rw [mul_inv, mul_comm (b ^ 2)⁻¹ L⁻¹]
  congr 1
  field_simp [hL.ne']

end QG.Scalar.Fields
