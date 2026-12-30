import QG.Scalar.BlackHoles.Records.Outgoing.FieldGram
import QG.Scalar.BlackHoles.Records.Outgoing.CoordinateGates
import QG.Scalar.BlackHoles.Records.Outgoing.InstalledContactBlock

/-! Realize an exact two-input emit gate on the complete installed column span. -/

noncomputable section
open scoped Classical InnerProductSpace

namespace QG.Scalar.Records
open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
open QG.Canonical.AppliedControls QG.Canonical.BH.Driven
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {F : Barrier}
variable {d : Mesh} {R : ℝ} {s₀ : ℕ} {t : Schedule F d R s₀} {E : Base x d R}
variable {f : Factors x} {b : Radius} {p : Body.Calibration b} {M : Body.Assignment f p}
variable {C δ : ℝ} {G : Housing M d R s₀ C δ} {T : Ports E t}
variable {H : HousingTensor G} {P : PortBank T}

private abbrev EmitTag (t : Schedule F d R s₀) :=
  Option (LevelIndex d R s₀) × Bool × PortOccupations t

private def tagActive (u : t.Port) : EmitTag t → Prop
  | (none, _, _) => False
  | (some q, b, n) => b ∧ q.1.val + t.freq u * n u 0 ≤ s₀

@[ext] private structure EmitActive (u : t.Port) where
  total : Fin (s₀ + 1)
  label : ℕ
  admissible : label < D d R total.val
  numbers : PortOccupations t
  blank : numbers u 0 = 0

private abbrev EmitBlock (u : t.Port) :=
  EmitActive u ⊕ {tag : EmitTag t // ¬ tagActive u tag}

private abbrev emitDimension {u : t.Port} : EmitBlock u → ℕ
  | .inl b => stored d R b.total.val (t.freq u) b.label + 1
  | .inr _ => 1

private abbrev EmitCoordinate (u : t.Port) := Σ b : EmitBlock u, Fin (emitDimension b)

private theorem write_at (n : PortOccupations t) (u : t.Port) (k : ℕ) :
    n.write u 0 k u 0 = k := by simp [PortOccupations.write]

private theorem write_twice (n : PortOccupations t) (u : t.Port) (m k : ℕ) :
    (n.write u 0 m).write u 0 k = n.write u 0 k := by
  funext v i
  by_cases h : v = u ∧ i = 0 <;> simp [PortOccupations.write, h]

private theorem write_current (n : PortOccupations t) (u : t.Port) :
    n.write u 0 (n u 0) = n := by
  funext v i
  by_cases h : v = u ∧ i = 0
  · obtain ⟨rfl, rfl⟩ := h
    simp [PortOccupations.write]
  · simp [PortOccupations.write, h]

private def activeLevel {u : t.Port} (p : EmitActive u)
    (k : Fin (emitDimension (.inl p))) : LevelIndex d R s₀ :=
  contactRowLevel u (Nat.le_of_lt_succ p.total.isLt) p.admissible k

private def activeTag {u : t.Port} (p : EmitActive u) (k : Fin (emitDimension (.inl p))) :
    EmitTag t :=
  (some (activeLevel p k), true, p.numbers.write u 0 k.val)

private theorem activeLevel_total {u : t.Port} (p : EmitActive u)
    (k : Fin (emitDimension (.inl p))) :
    (activeLevel p k).1.val + t.freq u * k.val = p.total.val := by
  have hk : k.val ≤ stored d R p.total.val (t.freq u) p.label := Nat.le_of_lt_succ k.isLt
  have hkj := ((contact_occupation_iff (contact_freq_pos t u) p.admissible).mp hk).1
  change p.total.val - t.freq u * k.val + t.freq u * k.val = p.total.val
  rw [Nat.mul_comm (t.freq u) k.val, Nat.sub_add_cancel hkj]

private theorem activeTag_active {u : t.Port} (p : EmitActive u)
    (k : Fin (emitDimension (.inl p))) : tagActive u (activeTag p k) := by
  change true ∧ (activeLevel p k).1.val + t.freq u * (p.numbers.write u 0 k.val) u 0 ≤ s₀
  rw [write_at, activeLevel_total]
  exact ⟨rfl, Nat.le_of_lt_succ p.total.isLt⟩

private def emitTag {u : t.Port} : EmitCoordinate u → EmitTag t
  | ⟨.inl p,k⟩ => activeTag p k
  | ⟨.inr p,_⟩ => p.val

private def tagTotal (u : t.Port) (p : EmitTag t) : Option ℕ :=
  p.1.map fun q => q.1.val + t.freq u * p.2.2 u 0

private def tagLabel (p : EmitTag t) : Option ℕ :=
  p.1.map fun q => q.2.val

private theorem activeTag_total {u : t.Port} (p : EmitActive u)
    (k : Fin (emitDimension (.inl p))) : tagTotal u (activeTag p k) = some p.total.val := by
  change some ((activeLevel p k).1.val + t.freq u * (p.numbers.write u 0 k.val) u 0) = _
  rw [write_at, activeLevel_total]

private theorem activeTag_blank {u : t.Port} (p : EmitActive u)
    (k : Fin (emitDimension (.inl p))) : (activeTag p k).2.2.write u 0 0 = p.numbers := by
  change (p.numbers.write u 0 k.val).write u 0 0 = p.numbers
  rw [write_twice]
  exact (congrArg (p.numbers.write u 0) p.blank.symm).trans (write_current p.numbers u)

private theorem emitTag_injective (u : t.Port) : Function.Injective (emitTag (u := u)) := by
  rintro ⟨p,i⟩ ⟨q,j⟩ h
  cases p with
  | inl p =>
    cases q with
    | inl q =>
      change activeTag p i = activeTag q j at h
      have ht : p.total = q.total := by
        apply Fin.ext
        have hh := congrArg (tagTotal u) h
        simpa only [activeTag_total, Option.some.injEq] using hh
      have hr : p.label = q.label :=
        Option.some.inj (congrArg tagLabel h)
      have hn : p.numbers = q.numbers := by
        have hh := congrArg (fun tag : EmitTag t => tag.2.2.write u 0 0) h
        simpa only [activeTag_blank] using hh
      have hpq : p = q := EmitActive.ext ht hr hn
      subst q
      have hij : i = j := by
        apply Fin.ext
        have hh := congrArg (fun tag : EmitTag t => tag.2.2 u 0) h
        change (p.numbers.write u 0 i.val) u 0 = (p.numbers.write u 0 j.val) u 0 at hh
        simpa only [write_at] using hh
      rw [hij]
    | inr q =>
      change activeTag p i = q.val at h
      exact (q.property (h ▸ activeTag_active p i)).elim
  | inr p =>
    cases q with
    | inl q =>
      change p.val = activeTag q j at h
      exact (p.property (h.symm ▸ activeTag_active q j)).elim
    | inr q =>
      have hpq : p = q := Subtype.ext h
      subst q
      have hij : i = j := Subsingleton.elim _ _
      rw [hij]

private theorem activeTag_of_input (u : t.Port) (q : LevelIndex d R s₀)
    (n : PortOccupations t) (ha : q.1.val + t.freq u * n u 0 ≤ s₀) :
    ∃ (p : EmitActive u) (k : Fin (emitDimension (.inl p))),
      activeTag p k = (some q, true, n) := by
  let a := q.1.val + t.freq u * n u 0
  have h := contact_input_occupation (m := n u 0) (contact_freq_pos t u) q.2.isLt
  let p : EmitActive u :=
    ⟨⟨a, Nat.lt_succ_of_le ha⟩, q.2.val, h.1, n.write u 0 0, write_at n u 0⟩
  let k : Fin (emitDimension (.inl p)) := ⟨n u 0, Nat.lt_succ_of_le h.2⟩
  refine ⟨p, k, ?_⟩
  have hlevel : activeLevel p k = q := by
    have hs : (activeLevel p k).1 = q.1 := by
      apply Fin.ext
      change q.1.val + t.freq u * n u 0 - t.freq u * n u 0 = q.1.val
      exact Nat.add_sub_cancel_right _ _
    obtain ⟨s,r⟩ := q
    apply Sigma.ext hs
    exact (Fin.heq_ext_iff (congrArg (fun s : Fin (s₀+1) => D d R s.val) hs)).mpr rfl
  change (some (activeLevel p k), true, (n.write u 0 0).write u 0 (n u 0)) = _
  rw [hlevel, write_twice, write_current]

private theorem emitTag_surjective (u : t.Port) : Function.Surjective (emitTag (u := u)) := by
  intro tag
  by_cases h : tagActive u tag
  · rcases tag with ⟨q,b,n⟩
    cases q with
    | none => exact h.elim
    | some q =>
      have hh : b = true ∧ q.1.val + t.freq u * n u 0 ≤ s₀ := h
      obtain ⟨rfl, ha⟩ := hh
      obtain ⟨p,k,he⟩ := activeTag_of_input u q n ha
      exact ⟨⟨.inl p,k⟩,he⟩
  · exact ⟨⟨.inr ⟨tag,h⟩, 0⟩, rfl⟩

private abbrev EmitSpectators (H : HousingTensor G) (P : PortBank T) :=
  H.modes.E × P.spectators.E × E.frame.body.E

private def emitColumn {u : t.Port} (i : EmitCoordinate u) (v : EmitSpectators H P) :
    JointColumn H P :=
  ⟨(emitTag i).1, (emitTag i).2.1, (emitTag i).2.2, v.1, v.2.1, v.2.2⟩

private theorem emitColumn_gram {u : t.Port} (i j : EmitCoordinate u) (v w : EmitSpectators H P) :
    ⟪(emitColumn i v).vector, (emitColumn j w).vector⟫_ℂ =
      if i = j then ⟪v.1,w.1⟫_ℂ * (⟪v.2.1,w.2.1⟫_ℂ * ⟪v.2.2,w.2.2⟫_ℂ) else 0 := by
  rw [jointColumn_inner]
  change (if emitTag i = emitTag j then _ else _) = _
  simp only [(emitTag_injective u).eq_iff]
  rfl

private def sampledContactMatrix (u : t.Port) (z : Draw t) :
    ∀ p : EmitBlock u, Matrix (Fin (emitDimension p)) (Fin (emitDimension p)) ℂ
  | .inl p => drivenContactBlock t u z p.total.val p.label
  | .inr _ => 1

private theorem sampledContactMatrix_unitary (u : t.Port) (z : Draw t) (hR : 0 < R) :
    ∀ p : EmitBlock u, sampledContactMatrix u z p ∈ Matrix.unitaryGroup (Fin (emitDimension p)) ℂ
  | .inl p => Matrix.mem_unitaryGroup_iff'.mpr (drivenContactBlock_gram t u z hR p.admissible)
  | .inr p => by
    change (1 : Matrix (Fin 1) (Fin 1) ℂ) ∈ Matrix.unitaryGroup (Fin 1) ℂ
    exact one_mem (Matrix.unitaryGroup (Fin 1) ℂ)

private theorem emitted_at_total (u : t.Port) (z : Draw t) (b : JointColumn H P)
    (q : LevelIndex d R s₀) (hq : b.level = some q) (hb : b.armed = true)
    {a r : ℕ} (ha : q.1.val + t.freq u * b.number u 0 = a) (hcap : a ≤ s₀)
    (hr : r < D d R a) (hrq : q.2.val = r)
    (m : Fin (stored d R a (t.freq u) r + 1)) (hm : b.number u 0 = m.val) :
    b.emitted u z = ∑ k, drivenContactBlock t u z a r k m •
      ({b with
        number := b.number.write u 0 k.val
        level := some (contactRowLevel u hcap hr k)} : JointColumn H P).vector := by
  subst a
  subst r
  have h := jointColumn_emitted_eq_drivenContactBlock u z b q hq hb hcap
  dsimp only at h
  exact h.trans (by congr 1; funext k; congr 2; exact Fin.ext hm)

private theorem emitColumn_apply (u : t.Port) (z : Draw t)
    (i : EmitCoordinate u) (v : EmitSpectators H P) :
    coordinateAction (fun j a => (emitColumn j a).vector) (sampledContactMatrix u z) i v =
      (emitColumn i v).emitted u z := by
  obtain ⟨p,m⟩ := i
  cases p with
  | inl p =>
    let a := emitColumn (H := H) (P := P) ⟨Sum.inl p,m⟩ v
    have hm : a.number u 0 = m.val := write_at p.numbers u m.val
    have ha : (activeLevel p m).1.val + t.freq u * a.number u 0 = p.total.val := by
      rw [hm, activeLevel_total]
    have he := emitted_at_total u z a (activeLevel p m) rfl rfl ha (Nat.le_of_lt_succ p.total.isLt)
      p.admissible rfl m hm
    change _ = a.emitted u z
    rw [he]
    apply Finset.sum_congr rfl
    intro k _
    have hn : a.number.write u 0 k.val = p.numbers.write u 0 k.val :=
      write_twice p.numbers u m.val k.val
    change drivenContactBlock t u z p.total.val p.label k m • _ = _
    simp only [hn]
    rfl
  | inr p =>
    have hId : sampledContactMatrix u z (Sum.inr p) = 1 := rfl
    have hact : coordinateAction (fun j a => (emitColumn j a).vector) (sampledContactMatrix u z)
        ⟨Sum.inr p,m⟩ v = (emitColumn ⟨Sum.inr p,m⟩ v).vector := by
      simp only [coordinateAction, hId, Matrix.one_apply, ite_smul, one_smul, zero_smul]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ _)]
    rw [hact]
    let a := emitColumn (H := H) (P := P) ⟨Sum.inr p,m⟩ v
    change a.vector = a.emitted u z
    have htag : ¬ tagActive u (a.level,a.armed,a.number) := p.property
    cases h : a.level with
    | none => simp [JointColumn.emitted, h]
    | some q =>
      rw [h] at htag
      exact (jointColumn_emitted_of_inactive u z a q h htag).symm

/-- The exact sampled emit gate on the installed kit, including every
incoming occupation and the entire unused orthogonal complement. -/
theorem sampledContactGate_exists (H : HousingTensor G) (P : PortBank T)
    (u : t.Port) (z : Draw t) (hR : 0 < R) :
    ∃ U : Unitary E.kit.H E.kit.H,
      (∀ a : JointColumn H P, U a.vector = a.emitted u z) ∧
      ∀ w, (∀ a : JointColumn H P, ⟪a.vector,w⟫_ℂ = 0) → U w = w := by
  obtain ⟨U,hU,hfix⟩ := coordinateUnitary_exists
    (fun j a => (emitColumn (H := H) (P := P) j a).vector)
    (fun _ a b => ⟪a.1,b.1⟫_ℂ * (⟪a.2.1,b.2.1⟫_ℂ * ⟪a.2.2,b.2.2⟫_ℂ))
    emitColumn_gram (sampledContactMatrix u z) (sampledContactMatrix_unitary u z hR)
  refine ⟨U, ?_, fun w hw => hfix w (fun i a => hw (emitColumn i a))⟩
  rintro ⟨q,b,n,a,g,w⟩
  obtain ⟨j,hj⟩ := emitTag_surjective u (q,b,n)
  have hh : emitColumn (H := H) (P := P) j (a,g,w) = ⟨q,b,n,a,g,w⟩ := by
    simp only [emitColumn, hj]
  rw [← hh, hU, emitColumn_apply]


/-- The hardware can preselect the positive emit pulse for each local word. -/
def sampledContactPulse (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) : Pulse E.kit.H :=
  positivePulse (sampledContactGate_exists H P u z hR).choose hab φ hφ

theorem sampledContactPulse_applied (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (sampledContactPulse H P u z hR hab φ hφ)
      (JointColumn.emitted u z) δ :=
  positivePulse_jointColumn_applied _ hab φ hφ hδ (sampledContactGate_exists H P u z hR).choose_spec.1

def sampledContactPulse_tracks (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (sampledContactPulse H P u z hR hab φ hφ) (JointColumn.emitted u z) δ :=
  positivePulse_logTracks _ hab φ hφ hδ (sampledContactGate_exists H P u z hR).choose_spec.1
    (sampledContactGate_exists H P u z hR).choose_spec.2

/-- Select the contact pulse by the word at its physical port. -/
def wordContactPulse (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (word : QG.Canonical.AppliedControls.Word t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) : Pulse E.kit.H :=
  sampledContactPulse H P u (fun _ => word) hR hab φ hφ

theorem emitted_localWord (u : t.Port) (z : Draw t) :
    JointColumn.emitted (H := H) (P := P) u (fun _ => z u) = JointColumn.emitted u z :=
  rfl

theorem wordContactPulse_applied (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    JointColumn.applied H P (wordContactPulse H P u (z u) hR hab φ hφ)
      (JointColumn.emitted u z) δ := by
  rw [← emitted_localWord u z]
  exact sampledContactPulse_applied H P u (fun _ => z u) hR hab φ hφ hδ

def wordContactPulse_tracks (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z : Draw t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) (hδ : 0 ≤ δ) :
    LogTracks H P (wordContactPulse H P u (z u) hR hab φ hφ) (JointColumn.emitted u z) δ := by
  rw [← emitted_localWord u z]
  exact sampledContactPulse_tracks H P u (fun _ => z u) hR hab φ hφ hδ

theorem wordContactPulse_sameEnvelope (H : HousingTensor G) (P : PortBank T) (u : t.Port)
    (z z' : QG.Canonical.AppliedControls.Word t) (hR : 0 < R) {a b : ℝ} (hab : a < b)
    (φ : ℝ → ℝ) (hφ : smoothDensity φ a b) :
    sameEnvelope (wordContactPulse H P u z hR hab φ hφ)
      (wordContactPulse H P u z' hR hab φ hφ) :=
  positivePulse_sameEnvelope _ _ hab φ hφ

end QG.Scalar.Records
