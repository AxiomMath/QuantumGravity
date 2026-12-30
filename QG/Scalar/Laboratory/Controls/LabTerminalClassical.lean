import QG.Scalar.Laboratory.Controls.LabTerminalCoherent
import QG.Scalar.Laboratory.Controls.LabTerminalCopy

/-! Ordinary detector and copied report on the original empty stock. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Recognition Witness QG.Scalar.Records QG.Canonical.Timing
open private setLetter_spectator toggle_spectator toggle_setLetter from QG.Scalar.Laboratory.Controls.LabPointer
open private toggle_ready_to_token from QG.Canonical.Propagation
open private labWriter_address_ne from QG.Scalar.Laboratory.Controls.LabTerminalCopy
open private labOccupationChannel_exists from QG.Scalar.Laboratory.Controls.LabTerminalRead
open private labOpening_enter labOpening_enter_orthogonal labOpening_enterMap labOpening_enterMap_apply
  from QG.Scalar.Laboratory.Controls.LabFlaggedOpening
open private labReady_exhaust from QG.Scalar.Laboratory.Controls.LabTerminalCoherent
open private labSupplyColumn labSupplyColumn_apply labSupplyIso from QG.Scalar.Laboratory.Controls.LabOpeningSupply
open private basisWordIso isoFromKet_ket from QG.Scalar.Laboratory.Controls.LabIdealFlagChannel

variable {c : Constants} {x : Realized c} {w : Field x} {ι : Type}
  {A : OscFrame w ι} (D : Ordinary A)

private theorem ordinaryPointer_basis (V : Unitary x.H x.H) (b : Fin 3)
    (I : OnePair ι) (W : Row ι) (hI : Function.Injective I)
    (hV : ∀ a v, V (D.V a v) = pointer D b I W a v)
    (l : Fin 4) (a : ι → ℕ) (v : D.rem.E) :
    V (∑ j, decoderVector b l j • D.V (setLetter I a j) v) =
      ∑ r, decoderVector b l r • D.V (toggle W l (setLetter I a r)) v := by
  have hPoint (j : Fin 4) : V (D.V (setLetter I a j) v) =
      ∑ k, ∑ r, (decoderVector b k r * conj (decoderVector b k j)) •
        D.V (toggle W k (setLetter I a r)) v := by
    rw [hV, ScalarModel.Lab.pointer, dite_eq_left (setLetter_code hI a j)]
    change (∑ k, ∑ r, (decoderVector b k r *
      conj (decoderVector b k (occupationLetter I (setLetter I a j) (setLetter_code hI a j)))) •
        D.V (toggle W k (setLetter I (setLetter I a j) r)) v) = _
    simp only [occupationLetter_set hI, setLetter_overwrite]
  rw [map_sum]
  simp only [map_smul, hPoint, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  have hSum (k : Fin 4) : (∑ j, decoderVector b l j * conj (decoderVector b k j)) =
      if k = l then 1 else 0 := by
    simpa only [mul_comm] using labDecoder_orthonormal b k l
  have hCollapse (k r : Fin 4) :
      (∑ j, (decoderVector b l j * (decoderVector b k r * conj (decoderVector b k j))) •
        D.V (toggle W k (setLetter I a r)) v) =
      (if k = l then decoderVector b l r • D.V (toggle W l (setLetter I a r)) v else 0) := by
    simp_rw [show ∀ j, decoderVector b l j * (decoderVector b k r * conj (decoderVector b k j)) =
        (decoderVector b l j * conj (decoderVector b k j)) * decoderVector b k r from fun _ => by ring]
    rw [← Finset.sum_smul, ← Finset.sum_mul, hSum]
    by_cases he : k = l <;> simp [he]
  calc
    _ = ∑ k, ∑ r, ∑ j, (decoderVector b l j * (decoderVector b k r * conj (decoderVector b k j))) •
        D.V (toggle W k (setLetter I a r)) v := by
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_comm]
    _ = _ := by
      simp only [hCollapse, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]

private theorem railRow_injective {I : Rails ι} (hI : live I) (t : Bool) :
    Function.Injective (I t) := fun _ _ h => congrArg Prod.snd (hI (a₁ := (t, _)) (a₂ := (t, _)) h)

private theorem railRows_disjoint {I : Rails ι} (hI : live I) :
    Disjoint (range (I false)) (range (I true)) := Set.disjoint_left.mpr (by
      rintro i ⟨b, hb⟩ ⟨d, hd⟩
      exact Bool.false_ne_true (congrArg Prod.fst
        (hI (a₁ := (false, b)) (a₂ := (true, d)) (hb.trans hd.symm))))

private theorem setLetter_commute {I J : OnePair ι} (h : Disjoint (range I) (range J))
    (r s : Fin 4) (a : ι → ℕ) : setLetter I (setLetter J a s) r = setLetter J (setLetter I a r) s := by
  funext i
  by_cases hi : i ∈ range I
  · have hj : i ∉ range J := fun hj => Set.disjoint_left.mp h hi hj
    rw [setLetter_spectator hj]
    obtain ⟨b, rfl⟩ := hi
    cases b <;> simp [setLetter]
  · rw [setLetter_spectator hi]
    by_cases hj : i ∈ range J
    · obtain ⟨b, rfl⟩ := hj
      cases b <;> simp [setLetter]
    · rw [setLetter_spectator hj, setLetter_spectator hj, setLetter_spectator hi]

private theorem pressed_setLetters (I : Rails ι) (hI : live I) (a : ι → ℕ)
    (ha : ∀ t b, a (I t b) = 0) (l : Lab.Letter) :
    pressed I l a = setLetter (I true) (setLetter (I false) a l.1) l.2 := by
  funext i
  by_cases hi : i ∈ range (Function.uncurry I)
  · obtain ⟨⟨t, b⟩, rfl⟩ := hi
    change pressed I l a (I t b) = setLetter (I true) (setLetter (I false) a l.1) l.2 (I t b)
    rw [labPressed_apply_rail I hI, ha, mul_zero, zero_add]
    cases t
    · rw [setLetter_spectator (Set.disjoint_left.mp (railRows_disjoint hI) ⟨b, rfl⟩),
        setLetter_read (railRow_injective hI false)]
      rfl
    · rw [setLetter_read (railRow_injective hI true)]
      rfl
  · have hOff (t : Bool) : i ∉ range (I t) := fun ⟨b, hb⟩ => hi ⟨(t, b), hb⟩
    rw [labPressed_apply_off_rails I l a hi, setLetter_spectator (hOff true),
      setLetter_spectator (hOff false)]

private def classicalFirstOccupation (W : Writers ι) (l : Lab.Letter) (a : ι → ℕ) : ι → ℕ :=
  toggle (W false true) l.2 (toggle (W false false) l.1 a)

private def classicalTerminalOccupation (W : Writers ι) (second : Bool) (l : Lab.Letter)
    (a : ι → ℕ) : ι → ℕ :=
  let u := classicalFirstOccupation W l a
  if second then propagate (W false true) (W true true) (propagate (W false false) (W true false) u)
  else u

private theorem classicalFirst_readied (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    (l : Lab.Letter) (a : ι → ℕ) (ha : ∀ t b, ready (W t b) a) :
    writerValue W (classicalFirstOccupation W l a) false l ∧
      ∀ b, ready (W true b) (classicalFirstOccupation W l a) := by
  let u := toggle (W false false) l.1 a
  have hInj (t b : Bool) : Function.Injective (W t b) := fun i j h =>
    congrArg (Prod.snd ∘ Prod.snd) (hW (a₁ := (t,b,i)) (a₂ := (t,b,j)) h)
  have hU {t b : Bool} (h : t ≠ false ∨ b ≠ false) (i : Fin 4) : u (W t b i) = a (W t b i) :=
    toggle_spectator (fun ⟨j, hj⟩ => labWriter_address_ne W hW h i j hj.symm) l.1 a
  have hLast {t b : Bool} (h : t ≠ false ∨ b ≠ true) (i : Fin 4) :
      classicalFirstOccupation W l a (W t b i) = u (W t b i) :=
    toggle_spectator (fun ⟨j, hj⟩ => labWriter_address_ne W hW h i j hj.symm) l.2 u
  have hFirst : tokenAt (W false false) u l.1 := toggle_ready_to_token (hInj false false) (ha false false)
  have hSecond : tokenAt (W false true) (classicalFirstOccupation W l a) l.2 :=
    toggle_ready_to_token (hInj false true) (fun i => (hU (.inr (by decide)) i).trans (ha false true i))
  constructor
  · intro b i
    cases b
    · exact (hLast (.inr (by decide)) i).trans (hFirst i)
    · exact hSecond i
  · intro b i
    exact (hLast (.inl (by decide)) i).trans ((hU (.inl (by decide)) i).trans (ha true b i))

private theorem classicalTerminal_report (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    (second : Bool) (l : Lab.Letter) (a : ι → ℕ) (ha : ∀ t b, ready (W t b) a) :
    writerRead W (classicalTerminalOccupation W second l a) = recorded (if second then .second else .first) l := by
  obtain ⟨hFirst, hLast⟩ := classicalFirst_readied W hW l a ha
  cases second
  · exact (labRecordRead_first hFirst hLast).2
  · exact (labRecordCopy_second W hW hFirst hLast).2

private def wordCoefficient (s : Program) (l r : Lab.Letter) : ℂ :=
  decoderVector (s.basis false) l.1 r.1 * decoderVector (s.basis true) l.2 r.2

private def ordinaryWordMap (I : Rails ι) (hI : live I) (s : Program) (l : Lab.Letter) : Op x.H :=
  ∑ r, wordCoefficient s l r • (labPressedWriter D.toColumns I hI r).toContinuousLinearMap

private theorem ordinaryDetect_basis (I : Rails ι) (hI : live I) (W : Writers ι)
    (hIW : Disjoint (range (Function.uncurry I)) (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)))
    (s : Program) (V : Unitary x.H x.H) (hV : QG.Canonical.Timing.does D V (.detect s.basis I W))
    (a : ι → ℕ) (ha : ∀ t b, a (I t b) = 0) (l : Lab.Letter) (v : D.rem.E) :
    V (ordinaryWordMap D I hI s l (D.V a v)) =
      ∑ r, wordCoefficient s l r • D.V (classicalFirstOccupation W l (pressed I r a)) v := by
  obtain ⟨U, rfl, hU⟩ := hV
  have hSep : Disjoint (range (I true)) (range (W false false)) := Set.disjoint_left.mpr (by
    rintro i ⟨b, rfl⟩ ⟨j, hj⟩
    exact Set.disjoint_left.mp hIW ⟨(true,b),rfl⟩ ⟨(false,false,j),hj⟩)
  let c₀ := decoderVector (s.basis false) l.1
  let c₁ := decoderVector (s.basis true) l.2
  have hFirst (r₁ : Fin 4) :
      U false (∑ r₀, c₀ r₀ • D.V (setLetter (I true) (setLetter (I false) a r₀) r₁) v) =
        ∑ r₀, c₀ r₀ • D.V (setLetter (I true)
          (toggle (W false false) l.1 (setLetter (I false) a r₀)) r₁) v := by
    simp_rw [setLetter_commute (railRows_disjoint hI).symm r₁]
    rw [ordinaryPointer_basis D (U false) (s.basis false) (I false) (W false false)
      (railRow_injective hI false) (hU false)]
    apply Finset.sum_congr rfl
    intro r₀ _
    rw [setLetter_commute (railRows_disjoint hI) r₀ r₁, toggle_setLetter hSep]
  have hStart : ordinaryWordMap D I hI s l (D.V a v) =
      ∑ r₁, c₁ r₁ • ∑ r₀, c₀ r₀ • D.V (setLetter (I true) (setLetter (I false) a r₀) r₁) v := by
    simp only [ordinaryWordMap, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
      labPressedWriter_apply, Fintype.sum_prod_type, wordCoefficient, pressed_setLetters I hI a ha,
      Finset.smul_sum, smul_smul, c₀, c₁]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r₁ _
    apply Finset.sum_congr rfl
    intro r₀ _
    rw [mul_comm]
  change U true (U false (ordinaryWordMap D I hI s l (D.V a v))) = _
  have hWrite : U false (ordinaryWordMap D I hI s l (D.V a v)) =
      ∑ r₁, c₁ r₁ • ∑ r₀, c₀ r₀ • D.V (setLetter (I true)
        (toggle (W false false) l.1 (setLetter (I false) a r₀)) r₁) v := by
    rw [hStart, map_sum (U false)]
    apply Finset.sum_congr rfl
    intro r₁ _
    rw [map_smul (U false), hFirst]
  have hRegroup :
      (∑ r₁, c₁ r₁ • ∑ r₀, c₀ r₀ • D.V (setLetter (I true)
        (toggle (W false false) l.1 (setLetter (I false) a r₀)) r₁) v) =
      ∑ r₀, c₀ r₀ • ∑ r₁, c₁ r₁ • D.V (setLetter (I true)
        (toggle (W false false) l.1 (setLetter (I false) a r₀)) r₁) v := by
    simp only [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro r₀ _
    apply Finset.sum_congr rfl
    intro r₁ _
    rw [mul_comm]
  rw [hWrite, hRegroup, map_sum (U true), Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro r₀ _
  rw [map_smul (U true), ordinaryPointer_basis D (U true) (s.basis true) (I true) (W false true)
    (railRow_injective hI true) (hU true), Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r₁ _
  rw [smul_smul, pressed_setLetters I hI a ha, classicalFirstOccupation, toggle_setLetter hSep]
  rfl

def labTerminalClassicalVacant (I : Rails ι) (W : Writers ι) (a : ι → ℕ) : Prop :=
  (∀ t b, a (I t b) = 0) ∧ ∀ t b, ready (W t b) a

private theorem pressed_ready (I : Rails ι) (W : Writers ι)
    (hIW : Disjoint (range (Function.uncurry I)) (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)))
    {a : ι → ℕ} (ha : labTerminalClassicalVacant I W a) (r : Lab.Letter) :
    ∀ t b, ready (W t b) (pressed I r a) := by
  intro t b j
  rw [labPressed_apply_off_rails I r a (fun hn => Set.disjoint_left.mp hIW hn ⟨(t,b,j),rfl⟩)]
  exact ha.2 t b j

def labTerminalClassicalEvolution (G C : Unitary x.H x.H) (second : Bool) : Unitary x.H x.H :=
  if second then G.trans C else G

private theorem ordinaryTerminal_basis (I : Rails ι) (hI : live I) (W : Writers ι)
    (hIW : Disjoint (range (Function.uncurry I)) (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)))
    (s : Program) (G C : Unitary x.H x.H) (hG : QG.Canonical.Timing.does D G (.detect s.basis I W))
    (second : Bool) (hC : second = true → QG.Canonical.Timing.does D C (.copy W))
    (a : ι → ℕ) (ha : labTerminalClassicalVacant I W a)
    (l : Lab.Letter) (v : D.rem.E) :
    labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s l (D.V a v)) =
      ∑ r, wordCoefficient s l r • D.V (classicalTerminalOccupation W second l (pressed I r a)) v := by
  cases second
  · exact ordinaryDetect_basis D I hI W hIW s G hG a ha.1 l v
  · change C (G (ordinaryWordMap D I hI s l (D.V a v))) = _
    rw [ordinaryDetect_basis D I hI W hIW s G hG a ha.1 l v, map_sum]
    have hCopy := hC rfl
    simp only [QG.Canonical.Timing.does] at hCopy
    simp only [map_smul, hCopy]
    rfl

/-- The ordinary read retains the original `writerRead` for every occupation,
including ready, failure, first-record and copied-second-record occupations. -/
theorem labOrdinaryWriterRead_exists [Fintype ι] (W : Writers ι) :
    ∃ Q : Channel x.H (Register Report), ∀ a v B,
      Q.pull B (D.V a v) = ev (ket (writerRead W a)) B • D.V a v := by
  obtain ⟨Q, hQ⟩ := labOccupationChannel_exists D.toColumns (writerRead W) id
    (fun _ _ h => congrArg Prod.snd h)
  refine ⟨Q, fun a v B => eqByTotal (labColumnTotal D.toColumns) ?_⟩
  rintro ⟨b, u⟩
  change ⟪D.V b u, Q.pull B (D.V a v)⟫_ℂ = _
  rw [hQ, inner_smul_right]
  by_cases hb : b = a
  · subst b
    rw [ite_eq_left rfl, LinearIsometry.inner_map_map]
    rfl
  · simp only [id_eq]
    change (if b = a then _ else 0) = _ * ⟪D.V b u, D.V a v⟫_ℂ
    rw [ite_eq_right hb, D.orthogonal _ _ hb, mul_zero]

private theorem ordinaryTerminal_read_basis (I : Rails ι) (hI : live I) (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    (hIW : Disjoint (range (Function.uncurry I)) (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)))
    (s : Program) (G C : Unitary x.H x.H) (hG : QG.Canonical.Timing.does D G (.detect s.basis I W))
    (second : Bool) (hC : second = true → QG.Canonical.Timing.does D C (.copy W))
    (Q : Channel x.H (Register Report))
    (hQ : ∀ a v B, Q.pull B (D.V a v) = ev (ket (writerRead W a)) B • D.V a v)
    (P : Op x.H) (hP : ∀ a v, P (D.V a v) = if labTerminalClassicalVacant I W a then D.V a v else 0)
    (u : x.H.E) (hu : P u = u) (l : Lab.Letter) (B : Op (Register Report)) :
    let v := labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s l u)
    Q.pull B v = ev (ket (recorded (if second then .second else .first) l)) B • v := by
  let T := (labTerminalClassicalEvolution G C second).toLinearIsometry.toContinuousLinearMap.comp
    (ordinaryWordMap D I hI s l)
  let q := ev (ket (recorded (if second then .second else .first) l)) B
  have hEq : (Q.pull B).comp (T.comp P) = q • (T.comp P) := by
    apply onTotal (labColumnTotal D.toColumns)
    rintro ⟨a, v⟩
    change Q.pull B (T (P (D.V a v))) = q • T (P (D.V a v))
    rw [hP]
    split_ifs with ha
    · change Q.pull B (labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s l (D.V a v))) = _
      simp only [T, comp_apply, LinearIsometry.coe_toContinuousLinearMap, LinearIsometryEquiv.coe_toLinearIsometry]
      rw [ordinaryTerminal_basis D I hI W hIW s G C hG second hC a ha l v]
      simp only [map_sum, map_smul, hQ, classicalTerminal_report W hW second l _ (pressed_ready I W hIW ha _),
        q, Finset.smul_sum, smul_smul, mul_comm]
    · simp
  have h := DFunLike.congr_fun hEq u
  change Q.pull B (T (P u)) = q • T (P u) at h
  rw [hu] at h
  exact h

private def ordinaryClassicalWriter (I : Rails ι) (hI : live I) (G C : Unitary x.H x.H)
    (second : Bool) (l : Lab.Letter) : Iso x.H x.H :=
  (labTerminalClassicalEvolution G C second).toLinearIsometry.comp (labPressedWriter D.toColumns I hI l)

private theorem ordinaryClassicalWriter_distinct (I : Rails ι) (hI : live I) (G C : Unitary x.H x.H)
    (second : Bool) (l m : Lab.Letter) (hlm : l ≠ m) (u v : x.H.E) :
    ⟪ordinaryClassicalWriter D I hI G C second l u, ordinaryClassicalWriter D I hI G C second m v⟫_ℂ = 0 := by
  exact ((labTerminalClassicalEvolution G C second).inner_map_map _ _).trans
    (labPressedWriter_orthogonal D.toColumns I hI hlm u v)

/-- The normalized stock and ready flag are shared by the ordinary first
detector read and its copy. The field column is the same parity-written
column evolved by the detector and, for the second use, by the native copy. -/
def labTerminalClassicalSupply {K : Hilbert} (J : Split x.H (Register Flag) K)
    (I : Rails ι) (hI : live I) (G C : Unitary x.H x.H) (second : Bool)
    (σ : State x.H) : Supply Lab.Letter x.H K :=
  labSupply_of_orthogonal (labOpening_enter J 1 0 (ordinaryClassicalWriter D I hI G C second)
      (labReady_exhaust x.H))
    (labOpening_enter_orthogonal J 1 0 (ordinaryClassicalWriter D I hI G C second)
      (labReady_exhaust x.H) (ordinaryClassicalWriter_distinct D I hI G C second)) σ

theorem labTerminalClassicalSupply_enter {K : Hilbert} (J : Split x.H (Register Flag) K)
    (I : Rails ι) (hI : live I) (G C : Unitary x.H x.H) (second : Bool)
    (σ : State x.H) (l : Lab.Letter) (v : x.H.E) :
    (labTerminalClassicalSupply D J I hI G C second σ).enter l v =
      J.pair (labTerminalClassicalEvolution G C second (labPressedWriter D.toColumns I hI l v)) (ket none) := by
  change labOpening_enterMap J 1 0 (ordinaryClassicalWriter D I hI G C second) l v = _
  rw [labOpening_enterMap_apply, one_apply_eq_self, zero_apply]
  change _ + pairWith J (ket (some l)) 0 = _
  rw [map_zero, add_zero]
  rfl

private theorem classicalSupplyColumn_basis {K : Hilbert} (J : Split x.H (Register Flag) K)
    (I : Rails ι) (hI : live I) (G C : Unitary x.H x.H) (second : Bool)
    (σ : State x.H) (s : Program) (l : Lab.Letter) (v : x.H.E) :
    labSupplyColumn (labTerminalClassicalSupply D J I hI G C second σ).enter v (basisWord s l) =
      J.pair (labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s l v)) (ket none) := by
  change labSupplyColumn _ v (∑ r, wordCoefficient s l r • ket r) =
    pairWith J (ket none) (labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s l v))
  rw [map_sum]
  simp only [ordinaryWordMap, sum_apply, smul_apply, LinearIsometry.coe_toContinuousLinearMap,
    map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro r _
  rw [labSupplyColumn_apply, labTerminalClassicalSupply_enter]
  rfl

private theorem classicalIdeal_basis (s : Program) (k : Use) (ha : s.accept) (hr : reached s)
    (hw : s.writer) (hc : ¬s.coherent) (hk : k ≠ .entry)
    (m : Lab.Letter) (B : Op (Register Report)) :
    ideal s k B (basisWord s m) = ev (ket (recorded k m)) B • basisWord s m := by
  rw [ideal, ite_eq_left ⟨ha, hr⟩, idealWord, ite_eq_right (fun h => h.1 hw),
    ite_eq_right (not_or.mpr ⟨hc, hk⟩), sum_apply]
  simp only [smul_apply, outer, InnerProductSpace.rankOne_apply]
  rw [Finset.sum_eq_single m]
  · rw [orthonormal_iff_ite.mp (labBasisWord_orthonormal s), ite_eq_left rfl, one_smul]
  · intro l _ hl
    rw [(labBasisWord_orthonormal s).inner_eq_zero hl, zero_smul, smul_zero]
  · simp

/-- For an accepted, reached classical writer, the native detector and
its copy give the ideal report with the full ready flag on the same stock.
The projection tests vacancy only on the addressed input and record rails. -/
theorem labTerminalClassicalSupply_read {K : Hilbert} (J : Split x.H (Register Flag) K)
    (I : Rails ι) (hI : live I) (W : Writers ι)
    (hW : Function.Injective (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2))
    (hIW : Disjoint (range (Function.uncurry I)) (range (fun p : Bool × Bool × Fin 4 => W p.1 p.2.1 p.2.2)))
    (σ : State x.H) {P : Op x.H}
    (hP : ∀ a v, P (D.V a v) = if labTerminalClassicalVacant I W a then D.V a v else 0)
    (hStock : ∀ n, P (σ.vec n) = σ.vec n)
    (s : Program) (ha : s.accept) (hr : reached s) (hw : s.writer) (hc : ¬s.coherent)
    (G C : Unitary x.H x.H) (hG : QG.Canonical.Timing.does D G (.detect s.basis I W))
    (second : Bool) (hC : second = true → QG.Canonical.Timing.does D C (.copy W))
    (Q : Channel x.H (Register Report))
    (hQ : ∀ a v B, Q.pull B (D.V a v) = ev (ket (writerRead W a)) B • D.V a v)
    (B : Op (Register Report)) (F : Op (Register Flag)) :
    (labTerminalClassicalSupply D J I hI G C second σ).output.pull
        (J.left.pull (Q.pull B) * J.right.pull F) =
      ev (ket none) F • ideal s (if second then .second else .first) B := by
  let S := labTerminalClassicalSupply D J I hI G C second σ
  let L := labSupplyIso S.enter S.distinct S.stock
  let k : Use := if second then .second else .first
  let R := J.left.pull (Q.pull B) * J.right.pull F
  let f := ev (ket (none : Flag)) F
  let q (m : Lab.Letter) := ev (ket (recorded k m)) B
  let u (m : Lab.Letter) (n : ℕ) :=
    labTerminalClassicalEvolution G C second (ordinaryWordMap D I hI s m (σ.vec n))
  have hCol (m : Lab.Letter) (n : ℕ) : L (basisWord s m) n = J.pair (u m n) (ket none) :=
    classicalSupplyColumn_basis D J I hI G C second σ s m (σ.vec n)
  have hRead (m : Lab.Letter) (n : ℕ) : Q.pull B (u m n) = q m • u m n :=
    ordinaryTerminal_read_basis D I hI W hW hIW s G C hG second hC Q hQ P hP _ (hStock n) m B
  have hk : k ≠ .entry := by cases second <;> decide
  have hEntries (l m : Lab.Letter) :
      ⟪basisWord s l, S.output.pull R (basisWord s m)⟫_ℂ =
        ⟪basisWord s l, (f • ideal s k B) (basisWord s m)⟫_ℂ := by
    let E := LinearIsometryEquiv.refl ℂ (joint K ℕ).E
    have hPull : (firstChannel E).pull R = amplify ℕ R := by
      apply ContinuousLinearMap.ext
      intro v
      exact firstChannelApply E R v
    change ⟪basisWord s l, sandwich L.toContinuousLinearMap ((firstChannel E).pull R)
      (basisWord s m)⟫_ℂ = _
    rw [hPull, sandwichEntry, smul_apply, classicalIdeal_basis s k ha hr hw hc hk, smul_smul,
      inner_smul_right]
    change ⟪L (basisWord s l), amplify ℕ R (L (basisWord s m))⟫_ℂ =
      (f * q m) * ⟪basisWord s l, basisWord s m⟫_ℂ
    rw [← (lp.hasSum_inner (𝕜 := ℂ) (L (basisWord s l))
      (amplify ℕ R (L (basisWord s m)))).tsum_eq,
      ← L.inner_map_map (basisWord s l) (basisWord s m),
      ← (lp.hasSum_inner (𝕜 := ℂ) (L (basisWord s l)) (L (basisWord s m))).tsum_eq,
      ← tsum_mul_left]
    apply tsum_congr
    intro n
    change ⟪L (basisWord s l) n, R (L (basisWord s m) n)⟫_ℂ =
      (f * q m) * ⟪L (basisWord s l) n, L (basisWord s m) n⟫_ℂ
    rw [hCol l n, hCol m n, mul_apply_eq_comp, J.second, J.first, J.inner, J.inner,
      hRead, inner_smul_right, QG.Scalar.Records.ket_inner, ite_eq_left rfl, mul_one]
    change (q m * ⟪u l n, u m n⟫_ℂ) * f = _
    ac_rfl
  let V := basisWordIso s
  have hV : Function.Surjective V := LinearMap.injective_iff_surjective.mp V.injective
  have hKet (l : Lab.Letter) : V (ket l) = basisWord s l := isoFromKet_ket _ _ _
  have hSandwich : sandwich V.toContinuousLinearMap (S.output.pull R) =
      sandwich V.toContinuousLinearMap (f • ideal s k B) := by
    apply op_ext_ket
    intro l m
    rw [sandwichEntry, sandwichEntry]
    change ⟪V (ket l), S.output.pull R (V (ket m))⟫_ℂ =
      ⟪V (ket l), (f • ideal s k B) (V (ket m))⟫_ℂ
    rw [hKet, hKet]
    exact hEntries l m
  apply ContinuousLinearMap.ext
  intro v
  obtain ⟨v, rfl⟩ := hV v
  apply ext_inner_left ℂ
  intro u'
  obtain ⟨u', rfl⟩ := hV u'
  have h := congrArg (fun T : Op (Register Lab.Letter) => ⟪u', T v⟫_ℂ) hSandwich
  change ⟪u', sandwich V.toContinuousLinearMap (S.output.pull R) v⟫_ℂ =
    ⟪u', sandwich V.toContinuousLinearMap (f • ideal s k B) v⟫_ℂ at h
  rw [sandwichEntry, sandwichEntry] at h
  exact h

end QG.Scalar.Laboratory
