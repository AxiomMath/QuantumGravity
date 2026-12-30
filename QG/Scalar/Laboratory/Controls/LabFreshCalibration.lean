import QG.Scalar.Laboratory.Controls.LabOpeningLocality

/-! Native flagged calibration offers on the original meter and stock.
Only the addresses of the selected writer need to be distinct. -/

noncomputable section

open Set ContinuousLinearMap
open scoped Classical InnerProductSpace

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.Lab Witness Recognition QG.Canonical.Timing
open private columnsHilbertSum from QG.Scalar.Laboratory.Controls.StockState

variable {ι : Type}

/-- At a live record address the original writer doubles the old occupation
and adds the prescribed ready or one-hot digit. -/
theorem labLoadRecord_apply (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last)))
    (f : Flag) (a : ι → ℕ) (b : Bool) (i : Fin 4) :
    loadRecord W last f a (W last b i) = 2 * a (W last b i) + recordDigit b i f := by
  have h : W last b i ∈ recordAddresses W last := ⟨(b, i), rfl⟩
  rw [loadRecord, dite_eq_left h]
  have he : h.choose = (b, i) := hW h.choose_spec
  rw [he]

/-- Occupations away from the selected record are untouched. -/
theorem labLoadRecord_off (W : Writers ι) (last : Bool) (f : Flag) (a : ι → ℕ)
    {i : ι} (hi : i ∉ recordAddresses W last) :
    loadRecord W last f a i = a i := by
  rw [loadRecord, dite_eq_right hi]

private theorem recordDigit_lt_two (b : Bool) (i : Fin 4) (f : Flag) :
    recordDigit b i f < 2 := by
  cases f with
  | none => simp [recordDigit]
  | some l => simp only [recordDigit]; split_ifs <;> omega

private theorem recordDigit_separates {f g : Flag}
    (h : ∀ b i, recordDigit b i f = recordDigit b i g) : f = g := by
  cases f with
  | none =>
    cases g with
    | none => rfl
    | some r =>
      simpa [recordDigit] using h false r.1
  | some l =>
    cases g with
    | none =>
      simpa [recordDigit] using h false l.1
    | some r =>
      have coordinate (b : Bool) : (if b then l.2 else l.1) = (if b then r.2 else r.1) := by
        have hb := h b (if b then l.2 else l.1)
        simpa [recordDigit] using hb.symm
      exact congrArg some (Prod.ext (coordinate false) (coordinate true))

/-- Record parities recover the loaded ready or letter value and division by
two recovers every old addressed occupation. -/
theorem labLoadRecord_injective (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) :
    Function.Injective (fun p : Flag × (ι → ℕ) => loadRecord W last p.1 p.2) := by
  rintro ⟨f, a⟩ ⟨g, d⟩ h
  change loadRecord W last f a = loadRecord W last g d at h
  have hFlag : f = g := by
    apply recordDigit_separates
    intro b i
    have he := congrFun h (W last b i)
    rw [labLoadRecord_apply W last hW, labLoadRecord_apply W last hW] at he
    have hf := recordDigit_lt_two b i f
    have hg := recordDigit_lt_two b i g
    omega
  refine Prod.ext hFlag (funext fun i => ?_)
  have he := congrFun h i
  by_cases hi : i ∈ recordAddresses W last
  · have hquot := congrArg (· / 2) he
    rwa [loadRecord_old W last f a i hi, loadRecord_old W last g d i hi] at hquot
  · rwa [labLoadRecord_off W last f a hi, labLoadRecord_off W last g d hi] at he

/-- On the original ready record, the exact terminal classifier gives
`some none` for the ready input and `some (some l)` for every letter,
including the letter whose two components are zero. -/
theorem labRecordAt_loadRecord_of_ready (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last)))
    (f : Flag) (a : ι → ℕ) (ha : ∀ b, ready (W last b) a) :
    recordAt W last (loadRecord W last f a) = some f := by
  have hd (b : Bool) (i : Fin 4) :
      loadRecord W last f a (W last b i) = recordDigit b i f := by
    rw [labLoadRecord_apply W last hW, ha b i, mul_zero, zero_add]
  cases f with
  | none =>
    have hz : ∀ b, ready (W last b) (loadRecord W last none a) := fun b i => hd b i
    rw [recordAt, ite_eq_left hz]
  | some l =>
    have hNot : ¬∀ b, ready (W last b) (loadRecord W last (some l) a) := by
      intro h
      have he := h false l.1
      rw [hd] at he
      simp [recordDigit] at he
    have hValue : writerValue W (loadRecord W last (some l) a) last l := hd
    have hex : ∃ u, writerValue W (loadRecord W last (some l) a) last u := ⟨l, hValue⟩
    rw [recordAt, ite_eq_right hNot, dite_eq_left hex]
    have he : some hex.choose = some l := by
      apply recordDigit_separates
      intro b i
      exact (hex.choose_spec b i).symm.trans (hValue b i)
    rw [he]

variable {H K : Hilbert}

private theorem labRecordColumns_orthogonal (D : Columns H (ι → ℕ))
    (W : Writers ι) (last : Bool) (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) :
    OrthogonalFamily ℂ (fun _ : ι → ℕ => D.rem.E) (fun a => D.V (loadRecord W last f a)) := by
  have hD : OrthogonalFamily ℂ (fun _ : ι → ℕ => D.rem.E) D.V := D.orthogonal
  exact hD.comp fun a d h =>
    congrArg Prod.snd (labLoadRecord_injective W last hW (a₁ := (f, a)) (a₂ := (f, d)) h)

/-- The original record load as an isometry on the full physical space. -/
def labRecordWriter (D : Columns H (ι → ℕ)) (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) : Iso H H :=
  (labRecordColumns_orthogonal D W last hW f).linearIsometry.comp
    (columnsHilbertSum D).linearIsometryEquiv.toLinearIsometry

theorem labRecordWriter_apply (D : Columns H (ι → ℕ)) (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) (f : Flag) (a : ι → ℕ) (v : D.rem.E) :
    labRecordWriter D W last hW f (D.V a v) = D.V (loadRecord W last f a) v := by
  let U := (columnsHilbertSum D).linearIsometryEquiv
  have hU : U (D.V a v) = lp.single 2 a v := by
    apply U.symm.injective
    rw [U.symm_apply_apply, (columnsHilbertSum D).linearIsometryEquiv_symm_apply_single]
  change (labRecordColumns_orthogonal D W last hW f).linearIsometry (U (D.V a v)) = _
  rw [hU, OrthogonalFamily.linearIsometry_apply_single]

/-- Different record inputs, including ready, write into orthogonal ranges
on the full carrier. -/
theorem labRecordWriter_orthogonal (D : Columns H (ι → ℕ)) (W : Writers ι) (last : Bool)
    (hW : Function.Injective (Function.uncurry (W last))) :
    OrthogonalFamily ℂ (fun _ : Flag => H.E) (labRecordWriter D W last hW) := by
  intro f g hfg v u
  let F := (labRecordWriter D W last hW f).toContinuousLinearMap
  let G := (labRecordWriter D W last hW g).toContinuousLinearMap
  have hFG : F.adjoint.comp G = 0 := by
    apply onTotal (labColumnTotal D)
    rintro ⟨d, z⟩
    change F.adjoint (G (D.V d z)) = 0
    apply eqByTotal (labColumnTotal D)
    rintro ⟨a, p⟩
    change ⟪D.V a p, F.adjoint (G (D.V d z))⟫_ℂ = ⟪D.V a p, 0⟫_ℂ
    rw [adjoint_inner_right, inner_zero_right]
    change ⟪labRecordWriter D W last hW f (D.V a p), labRecordWriter D W last hW g (D.V d z)⟫_ℂ = 0
    rw [labRecordWriter_apply, labRecordWriter_apply]
    exact D.orthogonal _ _ (fun h =>
      hfg (congrArg Prod.fst (labLoadRecord_injective W last hW (a₁ := (f, a)) (a₂ := (g, d)) h))) p z
  change ⟪F v, G u⟫_ℂ = 0
  rw [← adjoint_inner_right, show F.adjoint (G u) = 0 from DFunLike.congr_fun hFG u, inner_zero_right]

variable {β : Type} [Fintype β]

private theorem labFresh_flag_inner (f g : Option β) :
    ⟪(ket f : (Register (Option β)).E),ket g⟫_ℂ = if f = g then 1 else 0 := by
  exact orthonormal_iff_ite.mp (EuclideanSpace.basisFun (Option β) ℂ).orthonormal f g

private def labFresh_enterMap (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H) (l : β) : Between H K :=
  (pairWith J (ket none)).comp ((V l).toContinuousLinearMap.comp P) +
    (pairWith J (ket (some l))).comp Q

private theorem labFresh_enterMap_apply (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H) (l : β) (v : H.E) :
    labFresh_enterMap J P Q V l v =
      J.pair (V l (P v)) (ket none) + J.pair (Q v) (ket (some l)) := rfl

private theorem labFresh_enterMap_inner (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H) (l k : β) (u v : H.E) :
    ⟪labFresh_enterMap J P Q V l u, labFresh_enterMap J P Q V k v⟫_ℂ =
      ⟪V l (P u), V k (P v)⟫_ℂ + if l = k then ⟪Q u, Q v⟫_ℂ else 0 := by
  simp only [labFresh_enterMap_apply, inner_add_left, inner_add_right, J.inner]
  rw [labFresh_flag_inner none none, labFresh_flag_inner none (some k),
    labFresh_flag_inner (some l) none, labFresh_flag_inner (some l) (some k)]
  by_cases e : l = k <;> simp [e]

private def labFresh_enter (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H)
    (h : P.adjoint * P + Q.adjoint * Q = 1) (l : β) : Iso H K :=
  ⟨(labFresh_enterMap J P Q V l).toLinearMap, fun v => by
    change ‖labFresh_enterMap J P Q V l v‖ = ‖v‖
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ),
      InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) v,
      labFresh_enterMap_inner, ite_eq_left rfl, (V l).inner_map_map]
    rw [← P.adjoint_inner_right v (P v), ← Q.adjoint_inner_right v (Q v), ← inner_add_right]
    change (⟪v, (P.adjoint * P + Q.adjoint * Q) v⟫_ℂ).re = _
    rw [h, one_apply_eq_self]
    rfl⟩

private theorem labFresh_enter_orthogonal (J : Split H (Register (Option β)) K)
    (P Q : Op H) (V : β → Iso H H) (h : P.adjoint * P + Q.adjoint * Q = 1)
    (hV : ∀ l k, l ≠ k → ∀ u v, ⟪V l u, V k v⟫_ℂ = 0)
    (l k : β) (hlk : l ≠ k) (u v : H.E) :
    ⟪labFresh_enter J P Q V h l u, labFresh_enter J P Q V h k v⟫_ℂ = 0 := by
  change ⟪labFresh_enterMap J P Q V l u, labFresh_enterMap J P Q V k v⟫_ℂ = 0
  rw [labFresh_enterMap_inner, hV l k hlk, ite_eq_right hlk, add_zero]

variable {c : Constants} {x : Realized c} {w : Field x} {A : OscFrame w ι} {L : Pilot ι}

private def labFresh_of_writer {press : β → (ι → ℕ) → ι → ℕ}
    (J : Split x.H (Register (Option β)) K) (σ : State x.H)
    (P Q : Op x.H) (h : P.adjoint * P + Q.adjoint * Q = 1) (V : β → Iso x.H x.H)
    (hV : OrthogonalFamily ℂ (fun _ : β => x.H.E) V)
    (hWrite : ∀ l a v, V l (A.V a v) = A.V (press l a) v) : Fresh A press where
  joint := K
  split := J
  supply := labSupply_of_orthogonal (labFresh_enter J P Q V h)
    (labFresh_enter_orthogonal J P Q V h hV) σ
  accept := P
  reject := Q
  write := V
  doubles := hWrite
  offer := labFresh_enterMap_apply J P Q V

private def labFresh_of_angle {press : β → (ι → ℕ) → ι → ℕ}
    (J : Split x.H (Register (Option β)) K) (W : Dials A L) (σ : State x.H)
    (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (V : β → Iso x.H x.H)
    (hV : OrthogonalFamily ℂ (fun _ : β => x.H.E) V)
    (hWrite : ∀ l a v, V l (A.V a v) = A.V (press l a) v) : Fresh A press :=
  labFresh_of_writer J σ _ _ (labOpeningAngle_complete W.joint n S tag t) V hV hWrite

private theorem labFresh_of_angle_control {press : β → (ι → ℕ) → ι → ℕ}
    (J : Split x.H (Register (Option β)) K) (W : Dials A L) (σ : State x.H)
    {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) (V : β → Iso x.H x.H)
    (hV : OrthogonalFamily ℂ (fun _ : β => x.H.E) V)
    (hWrite : ∀ l a v, V l (A.V a v) = A.V (press l a) v) :
    (labFresh_of_angle J W σ n S tag t V hV hWrite).control W n S t tag :=
  ⟨labOpeningAngle n S tag t, labOpeningAngle_smooth n S tag t,
    fun y => ⟨labOpeningAngle_range n S tag t y, labOpeningAngle_inner hn, labOpeningAngle_outer hn⟩,
    rfl, rfl⟩

/-- The exact parity calibration on the supplied entrance meter and mixed
stock, with the accepted flag and every rejected-letter flag retained. -/
def labFreshAnglePressed (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) :
    Fresh A (pressed I) :=
  labFresh_of_angle J W σ n S tag t (labPressedWriter A.toColumns I hI)
    (labPressedWriter_orthogonal A.toColumns I hI) (labPressedWriter_apply A.toColumns I hI)

/-- The exact record calibration on the same physical entrance meter and
mixed stock. Its retained flag distinguishes acceptance from rejection of
each input, including rejection of the ready input. -/
def labFreshAngleRecord (J : Split x.H (Register (Option Flag)) K) (D : Dials A L)
    (W : Writers ι) (last : Bool) (hW : Function.Injective (Function.uncurry (W last)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) : Fresh A (loadRecord W last) :=
  labFresh_of_angle J D σ n S tag t (labRecordWriter A.toColumns W last hW)
    (labRecordWriter_orthogonal A.toColumns W last hW) (labRecordWriter_apply A.toColumns W last hW)

theorem labFreshAnglePressed_control (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (σ : State x.H) {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) :
    (labFreshAnglePressed J W I hI σ n S tag t).control W n S t tag :=
  labFresh_of_angle_control J W σ hn S tag t _ _ _

theorem labFreshAngleRecord_control (J : Split x.H (Register (Option Flag)) K) (D : Dials A L)
    (W : Writers ι) (last : Bool) (hW : Function.Injective (Function.uncurry (W last)))
    (σ : State x.H) {n : ℕ} (hn : 0 < n) (S : ℝ) (tag : ℤ) (t : ℝ) :
    (labFreshAngleRecord J D W last hW σ n S tag t).control D n S t tag :=
  labFresh_of_angle_control J D σ hn S tag t _ _ _


/-- The rail calibration uses the same entering map as the main angle
opening when both are given the same meter, stock, split and rails. -/
theorem labFreshAnglePressed_enter_eq (J : Split x.H (Register Flag) K) (W : Dials A L)
    (I : Rails ι) (hI : live I) (hSpare : Disjoint (range L) (range (Function.uncurry I)))
    (σ : State x.H) (n : ℕ) (S : ℝ) (tag : ℤ) (t : ℝ) (l : Lab.Letter) (v : x.H.E) :
    (labFreshAnglePressed J W I hI σ n S tag t).supply.enter l v =
      (labAngleOpening J W I hI hSpare σ n S tag t).supply.enter l v := rfl

variable [Fintype ι]

private theorem addressed_size_pos {T : Installation w ι} {S : ℝ} {n : ℕ}
    (h : Addressed T S n) : 0 < n := by
  by_contra! hn
  have hn₀ := Nat.eq_zero_of_le_zero hn
  have hd := h.1.1
  simp [hn₀, cell, link] at hd

/-- The exact standby parity offer. Choose station one for the direct
alternative and station zero for the transverse alternative. -/
theorem labStandbyFresh_exists (J : Split x.H (Register Flag) K)
    (T : Installation w ι) {z : Check} {j n : ℕ} {C : ℝ}
    {grid : TrialGrid T.modes} {y : Means ι} (direct : Bool) (σ : State x.H) (t : ℝ)
    (hz : z.port = .standby) (hT : Addressed T (physicalS j) n)
    (hLit : trialLighting T z (physicalS j) n C grid y) :
    ∃ o : Fresh T.modes (pressed (T.station (if direct then 1 else 0))),
      o.supply.stock = σ ∧
      o.control (grid.entrance direct).dials n (physicalS j) t (grid.entrance direct).tag ∧
      o.supply.localAt o.split (supportedLabels x
        (Metric.ball (c.length • z.centre (physicalS j) n direct) (c.length * cell (physicalS j) n))) := by
  have hn := addressed_size_pos hT
  let station := if direct then 1 else 0
  have hStation : station ≤ n := by
    cases direct
    · exact Nat.zero_le n
    · exact hn
  let hI := (hT.2.1 station hStation).1
  let p := grid.entrance direct
  let o := labFreshAnglePressed J p.dials (T.station station) hI σ n (physicalS j) p.tag t
  have hCtrl := labFreshAnglePressed_control J p.dials (T.station station) hI σ hn (physicalS j) p.tag t
  exact ⟨o, rfl, hCtrl, labTrialStandby_localAt T direct hz hT hLit o hCtrl⟩

/-- The exact paired parity offer on the entry rails or the installed
transverse side, using the selected original entrance meter. -/
theorem labPairedFresh_exists (J : Split x.H (Register Flag) K)
    (T : Installation w ι) {z : Check} {j n : ℕ} {C : ℝ}
    {grid : TrialGrid T.modes} {y : Means ι} (direct : Bool) (side : Rails ι) (σ : State x.H) (t : ℝ)
    (hz : z.port = .paired) (hT : Addressed T (physicalS j) n)
    (hSide : located T.shapes side (c.length • z.centre (physicalS j) n false)
      (c.length * cell (physicalS j) n))
    (hLit : trialLighting T z (physicalS j) n C grid y) :
    ∃ o : Fresh T.modes (pressed (if direct then T.rails z.site .entry else side)),
      o.supply.stock = σ ∧
      o.control (grid.entrance direct).dials n (physicalS j) t (grid.entrance direct).tag ∧
      o.supply.localAt o.split (supportedLabels x
        (Metric.ball (c.length • z.centre (physicalS j) n direct) (c.length * cell (physicalS j) n))) := by
  let I := if direct then T.rails z.site .entry else side
  have hI : live I := by
    cases direct
    · exact hSide.1
    · exact ((hT.2.2 z.site).2.2.2.1 Use.entry).1
  let p := grid.entrance direct
  let o := labFreshAnglePressed J p.dials I hI σ n (physicalS j) p.tag t
  have hCtrl := labFreshAnglePressed_control J p.dials I hI σ (addressed_size_pos hT) (physicalS j) p.tag t
  exact ⟨o, rfl, hCtrl, labTrialPaired_localAt T direct side hz hT hSide hLit o hCtrl⟩

/-- The exact direct memory offer on its selected addressed layer. -/
theorem labMemoryFresh_exists (J : Split x.H (Register Flag) K)
    (T : Installation w ι) {z : Check} {j n : ℕ} {C : ℝ}
    {grid : TrialGrid T.modes} {y : Means ι} (last : Bool) (σ : State x.H) (t : ℝ)
    (hz : z.port = .memory last) (hT : Addressed T (physicalS j) n)
    (hLit : trialLighting T z (physicalS j) n C grid y) :
    ∃ o : Fresh T.modes (pressed (T.rails z.site (if last then .second else .first))),
      o.supply.stock = σ ∧
      o.control (grid.entrance true).dials n (physicalS j) t (grid.entrance true).tag ∧
      o.supply.localAt o.split (supportedLabels x
        (Metric.ball (c.length • z.centre (physicalS j) n true) (c.length * cell (physicalS j) n))) := by
  let layer := if last then Use.second else Use.first
  let I := T.rails z.site layer
  let hI := ((hT.2.2 z.site).2.2.2.1 layer).1
  let p := grid.entrance true
  let o := labFreshAnglePressed J p.dials I hI σ n (physicalS j) p.tag t
  have hCtrl := labFreshAnglePressed_control J p.dials I hI σ (addressed_size_pos hT) (physicalS j) p.tag t
  exact ⟨o, rfl, hCtrl, labTrialMemory_localAt T last hz hT hLit o hCtrl⟩

/-- The exact direct record offer on its selected addressed layer.
Distinctness on that layer is inherited from the installed addresses. -/
theorem labRecordFresh_exists (J : Split x.H (Register (Option Flag)) K)
    (T : Installation w ι) {z : Check} {j n : ℕ} {C : ℝ}
    {grid : TrialGrid T.modes} {y : Means ι} (last : Bool) (σ : State x.H) (t : ℝ)
    (hz : z.port = .record last) (hT : Addressed T (physicalS j) n)
    (hLit : trialLighting T z (physicalS j) n C grid y) :
    ∃ o : Fresh T.modes (loadRecord (T.write z.site) last),
      o.supply.stock = σ ∧
      o.control (grid.entrance true).dials n (physicalS j) t (grid.entrance true).tag ∧
      o.supply.localAt o.split (supportedLabels x
        (Metric.ball (c.length • z.centre (physicalS j) n true) (c.length * cell (physicalS j) n))) := by
  let W := T.write z.site
  have hW : Function.Injective (Function.uncurry (W last)) := by
    intro a b he
    have h := (hT.2.2 z.site).2.2.2.2.1
    exact congrArg Prod.snd (h (a₁ := (last, a)) (a₂ := (last, b)) he)
  let p := grid.entrance true
  let o := labFreshAngleRecord J p.dials W last hW σ n (physicalS j) p.tag t
  have hCtrl := labFreshAngleRecord_control J p.dials W last hW σ (addressed_size_pos hT) (physicalS j) p.tag t
  exact ⟨o, rfl, hCtrl, labTrialRecord_localAt T last hz hT hLit o hCtrl⟩

end QG.Scalar.Laboratory
