import QG.Construction.Elementary
import QG.Recognition.Operators

/-! Volume I · The two maps. A fit of the cut Hamiltonian is moved by the field
identification on the left. Transport the actual successive domains before applying the
bounded comparison and recognition theorems. -/

noncomputable section
open Filter
namespace QG.Witness
open ScalarModel Construction Recognition

variable {hbar : ℝ} {C D : Continuum hbar} {J : Unitary C.H D.H} {n : ℕ}

private theorem flightBound (ζ : ℂ) (hζ : 0 ≤ ζ.re) :
    IsBoundedBorel (fun e : ℝ => Complex.exp (-ζ * (max 0 e : ℝ))) := by
  refine ⟨by fun_prop, 1, fun e => ?_⟩
  rw [Complex.norm_exp, Real.exp_le_one_iff]
  simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hζ) (le_max_left _ _)

private theorem moveBounded (A : Op C.H) (B : Op D.H) (v w : C.H.E)
    (he : J (A v) = B (J v)) :
    Graph (everywhere A) v w ↔ Graph (everywhere B) (J v) (J w) := by
  rw [everywhereGraph, everywhereGraph, ← he, J.injective.eq_iff]

theorem moveInsertion (h : Intertwines C D J) (p : Params n) (a : Fin n → ℝ)
    (l : Fin n × Insertion) (v w : C.H.E) :
    Graph (insertOp C.D p a l) v w ↔ Graph (insertOp D.D p a l) (J v) (J w) := by
  rcases l with ⟨i, _ | _ | _ | _⟩
  · exact (generatorTransport h v w).1
  · let ζ := (p i).2.2.val + Complex.I * (a i / hbar : ℝ)
    have hζ : 0 ≤ ζ.re := by simpa [ζ] using (p i).2.2.property
    exact moveBounded _ _ v w (transferBounded (energyTransport h) (flightBound ζ hζ) v).symm
  · let z := (p i).1 + a i • (p i).2.1
    exact moveBounded (C.D.S.act (.disp z)).toLinearIsometry.toContinuousLinearMap
      (D.D.S.act (.disp z)).toLinearIsometry.toContinuousLinearMap v w (h.2.1 _ v)
  · exact (generatorTransport h v w).2.1 _

private theorem moveProduct (h : Intertwines C D J) (p : Params n) (a : Fin n → ℝ)
    (w : Pattern n) (v : C.H.E)
    (hv : Targets.Evaluates (w.map (insertOp C.D p a)) C.D.S.vacuum v) :
    Targets.Evaluates (w.map (insertOp D.D p a)) D.D.S.vacuum (J v) := by
  induction w generalizing v with
  | nil => exact h.1.symm.trans (congrArg J (show C.D.S.vacuum = v from hv))
  | cons l w ih =>
    obtain ⟨u, hu, hop⟩ := hv
    obtain ⟨hm, he⟩ := (moveInsertion h p a l u v).mp ⟨u.property, hop⟩
    exact ⟨⟨_, hm⟩, ih _ hu, he⟩

theorem moveColumn (h : Intertwines C D J) {w : Pattern n} {p : Params n}
    {d : List (Fin n)} {a : Fin n → ℝ} {v : C.H.E} (hv : ColumnAt C.D w p d a v) :
    ColumnAt D.D w p d a (J v) := by
  induction d generalizing a v with
  | nil => exact moveProduct h p a w v hv
  | cons i d ih =>
    obtain ⟨u, hu, hd⟩ := hv
    let T := J.toLinearIsometry.toContinuousLinearMap.restrictScalars ℝ
    exact ⟨J ∘ u, T.hasFDerivAt.comp_hasDerivAt 0 hu, fun t => ih (hd t)⟩

theorem moveForm (h : Intertwines C D J) {v w : C.H.E} {b : ℂ}
    (hf : C.D.energy.form v w b) : D.D.energy.form (J v) (J w) b := by
  obtain ⟨u, t, hu, ht, hb⟩ := hf
  have hr := transferGraph (energyTransport h)
    (show Measurable (fun e : ℝ => (Real.sqrt e : ℂ)) by fun_prop)
  exact ⟨J u, J t, (hr _ _).mp hu, (hr _ _).mp ht, (J.inner_map_map u t).trans hb⟩

theorem moveClose (h : Intertwines C D J) {H : Hilbert} {A : Dynamics H hbar}
    {U : Unitary H C.H} {w w' : Pattern n} {d d' : List (Fin n)}
    {p : Params n} {a : Fin n → ℝ} {ε : ℝ}
    (hcol : ColumnClose A C.D U w w' d d' p a ε) :
    ColumnClose A D.D (U.trans J) w w' d d' p a ε := by
  obtain ⟨u, v, x, y, b, b', hu, hv, hx, hy, ex, ey, hf, hf', e⟩ := hcol
  refine ⟨u, v, J x, J y, b, b', hu, hv, moveColumn h hx, moveColumn h hy,
    ?_, ?_, hf, moveForm h hf', e⟩
  · rwa [LinearIsometryEquiv.trans_apply, ← map_sub, J.norm_map]
  · rwa [LinearIsometryEquiv.trans_apply, ← map_sub, J.norm_map]

variable {c : Constants} {P Q : Continuum c.hbar} {V : Unitary P.H Q.H}
    {r : Regulator c} {U : Placement r P}

def movePlacement (V : Unitary P.H Q.H) (U : Placement r P) : Placement r Q :=
  fun a => (U a).trans V

theorem moveRectangle (h : Intertwines P Q V) {bg bs : ℕ}
    {level : Setting bg bs r.series.threshold → Level}
    (a : Rectangle r P U bg bs level) :
    Rectangle r Q (movePlacement (Q := Q) V U) bg bs level := by
  refine ⟨a.simple, ?_⟩
  intro n w w' d d' K hK ε hε
  obtain ⟨N, hN⟩ := a.columns n w w' d d' K hK ε hε
  exact ⟨N, fun i hg hs z hz => moveClose h (hN i hg hs z hz)⟩

/-- Only the continuum side of the comparison moves. In particular
`degree.oriented` at every fixed site still uses the identity. -/
def moveApproximation (h : Intertwines P Q V) (a : Approximation c P) : Approximation c Q where
  plan := a.plan
  operators := a.operators
  place := movePlacement V a.place
  degree := a.degree
  finite g s := moveRectangle h (a.finite g s)
  entire g s := moveRectangle h (a.entire g s)

end QG.Witness
