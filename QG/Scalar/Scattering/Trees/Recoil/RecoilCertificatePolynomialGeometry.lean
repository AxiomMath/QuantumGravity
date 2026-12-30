import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialArithmetic
import QG.Scalar.Scattering.Trees.Recoil.RecoilCertificatePolynomialLocal

/-! A symbolic stage certificate checks only the subset ranks used by that stage. -/
namespace QG.Scalar.Scattering.RecoilCertificatePolynomial
open ScalarModel
open RecoilCertificate (Subset fromMask maskOf masks indices mem_indices)

def maskRank (m : ℕ) : ℕ := (fromMask m).card

def MaskAgree {V : Type} (k : ℕ) (f g : ℕ → V) : Prop :=
  ∀ m ∈ masks, maskRank m ≤ k → f m = g m

theorem MaskAgree.toSubsets {V : Type} {k : ℕ} {f g : ℕ → V} (h : MaskAgree k f g) :
    Agree k (read f) (read g) := by
  intro A hA
  exact h (maskOf A) (maskOf_mem A) (by simpa only [maskRank, fromMask_maskOf] using hA)

theorem MaskAgree.map {V V' : Type} {k : ℕ} {f g : ℕ → V} (h : MaskAgree k f g)
    (F : V → V') : MaskAgree k (fun m => F (f m)) (fun m => F (g m)) :=
  fun m hm hk => congrArg F (h m hm hk)

def limitCheck (k : ℕ) (p : ℕ → Bool) (m : ℕ) : Bool := if maskRank m ≤ k then p m else true

theorem limit_true {k m : ℕ} {p : ℕ → Bool}
    (h : limitCheck k p m = true) (hk : maskRank m ≤ k) : p m = true := by
  simpa only [limitCheck, ite_eq_left hk] using h

variable {K : Type} [DecidableEq K]

def checkScalar (f g : ℕ → K) (m : ℕ) : Bool := decide (f m = g m)

def checkVector (f g : ℕ → Index → K) (m : ℕ) : Bool :=
  indices.all fun i => decide (f m i = g m i)

def checkMatrix (f g : MaskTensor K) (m : ℕ) : Bool :=
  indices.all fun i => indices.all fun j => decide (f m i j = g m i j)

def checkConnection (f g : MaskConnection K) (m : ℕ) : Bool :=
  indices.all fun a => indices.all fun i => indices.all fun j => decide (f a i j m = g a i j m)

def checkMode (f g : ℕ → JetMode K) (m : ℕ) : Bool :=
  checkMatrix (fun n => (f n).1) (fun n => (g n).1) m &&
    checkScalar (fun n => (f n).2) (fun n => (g n).2) m

theorem scalar_checked {k : ℕ} {f g : ℕ → K}
    (h : ∀ m ∈ masks, limitCheck k (checkScalar f g) m = true) : MaskAgree k f g :=
  fun m hm hk => of_decide_eq_true (limit_true (h m hm) hk)

theorem vector_checked {k : ℕ} {f g : ℕ → Index → K}
    (h : ∀ m ∈ masks, limitCheck k (checkVector f g) m = true) : MaskAgree k f g :=
  fun m hm hk => funext fun i =>
    of_decide_eq_true (List.all_eq_true.mp (limit_true (h m hm) hk) i (mem_indices i))

theorem matrix_checked {k : ℕ} {f g : MaskTensor K}
    (h : ∀ m ∈ masks, limitCheck k (checkMatrix f g) m = true) : MaskAgree k f g :=
  fun m hm hk => funext fun i => funext fun j => of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp (limit_true (h m hm) hk) i (mem_indices i)) j (mem_indices j))

theorem connection_checked {k : ℕ} {f g : MaskConnection K}
    (h : ∀ m ∈ masks, limitCheck k (checkConnection f g) m = true) :
    ∀ a i j, MaskAgree k (f a i j) (g a i j) := by
  intro a i j m hm hk
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (limit_true (h m hm) hk) a (mem_indices a)) i (mem_indices i)) j (mem_indices j))

theorem mode_checked {k : ℕ} {f g : ℕ → JetMode K}
    (h : ∀ m ∈ masks, limitCheck k (checkMode f g) m = true) : MaskAgree k f g := by
  intro m hm hk
  have he := Bool.and_eq_true_iff.mp (limit_true (h m hm) hk)
  refine Prod.ext (funext fun i => funext fun j => ?_) (of_decide_eq_true he.2)
  exact of_decide_eq_true
    (List.all_eq_true.mp (List.all_eq_true.mp he.1 i (mem_indices i)) j (mem_indices j))

structure GeometryRows (K : Type) where
  g : MaskTensor K
  h : MaskTensor K
  det : ℕ → K
  vol : ℕ → K
  Γ : MaskConnection K
  R : MaskTensor K
  T : MaskTensor K

variable [CommRing K]

structure GeometryChecked (k : ℕ) (half : K) (d : ℕ → Index → K) (u : ℕ → JetMode K)
    (rows : GeometryRows K) : Prop where
  g : MaskAgree k rows.g (metricStep u)
  h : MaskAgree k rows.h (inverseStep rows.g rows.h)
  det : MaskAgree k rows.det (determinant rows.g)
  vol : MaskAgree k rows.vol (volumeStep half rows.det rows.vol)
  Γ : ∀ a i j, MaskAgree k (rows.Γ a i j) (christoffel half d rows.g rows.h a i j)
  R : MaskAgree k rows.R (ricci d rows.Γ)
  T : MaskAgree k rows.T (grad d (fun m => (u m).2))

omit [DecidableEq K] in
def canonicalMetric (u : ℕ → JetMode K) := jetMetric 1 (read u)

omit [DecidableEq K] in
def canonicalInverse (u : ℕ → JetMode K) := inverseMetricJet (canonicalMetric u)

omit [DecidableEq K] in
def canonicalΓ (half : K) (d : ℕ → Index → K) (u : ℕ → JetMode K) :=
  jetChristoffel half (read d) (canonicalMetric u) (canonicalInverse u)

omit [DecidableEq K] in
def canonicalVolume (half : K) (u : ℕ → JetMode K) :=
  volumeFactorJetWithHalf half (metricDeterminantJet (canonicalMetric u))

omit [DecidableEq K] in
def canonicalRicci (half : K) (d : ℕ → Index → K) (u : ℕ → JetMode K) :=
  fun A => (-1 : K) • jetRicci (read d) (canonicalΓ half d u) A

omit [DecidableEq K] in
def canonicalGrad (d : ℕ → Index → K) (u : ℕ → JetMode K) :=
  fun A => (-1 : K) • jetGradProduct (read d) (fun B => (read u B).2) A

omit [DecidableEq K] in
structure GeometryCorrect (k : ℕ) (half : K) (d : ℕ → Index → K) (u : ℕ → JetMode K)
    (rows : GeometryRows K) : Prop where
  g : Agree k (read rows.g) (canonicalMetric u)
  h : Agree k (read rows.h) (canonicalInverse u)
  det : Agree k (read rows.det) (metricDeterminantJet (canonicalMetric u))
  vol : Agree k (read rows.vol) (canonicalVolume half u)
  Γ : ∀ a i j, Agree k (readΓ rows.Γ a i j) (canonicalΓ half d u a i j)
  R : Agree k (read rows.R) (canonicalRicci half d u)
  T : Agree k (read rows.T) (canonicalGrad d u)

theorem GeometryChecked.sound {k : ℕ} {half : K} {d : ℕ → Index → K} {u : ℕ → JetMode K}
    {rows : GeometryRows K} (proof : GeometryChecked k half d u rows) :
    GeometryCorrect k half d u rows := by
  have hg : Agree k (read rows.g) (canonicalMetric u) :=
    proof.g.toSubsets.trans (Agree.of_eq (read_metricStep u))
  have hh : Agree k (read rows.h) (canonicalInverse u) :=
    inverse_agrees hg (fun A hA => (proof.h.toSubsets A hA).trans (read_inverseStep rows.g rows.h A))
  have hdet : Agree k (read rows.det) (metricDeterminantJet (canonicalMetric u)) :=
    proof.det.toSubsets.trans ((Agree.of_eq (read_determinant rows.g)).trans (det_agrees hg))
  have hvol : Agree k (read rows.vol) (canonicalVolume half u) :=
    volume_agrees half hdet
      (fun A hA => (proof.vol.toSubsets A hA).trans (read_volumeStep half rows.det rows.vol A))
  have hΓ (a i j : Index) : Agree k (readΓ rows.Γ a i j) (canonicalΓ half d u a i j) := by
    refine (proof.Γ a i j).toSubsets.trans ?_
    exact (Agree.of_eq (congrFun (congrFun (congrFun (read_christoffel half d rows.g rows.h) a) i) j)).trans
      (christoffel_agrees half (read d) hg hh a i j)
  have hR : Agree k (read rows.R) (canonicalRicci half d u) :=
    proof.R.toSubsets.trans ((Agree.of_eq (read_ricci d rows.Γ)).trans
      ((ricci_agrees (read d) hΓ).map ((-1 : K) • ·)))
  have hT : Agree k (read rows.T) (canonicalGrad d u) :=
    proof.T.toSubsets.trans (Agree.of_eq (read_grad d (fun m => (u m).2)))
  exact ⟨hg, hh, hdet, hvol, hΓ, hR, hT⟩

end QG.Scalar.Scattering.RecoilCertificatePolynomial
