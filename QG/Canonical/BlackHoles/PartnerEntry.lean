import QG.Canonical.BlackHoles.PartnerSplit
import QG.Canonical.BlackHoles.PartnerWalk
import QG.Canonical.BlackHoles.OldSource

/-! Volume V · The two finite signs use counting coordinates on the first frame and
probability characters on the second frame. The first scalar sign is packed in character
basis. -/

noncomputable section
open MeasureTheory
open scoped Classical
namespace QG.Canonical.PartnerEntry
open ScalarModel ScalarModel.BH ScalarModel.BH.IdleLaw ScalarModel.Null PartnerFrame

variable {c : Constants} {x : Realized c} {H : Harmonics} {F : Barrier}
    {s : ScalarModel.BH.IdleLaw.Setting} {d : Mesh s} {gates : Gates F d}
    {m n : ℕ} {L : BH.IdleLaw.Frames s n (dimension d m)}
    {D : PartnerFrame.Data s L.μ} {P : PartnerPorts.Data x H F d D}

structure Admission (W : PartnerSplit.Data P) (S : BH.OldSource.Sections x L) where
  rotate : Mat3 → Signs → Unitary (Dits n) (Dits n)
  unsigned : ∀ g, spinFrame g → rotate g (false,false) = L.rotate g
  action : ∀ g, spinFrame g → ∀ a v, W.full g a (S.pre v) = S.pre (rotate g a v)
  reproduce : ∀ g h, spinFrame g → spinFrame h → ∀ a b : Signs,
    ∑ j : D.Index, D.partner L.χ g a j * D.section j h b =
      if a = b then 2 * (L.χ (g.transpose*h) : ℂ) else 0

variable {W : PartnerSplit.Data P} {S : BH.OldSource.Sections x L}
  {Y : Walk x H gates} (A : Admission W S) (Z : PartnerWalk.Data Y P)

/-- The factor 1/2 converts probability Haar on the four first signs
to counting measure. The partner index is independent of the active row. -/
def seed (g : Mat3) (a : Signs) (v : (Dits n).E) : Z.K.E :=
  let u := L.enter ((A.rotate g a).symm v)
  ∑ i, ∑ j : D.Index,
    (u i * D.partner L.χ g a j / 2) • Z.body m i (some j) x.o

def scalarFourier (a : Signs) (b : Bool) : ℂ :=
  character (false,a.2) (false,b) / (Real.sqrt 2 : ℝ)

end QG.Canonical.PartnerEntry
