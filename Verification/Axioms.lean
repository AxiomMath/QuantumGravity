import Theorems
import Lean

/-! Check the expected types and all transitive axiom dependencies of the public theorems. -/

set_option autoImplicit false

open Lean in
private def directDependencies (ci : ConstantInfo) : Array Name := Id.run do
  let mut refs := ci.type.getUsedConstants
  if let some body := ci.value? true then
    refs := refs ++ body.getUsedConstants
  match ci with
  | .inductInfo i => refs := refs ++ i.all.toArray ++ i.ctors.toArray
  | .ctorInfo c => refs := refs.push c.induct
  | .recInfo r =>
    refs := refs ++ r.all.toArray
    for rule in r.rules do
      refs := (refs.push rule.ctor) ++ rule.rhs.getUsedConstants
  | _ => pure ()
  return refs

syntax "verify_theorems" ("#verify " ident " : " term)+ : command

open Lean Elab Command in
elab_rules : command
| `(verify_theorems $[#verify $decl:ident : $spec:term]*) => do
  let numbered := (List.range 10).map fun i => Name.str `QG.Theorems s!"theorem{i + 1}"
  unless decl.toList.map (·.getId) == numbered ++ [`QG.Theorems.threeToTen] do
    throwError "expected the ten numbered theorems in order and their joint result"
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let kernel := (← getEnv).toKernelEnv
  -- Share direct edges only. Each theorem needs its own complete traversal,
  -- including both directions of the inductive and constructor dependency.
  let mut edges : Std.HashMap Name (Array Name) := {}
  for id in decl, statement in spec do
    let name := id.getId
    let some (.thmInfo thm) := kernel.find? name
      | throwErrorAt id "missing theorem {name}"
    let expected ← liftTermElabM do
      let type ← Term.elabType statement
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars type
    unless thm.levelParams.isEmpty && Expr.equal thm.type expected do
      throwErrorAt id "{name} has type\n  {thm.type}\nexpected\n  {expected}"
    let mut pending := #[name]
    let mut seen : NameHashSet := {}
    let mut axioms := #[]
    while let some n := pending.back? do
      pending := pending.pop
      if seen.contains n then continue
      seen := seen.insert n
      let some ci := kernel.find? n
        | throwErrorAt id "{name} has a missing dependency {n}"
      if ci.isAxiom then
        unless allowed.contains n do
          throwErrorAt id "{name} depends on unexpected axiom {n}"
        axioms := axioms.push n
      if let some refs := edges[n]? then
        pending := pending ++ refs
      else
        let refs := directDependencies ci
        edges := edges.insert n refs
        pending := pending ++ refs
    logInfoAt id m!"{name} uses {axioms.qsort Name.lt}"

open QG QG.ScalarModel

verify_theorems
#verify QG.Theorems.theorem1 : QG.ScalarModel.Criterion

#verify QG.Theorems.theorem2 : QG.ScalarModel.Elementary

#verify QG.Theorems.theorem3 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
    Canonical.EinsteinLimit w e S

#verify QG.Theorems.theorem4 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x),
    Canonical.Radiation w e

#verify QG.Theorems.theorem5 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (f : Factors x),
    Canonical.Scattering w f

#verify QG.Theorems.theorem6 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x), Canonical.Laboratory w

#verify QG.Theorems.theorem7 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x), Canonical.Entanglement w c.G

#verify QG.Theorems.theorem8 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x),
    Canonical.AreaSlope w e c.G

#verify QG.Theorems.theorem9 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
    Canonical.Boundary w e S

#verify QG.Theorems.theorem10 : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (e : Canonical.Background x) (S : History → Tangent),
    Canonical.Pilot w e S

#verify QG.Theorems.threeToTen : ∀ c : Constants,
  ∃ (x : Realized c) (w : Field x) (f : Factors x) (e : Canonical.Background x)
    (S : History → Tangent),
    ScalarContinuum x ∧ Assigned x f ∧ Canonical.FactorBounds f ∧
    Canonical.EinsteinLimit w e S ∧ Canonical.Radiation w e ∧
    Canonical.RadialAssignment.Selected w f ∧ Canonical.Scattering w f ∧
    Canonical.ScatteringWith true w f ∧ Canonical.RadialGroup.RadialEnds f ∧
    Canonical.ExtraRotation.Principal f ∧ Canonical.Laboratory w ∧ MeasuredG w c.G ∧
    Canonical.signedTensor w ∧ Canonical.Entanglement w c.G ∧ Canonical.AreaSlope w e c.G ∧
    Canonical.Boundary w e S ∧ Canonical.Pilot w e S
