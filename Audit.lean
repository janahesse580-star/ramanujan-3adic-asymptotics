import Ramanujan
import Lean.Util.CollectAxioms

open Ramanujan.Analytic
#print WatsonIdentity
#check watson
#print axioms watson
#print axioms euler_sum
#print axioms lattice_group
#print axioms alternating_even
#check pentagonal
#check gauss_pair
#check rogers_family
#check rogers_bilateral
#check eta_inversion
#check theta_inversions
#check eta_and_theta
example : EtaIdentity := eta_inversion
example : ThetaZeroIdentity ∧ ThetaOneIdentity := theta_inversions
#print axioms eta_and_theta
#print EtaIdentity
#print ThetaZeroIdentity
#print ThetaOneIdentity
#print common
#print thetaTail
#print thetaTerm
#print original
#print fTerm
#print poch
#print polyEval
#print Ramanujan.Model.Base
#check Ramanujan.Model.realEmb_root
#check Ramanujan.Model.realEmb_injective
#check Ramanujan.Model.rho_root5
#print regular
#print TimeExpansion
#print TimeAt
#check moment_bound
#check actual_interpolation
#check half_expansion
#check full_expansion
#check regular_zero
#check Ramanujan.regular_linear
#check Ramanujan.regular_one_residue
#check integer_residues
#check positive_orders
#check explicit_statement
#print axioms positive_orders
#print axioms explicit_statement
#check original_result
#print axioms original_result
#print axioms moment_bound
#print axioms actual_interpolation
#print axioms original_pos
#print axioms etaProduct_pos
#print axioms sqrt_error
#print axioms half_expansion
#print axioms transported_expansion
#print axioms actual_log
#print axioms expansion_of_identities
#check Ramanujan.main
#check Ramanujan.Analytic.B_recurrence
#print axioms Ramanujan.Analytic.B_recurrence
#print axioms Ramanujan.Analytic.qTerm_summable
#print Ramanujan.HasThreeOrder
#print Ramanujan.regularLog
#print Ramanujan.IsNormalizedLog
#print axioms Ramanujan.main
#print axioms Ramanujan.logSeries_spec
#print axioms Ramanujan.existsUnique_log
#print axioms Ramanujan.cleared_residue
#print axioms Ramanujan.factorial_clearing
#print axioms Ramanujan.Model.rho_kernel
#print axioms Ramanujan.Model.realEmb_a
#print axioms Ramanujan.flow_congr
#print axioms Ramanujan.flow_X

open Lean
run_cmd do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  let mut state : CollectAxioms.State := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`Ramanujan).isPrefixOf mod do continue
    for c in env.header.moduleData[i]!.constants do
      if c.isAxiom then throwError "new axiom {c.name}"
      if let .thmInfo _ := c then
        if c.isUnsafe || c.isPartial then throwError "unsafe theorem {c.name}"
        count := count + 1
        let (_, newState) := ((CollectAxioms.collect c.name).run env).run state
        state := newState
  for a in state.axioms do
    unless allowed.contains a do throwError "unexpected axiom {a}"
  IO.println s!"Union of project theorem axiom dependencies: {state.axioms}"
  if count < 1 then throwError "no project theorem found"
  IO.println s!"PASS: axiom allowlist checked on {count} theorem declarations."
