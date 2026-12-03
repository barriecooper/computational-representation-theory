module

import Incidence
import Lean.Util.CollectAxioms

open Lean in
run_cmd do
  let env := (← getEnv).setExporting false
  let entries := env.constants.toList
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  let mut missingModules := [`Incidence.PrincipalEML, `Incidence.PrincipalEMLExamples,
    `Incidence.PrincipalEMLFragments, `Incidence.PrincipalEMLArithmetic,
    `Incidence.PrincipalEMLScalars, `Incidence.PrincipalEMLScalarExamples,
    `Incidence.PrincipalEMLScaleData, `Incidence.PrincipalEMLScaleExamples,
    `Incidence.PrincipalEMLDiskPower, `Incidence.PrincipalEMLDiskPowerExamples,
    `Incidence.PrincipalEMLPeriodicity, `Incidence.PrincipalEMLPeriodicityExamples,
    `Incidence.HolomorphicEMLODE, `Incidence.HolomorphicEMLODEExamples, `Incidence.HolomorphicEMLLogBound,
    `Incidence.PrincipalEMLBinaryScale, `Incidence.PrincipalEMLLogDiskPower, `Incidence.PrincipalEMLBoundary,
    `Incidence.PrincipalEMLExhaustion, `Incidence.PolynomialLift, `Incidence.PolynomialLiftDegree, `Incidence.BlockPolynomialLift,
    `Incidence.BlockPolynomialLiftDegree, `Incidence.IndependentPairProfiles,
    `Incidence.IndependentPairDegree, `Incidence.PresentationContraction,
    `Incidence.Composition, `Incidence.CompositionCost, `Incidence.CompositionExample,
    `Incidence.Sections, `Incidence.IntrinsicCost, `Incidence.HolomorphicSections,
    `Incidence.PolynomialCircuit, `Incidence.PolynomialLocalGlobal, `Incidence.MulExpLog, `Incidence.BooleanCircuit,
    `Incidence.BoundedSAT, `Incidence.BoundedSATCost, `Incidence.BoundedSATExamples,
    `Incidence.EventScan, `Incidence.EventExecution, `Incidence.EventExecutionExamples,
    `Incidence.EventResources, `Incidence.EventStaging, `Incidence.BoundedSATObserverLaws,
    `Incidence.EventErasure, `Incidence.EventErasureCost, `Incidence.EventErasureExamples,
    `Incidence.BoundedTM0, `Incidence.BoundedTM0Examples,
    `Incidence.EventObserver, `Incidence.BoundedSATObserver, `Incidence.BoundedSATTrace, `Incidence.SATSummary, `Incidence.ReciprocalPartition, `Incidence.ReciprocalResidual, `Incidence.ReciprocalDifferential, `Incidence.ReciprocalSchedule,
    `Incidence.WitnessBudget, `Incidence.ReciprocalBudget, `Incidence.ReciprocalLocalization,
    `Incidence.ReciprocalComparison, `Incidence.ReciprocalEndpoints, `Incidence.PartitionSchedule,
    `Incidence.BasedWitness, `Incidence.PartitionWitness, `Incidence.ReciprocalKernels,
    `Incidence.ReciprocalCompiler, `Incidence.Specialization]
  for (name, _) in entries do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[index]!
    if (`Incidence).isPrefixOf moduleName then
      missingModules := missingModules.erase moduleName
      count := count + 1
      for axiomName in ← collectAxioms name do
        unless allowed.contains axiomName do
          throwError "{name} depends on disallowed axiom {axiomName}"
  if count == 0 then
    throwError "No Incidence declarations found"
  unless missingModules.isEmpty do
    throwError "Missing required Incidence modules in audit coverage: {missingModules}"
  logInfo m!"Checked transitive axiom dependencies for {count} Incidence declarations"
