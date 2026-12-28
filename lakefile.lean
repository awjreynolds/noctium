import Lake
import Lean.Elab.Import
import Lean.Elab.ParseImportsFast
open Lake DSL

package noctium where
  version := v!"0.1.0"

@[default_target]
lean_lib Noctium

@[default_target]
lean_exe noctium where
  root := `NoctiumMain
  needs := #[`@/Noctium:shared]

lean_exe noctiumInstalled where
  srcDir := "build/install"
  root := `InstalledMain

open Lean in
script compilerInputs do
  let pkg ← getRootPackage
  let some exe := pkg.findLeanExe? `noctium | throw (IO.userError "missing noctium executable")
  let some lib := pkg.findLeanLib? `Noctium | throw (IO.userError "missing Noctium library")
  let targets := #[lib, exe.toLeanLib]
  let shared : PartialBuildKey := `@/Noctium:shared
  unless lib.config.needs.isEmpty && exe.config.needs.map toString == #[toString shared] &&
      pkg.extraDepTargets.isEmpty && targets.all (·.extraDepTargets.isEmpty) do
    throw (IO.userError "unreviewed compiler dependency")
  unless pkg.externLibs.isEmpty && targets.all (fun item =>
      item.plugins.isEmpty && item.dynlibs.isEmpty &&
      item.moreLinkObjs.isEmpty && item.moreLinkLibs.isEmpty) do
    throw (IO.userError "unreviewed native compiler input")
  let roots := (← lib.getModuleArray).push exe.root
  let flags := #[exe.linkArgs, exe.weakLinkArgs, exe.root.leanArgs, exe.root.weakLeanArgs,
    exe.root.leancArgs, exe.root.weakLeancArgs, lib.leanArgs, lib.weakLeanArgs, lib.leancArgs,
    lib.weakLeancArgs, lib.linkArgs, lib.weakLinkArgs]
  let links := #[exe.linkArgs, exe.weakLinkArgs, lib.linkArgs, lib.weakLinkArgs]
  if links.any (fun args => args.any fun arg =>
      (arg.splitOn ",").any fun part => #[".o", ".obj", ".a", ".so", ".dylib", ".lib"].any fun ext =>
        part.toLower.endsWith ext) then
    throw (IO.userError "unreviewed compiler link input")
  let loaders := #["--plugin", "--load-dynlib", "--setup"]
  if flags.any (fun args => args.any fun arg => loaders.any fun opt => arg.startsWith opt) then
    throw (IO.userError "unreviewed compiler loader")
  IO.println (Lean.toJson (roots.map (·.name.components.map Lean.Name.getString!), flags)).compress
  let input ← IO.getStdin
  let output ← IO.getStdout
  output.flush
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let (path, source) ← IO.ofExcept (Json.parse line >>= fromJson? (α := String × String))
    let (imports, _, messages) ← Lean.Elab.parseImports source path
    if messages.hasErrors then throw (IO.userError s!"invalid import header in {path}")
    let lake ← Lean.parseImports' source path
    let names := (imports ++ lake.imports).map fun i => i.module.components.map Name.getString!
    output.putStrLn (toJson names).compress
    output.flush
  return 0

lean_lib Proofs where
  roots := #[`proofs]
  globs := #[
    .one `proofs,
    .one `examples.BoundedScalars,
    .one `examples.EligibilityEscrow,
    .one `examples.EligibilityEscrowComposition,
    .one `examples.PrivateClaim,
    .one `examples.PrivateStateCounter,
    .one `examples.ScalarCellTranscript,
    .one `examples.openzeppelin.ConfidentialToken,
    .one `examples.openzeppelin.ConfidentialTokenComposition,
    .one `examples.openzeppelin.PublicSupply,
    .one `scripts.proofs.FoundationSourceSyntax,
    .one `tests.ConstructorPreflight,
    .one `tests.GuardedScalarCellAdmission,
    .one `tests.GuardedWitness,
    .one `tests.HelperLowering,
    .one `tests.IndependentComposition,
    .one `tests.Issue43GuardedPartialWrites,
    .one `tests.MapCounter,
    .one `tests.OpaqueByteWitnessCell,
    .one `tests.Verification,
    .one `tests.WitnessSource,
    .one `tests.scalars.GuardedScalarMapAdmission,
    .one `proofs.ArtifactCheckDomains,
    .one `proofs.BoundedScalarsModelReview,
    .one `proofs.BoundedScalarsObservedHistory,
    .one `proofs.BoundedScalarsPolicyBridge,
    .one `proofs.BoundedScalarsProcessorReuse,
    .one `proofs.ByteTotalMigration,
    .one `proofs.CacheArtifactReaders,
    .one `proofs.ConfidentialTokenBurnFromEpochTrace,
    .one `proofs.ConfidentialTokenBurnFromSourceFrame,
    .one `proofs.ConfidentialTokenBurnOperation,
    .one `proofs.ConfidentialTokenBurnSourceGuards,
    .one `proofs.ConfidentialTokenBurnSourceHashes,
    .one `proofs.ConfidentialTokenBurnSourcePoints,
    .one `proofs.ConfidentialTokenEscrowExample,
    .one `proofs.ConfidentialTokenEscrowSupplyNative,
    .one `proofs.ConfidentialTokenMemoVerification,
    .one `proofs.ConfidentialTokenMintActivityPrivacy,
    .one `proofs.ConfidentialTokenMintAgreement,
    .one `proofs.ConfidentialTokenMintCap,
    .one `proofs.ConfidentialTokenMintCertifiedPairIdentityControls,
    .one `proofs.ConfidentialTokenMintCertifiedPairWitnessControls,
    .one `proofs.ConfidentialTokenMintChainTokenEffects,
    .one `proofs.ConfidentialTokenMintCommittedReleasePrivacy,
    .one `proofs.ConfidentialTokenMintConstraintControls,
    .one `proofs.ConfidentialTokenMintDeploymentBoundary,
    .one `proofs.ConfidentialTokenMintDustObserver,
    .one `proofs.ConfidentialTokenMintExamples,
    .one `proofs.ConfidentialTokenMintFailureFrame,
    .one `proofs.ConfidentialTokenMintHistoryExamples,
    .one `proofs.ConfidentialTokenMintLedgerControls,
    .one `proofs.ConfidentialTokenMintPairTotals,
    .one `proofs.ConfidentialTokenMintProcessorCases,
    .one `proofs.ConfidentialTokenMintRefusalObserver,
    .one `proofs.ConfidentialTokenMintReplayWitness,
    .one `proofs.ConfidentialTokenMintRunFailure,
    .one `proofs.ConfidentialTokenMintWitness,
    .one `proofs.ConfidentialTokenReviewedSettlement,
    .one `proofs.ConfidentialTokenTransferOperation,
    .one `proofs.CounterArtifactReaders,
    .one `proofs.EffectCallMachine,
    .one `proofs.EligibilityEscrowArtifactPrivacy,
    .one `proofs.EligibilityEscrowArtifactProgress,
    .one `proofs.EligibilityEscrowAtomicBeneficiary,
    .one `proofs.EligibilityEscrowAtomicPairNegative,
    .one `proofs.EligibilityEscrowCommittedComparison,
    .one `proofs.EligibilityEscrowHistory,
    .one `proofs.EligibilityEscrowLinkedRefusal,
    .one `proofs.EligibilityEscrowSourceRefusal,
    .one `proofs.EligibilityRegistryAdequacy,
    .one `proofs.FoundationSourceExecution,
    .one `proofs.GuardedArtifactReaders,
    .one `proofs.HelperLowering,
    .one `proofs.IndependentCalleeAdvance,
    .one `proofs.JournalReplay,
    .one `proofs.LedgerReadTranscript,
    .one `proofs.ObserverPolicy,
    .one `proofs.OpaqueByteWitnessPolicy,
    .one `proofs.PrivateClaimAdequacy,
    .one `proofs.PrivateClaimArtifactReaders,
    .one `proofs.PrivateClaimConstructor,
    .one `proofs.PrivateClaimFlatImpact,
    .one `proofs.PrivateClaimImpactLowering,
    .one `proofs.PrivateClaimPrivacyFixtures,
    .one `proofs.PrivateClaimRetryObserver,
    .one `proofs.RangeDedupDecision,
    .one `proofs.SDKApprovalIdentity,
    .one `proofs.SDKArtifactReaders,
    .one `proofs.SDKCallerSource,
    .one `proofs.SDKConstructorElaborationAgreement,
    .one `proofs.SDKMapCounter,
    .one `proofs.SDKPairCalleeFinality,
    .one `proofs.SDKPairCallerConformance,
    .one `proofs.SDKPairRegistration,
    .one `proofs.SDKReceiptStart,
    .one `proofs.SDKRecoveryCallbacks,
    .one `proofs.SDKRecoveryRead,
    .one `proofs.SDKRetryObserver,
    .one `proofs.SDKScalarConformance,
    .one `proofs.SDKScalarIndependentReplies,
    .one `proofs.SDKScalarObserver,
    .one `proofs.SDKScalarPendingLookup,
    .one `proofs.SDKScalarSecondRecovery,
    .one `proofs.SDKScalarStatementJoin,
    .one `proofs.SDKScalarSuccessfulReplay,
    .one `proofs.SDKSubmissionRace,
    .one `proofs.SDKTerminalPersistence,
    .one `proofs.SDKTwoWriterRecovery,
    .one `proofs.ScalarArtifactReaders
  ]

lean_lib LanguageExamples where
  roots := match get_config? languageSources with
    | none => #[`tests.LanguageExamples]
    | some paths => (paths.splitOn ",").toArray.map fun path =>
      (path.splitOn "/").foldl Lean.Name.str Lean.Name.anonymous
