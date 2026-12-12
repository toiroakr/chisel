import Lean.Util.CollectAxioms
import Lean.Elab.Command
import ChiselTla.Core
import ChiselTla.Equal
import ChiselTla.Agree
import ChiselTla.Machine
import ChiselTla.Sound
import ChiselTla.Run
import ChiselTla.Reach
import ChiselTla.OutcomesText
import ChiselTla.Interleave
import ChiselTla.Paired
import ChiselTla.PairedStep
import ChiselTla.PairedMachine
import ChiselTla.PairedInterleave
import ChiselTla.PairedRecord
import ChiselTla.PairedRecordText
import ChiselTla.PairedProve
import ChiselTla.Prove
import ChiselTla.ProveEffects
import ChiselTla.Budget
import ChiselTla.Records
import ChiselTla.Decimal
import ChiselTla.Round
import ChiselTla.Syntax
import ChiselTla.Render
import ChiselTla.Compile
import ChiselTla.Module
import ChiselTla.CompileModule
import ChiselTla.Parse
import ChiselTla.RoundTripBase
import ChiselTla.RoundTripNames
import ChiselTla.RoundTrip
import ChiselTla.RoundTripModule
import ChiselTla.PredicateMeaning
import ChiselTla.ModuleInterleave
import ChiselTla.CompileInterleave
import ChiselTla.ModuleInduction
import ChiselTla.CompileInduction
import ChiselTla.RuntimeOutcomes
import ChiselTla.OutcomesTree
import ChiselTla.OutcomesMeaning
import ChiselTla.RuntimeRun

-- Check the reachability and predicate proofs whenever the library builds.
run_cmd do
  for decl in [``ChiselTla.creached_sound, ``ChiselTla.cunreached_sound,
      ``ChiselTla.indexed_predicate_sound, ``ChiselTla.CounterPredicate.parsed_sound,
      ``ChiselTla.ireach_forward, ``ChiselTla.ireach_backward, ``ChiselTla.iheld_sound] do
    for ax in ← Lean.collectAxioms decl do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
