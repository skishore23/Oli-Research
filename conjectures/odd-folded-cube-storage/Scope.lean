import Optimal
import Lean.Util.CollectAxioms

open Lean CubeBound

#print FoldAdj
#print Recoverable
#print neighbors
#print StorageCode
#print symbols
#print earlier
#print central
#check @recoverable_information
#check @optimal_codes
#check @folded_seven
#check @no_attainment

-- Check the exported targets directly, separately from upstream's module audit.
run_cmd do
  let env ← getEnv
  for n in [`CubeBound.recoverable_information, `CubeBound.optimal_codes,
            `CubeBound.folded_seven, `CubeBound.no_attainment] do
    let some (.thmInfo _) := env.find? n | throwError "missing theorem {n}"
    let axs ← Lean.collectAxioms n
    unless axs.all (fun a => [`propext, `Classical.choice, `Quot.sound].contains a) do
      throwError "unexpected axiom for {n}: {axs}"
    logInfo m!"{n} uses {axs}"
