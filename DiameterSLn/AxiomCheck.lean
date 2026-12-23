import DiameterSLn.MainTheorems

/-!
# Axiom check

The build fails if a main theorem depends on anything other than the three standard axioms of Lean,
for example on an unfinished proof (`sorry`).
-/

/-- info: 'DiameterSLn.main_theorem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.main_theorem

/-- info: 'DiameterSLn.main_theorem_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.main_theorem_prime

/-- info: 'DiameterSLn.small_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.small_fields

/-- info: 'DiameterSLn.large_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.large_fields

/-- info: 'DiameterSLn.large_fields_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.large_fields_prime

/-- info: 'DiameterSLn.order_divisible_by_p' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.order_divisible_by_p

/-- info: 'DiameterSLn.main_theorem_eigenspace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.main_theorem_eigenspace

/-- info: 'DiameterSLn.main_theorem_eigenspace_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DiameterSLn.main_theorem_eigenspace_prime
