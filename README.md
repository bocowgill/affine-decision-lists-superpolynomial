# A superpolynomial lower bound for affine conjunction decision lists

**Bo Cowgill**

Lean formalization prepared using Codex. A working paper is in preparation.

Fix a binary input \(x\in\mathbb F_2^n\). The available features are
\(a_i\cdot x+b_i\), with arbitrary binary offsets and arbitrary linear
relations among the \(a_i\). A rule tests a finite conjunction of signed
feature values and returns a constant bit. At each input the first
matching rule returns the answer. Every input is covered.

Suppose the list computes a nonconstant target parity \(p\cdot x\).
Let \(\rho\) be the fewest actual dictionary labels whose linear parts
XOR to \(p\), and let \(L\) be the total number of rules, including any
unconditional default. Then
\[
               L\ \ge\ 2^{(\log_2(2\rho))^2/65536}.
\]
In particular the minimum rule count grows faster than any polynomial
in \(\rho\). Tests can have arbitrary width and can overlap. The result
even allows an infinite index set of available features since the list
uses only finitely many labels. Correctness guarantees that the target
has a finite representation in the dictionary.

The proof restricts the input to affine slices defined by actual
feature labels. At several scales it tracks a weighted sum of the
surviving tests. Satisfying an early test eliminates the entire suffix.
Uniformly setting that test's equations tends to eliminate earlier
tests that share their linear information. The proof balances these two
effects to find a short sequence of restrictions that fixes the target
parity. The fixed target then has a short expression in the queried
labels. See the [research note](research-note.md) for the argument and
the [novelty audit](novelty-audit.md) for the comparison with prior work.

The three statements compared by Lean are in [Challenge.lean](Challenge.lean).
The [solution](Solution.lean) proves the integer short-word formulation,
the logarithmic inequality, and the displayed lower bound. This is
an exact rule-count result. The optimal exponential rate and the
constant-error version of the superpolynomial bound are open here.

## Check locally

```sh
lake exe cache get
lake --wfail build Solution
lake env lean scripts/Audit.lean
lake env lean scripts/Fixtures.lean
bash scripts/verify-comparator.sh
```

The last command uses Comparator's Linux sandbox. See
[verification](verification/REPORT.md) for the local macOS replay and
[submission preparation](SUBMIT.md) for the hosted check.
