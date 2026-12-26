# Local verification report

The standalone Solution builds on Lean 4.35.0 and the canonical
Mathlib revision
`56a005855ea17e0b0958f73ec801ae140b0a1679`. The checked Mathlib
toolchain matches the package toolchain.

| Check | Result |
| --- | --- |
| Lake, warnings fatal for Solution | Pass |
| Complete theorem dependency axiom audit | Each of the three results uses only `propext`, `Classical.choice` and `Quot.sound`. |
| Proof holes in Solution and its local imports | Zero. Challenge has exactly three intentional theorem holes for Comparator. |
| Comparator statement and definition comparison | Pass for the short-word theorem, the log-squared inequality, and the exponentiated rule-count inequality. |
| Lean default kernel | Accepted. |
| con-ron independent kernel | Accepted 35,510 declarations in verified mode. |
| NanoDa independent kernel | Accepted. |
| Lean fixtures | Pass for inconsistent tests, duplicate affine labels with opposite offsets, first-match precedence, an empty test as a default, and an uncovered list. A concrete fixture invokes the short-word theorem. |
| Metadata | Passed upstream schema v0.4 and cross-checked all declaration and axiom records. |
| Comparator negative control | Removing the axiom allowlist was rejected at `propext`. See [negative-control.txt](negative-control.txt). |
| Historical delivery checks | Both W005 continuation manifests and the earlier standalone quadratic proof manifest passed. |

The local operating system is macOS, so Comparator's default Linux
`bwrap` sandbox could not start. The replay used Comparator's trusted
local export mode and ran its Lean, con-ron and NanoDa kernel checks.
This transcript is [comparator.txt](comparator.txt). The
[sandbox attempt](sandbox-attempt.txt) records the platform error.
The trusted local run carries no claim of hosted sandbox verification.
The Palomar workflow can run after publication of an exact commit.

The [axiom log](axioms.txt) has one audit line per compared theorem.
The [source provenance](../source-provenance.json) binds the reused
paper argument, scoped prior review and earlier quadratic package.
The [novelty audit](../novelty-audit.md) records the primary-source
comparison. No literature theorem is assumed in the Lean proof.

The package supports the project's prospective PR10 and PR11 work.
There is no direct dependency on the chess root, and the checked
statement measures rule count. The formalization is not evidence for
a complexity claim about any stronger proof system.
