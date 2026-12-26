# Novelty audit

The target is exact first-match computation on the underlying binary
cube with arbitrary fixed affine features. Size counts rules, including
an explicit default. Distance \(\rho\) is the least number of actual
linear parts required to represent the nonzero target. This parameter
can be much smaller than the target's weight in the input coordinates.
The theorem concerns \(2^{\Omega((\log(2\rho))^2)}\) with an absolute
constant and no regularity, width or bounded-independence hypothesis.

## Closest prior results

| Primary source | What it establishes | Relation to this theorem |
| --- | --- | --- |
| [Bogdanov, Dinesh, Filmus, Ishai, Kaplan and Srinivasan, *Bounded Indistinguishability for Simple Sources*, ITCS 2022, pp. 26:6–7](https://drops.dagstuhl.de/storage/00lipics/lipics-vol215-itcs2022/LIPIcs.ITCS.2022.26/LIPIcs.ITCS.2022.26.pdf#page=6) and [full paper, §4.2, Cor. 4.6](https://yuvalfilmus.cs.technion.ac.il/Papers/BISS.pdf) | The prediction-from-parities problem and a very-high-accuracy result for one DNF of top fan-in \(s\), with error below an explicit inverse-\(s\) threshold. General constant-depth prediction is treated separately. | The same information obstruction is prior work. The target here is a list that can assign both answers in priority order. A raw test can include wrong-answer points already handled by earlier rules. The DNF corollary does not address that mechanism. |
| [Benjamin Rossman, *Subspace-Invariant AC⁰ Formulas*, LMCS, Thm. 1.1 and Lem. 4.1](https://lmcs.episciences.org/5641/pdf) | With subspaces \(U\subset V\), the minimum weight in \(U^\perp\setminus V^\perp\) controls formula size. The depth-two result needs no syntactic invariance. The higher-depth theorem requires invariance of the formula under literal translations by \(U\). | After removing offsets take \(V\) to be the image of the feature map and \(U\) the image of the target-zero subspace. Under coverage and correctness the target factors through this image. A coefficient vector belongs to \(U^\perp\setminus V^\perp\) exactly when its row sum is \(p\), so the distance parameters agree for a finite dictionary. Expanding a first-match rule into a conjunction of its test and the negations of all earlier tests produces a depth-three expression. Equality of the output on each target coset does not imply syntactic invariance of this expression. |
| [Benjamin Rossman, *Shrinkage of Decision Lists and DNF Formulas*, ITCS 2021, Thm. 3](https://drops.dagstuhl.de/storage/00lipics/lipics-vol185-itcs2021/LIPIcs.ITCS.2021.70/LIPIcs.ITCS.2021.70.pdf#page=3) | Expected shrinkage of ordinary coordinate lists under independent random restrictions. | Actual affine features need not be jointly independent. Restricting coordinates of the feature cube independently can yield an empty intersection with the promised image. The present proof instead evaluates all children of an onto query inside the current affine domain. |
| [Lovett, Wu and Zhang, *Decision List Compression by Mild Random Restrictions*, Thm. 1.1](https://arxiv.org/pdf/1909.10658) | Approximation of width-\(w\) lists with compressed lists whose size depends on width and error. | Our theorem assumes no test width bound and uses exact computation of a parity on an affine image. The width-dependent approximation estimate does not supply the unconditional distance-to-length inequality. |
| [Chattopadhyay, Mahajan, Mande and Saurabh, *Lower Bounds for Linear Decision Lists*, STACS 2019](https://arxiv.org/abs/1901.05911) and [Podolskii and Prior, *Alternation Depth of Threshold Decision Lists*, ICALP 2026](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2026.148) | Lower bounds for decision lists whose tests are real linear threshold functions. The newer work includes an ordinary parity bound subject to a restriction on the number of label alternations. | A threshold over real input coordinates and a conjunction of fixed binary affine feature values are different tests. The bound here imposes no alternation restriction and depends on the supplied feature dictionary. |
| [Beyersdorff, Chew and Janota, *Extension Variables in QBF Resolution*, Thms. 3 and 6](https://cdn.aaai.org/ocs/ws/ws0197/12612-57446-1-PB.pdf) | Strategy extraction to decision lists for weak extensions, with QParity as a lower-bound example and early parity gates as a compression mechanism. | Motivation for looking at fixed affine features. The standalone result is a rule-count theorem. The QBF extraction and total charged proof costs have their own hypotheses and are outside the submitted theorem. |
| [Bo Cowgill, *A quadratic lower bound for affine conjunction decision lists*, public version 8e305682](https://github.com/bocowgill/affine-decision-lists/tree/8e305682ea27b9af4a6241888948a2c79ad6e393) | For the same model, \(L\ge \rho^2/65536\), by reflection averaging. | The new lower bound eventually exceeds every power of \(\rho\). Its proof is a multiscale restriction argument. It reuses the model and some basic statement conventions, with no reliance on the previous proof. |

## Search and assessment

The preparation checked the earlier W005 source audit and searched
for prediction from linear advice and parities, first-match lists on
affine images, linear-source lower bounds, subspace-invariant formulas,
decision-list shrinkage and compression, and the two meanings of linear
decision list. I checked the theorem statements and the restrictions
described above against primary sources. I did not locate a prior
statement giving this asymptotic rate in the model of the Challenge.
This is a scoped priority assessment and should be updated if a closer
result is identified. The closest parameter match is Rossman's
subspace-coset problem. The closest general question is the
linear-advice prediction problem of Bogdanov and coauthors.
