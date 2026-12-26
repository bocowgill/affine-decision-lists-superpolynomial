# Proof of the lower bound

Write \(L\) for the list length. An affine slice inherits the original
ordering and labels. A test may become impossible or tautological.
Keep the nonempty tests preceding the first tautology, if there is
one, in the table used by the proof. The first tautology provides a
default answer for the slice. If there is none, choose a bias reference
bit arbitrarily. Whenever the target differs from the default or
reference bit, at least one retained test holds.

## Weighted mass on a slice

Let \(r_a\) be the rank of the linear equations of retained test \(a\)
on the current slice. Define \(s_j=2^{j+1}\) and
\(A_j=\sum_a 2^{-r_a/s_j}\). The fraction of the slice satisfying
test \(a\) is \(2^{-r_a}\). If the target is nonconstant on the
slice, it differs from the reference bit on exactly half the inputs.
A union bound and \(s_j\ge1\) give
\(1/2\le A_j\le L\). Thus \(\log 2+\log A_j\) is nonnegative.

Fix an integer \(k\ge8\) with \(L\le 2^{k^2}\). Among
\(j=0,\ldots,k+1\) there is a scale at which the tests of rank exceeding
\(4ks_j\) contribute at most \(2^{-k}A_j\). Otherwise doubling
the scale multiplies each high-rank weight by more than \(2^{2k}\),
and the mass grows by more than \(2^k\) at each of the first
\(k+1\) doublings. This contradicts the lower and upper bounds on
the mass. Choose the earliest test of rank \(d\le4ks_j\).

## One query

Take a basis of actual equations of the chosen test. The query gives
\(d\) independent equations and every value string is attainable.
For another nonempty test of rank \(r\), write \(h\) for the loss of
rank upon restriction to a query fibre. The compatible strings are
a translate of the image of the other test's kernel under the query.
By rank-nullity their proportion is \(2^{-h}\), and the residual
rank on each compatible fibre is \(r-h\). The overlap sizes satisfy
\(0\le h\le\min(r,d)\). Truncation can only delete further tests.

With probability \(1-\delta\), choose the query string uniformly,
and with probability \(\delta=2^{-8k}\) choose the satisfying
string. If any resulting target is constant, take that fibre.
Otherwise the log masses are defined in every child. On a uniform
query the expected multiplier for a test at scale \(s\ge2\) is at most
\(2^{-h(1-1/s)}\), and is at most \(3/4\) when \(h>0\).
On the satisfying query the multiplier is at most \(2^{h/s}\),
and the chosen test kills the suffix.

Here is the accounting for a scale with current mass \(A\). Let
\(E\) be the mass of the strictly earlier tests with positive
overlap. The mean child mass for the uniform query is at most
\(A-E/4\). The satisfying query produces at most
\(A+2^{d/s}E\), and at most \(2^{d/s}A\). Using
\(\log t\le t-1\) on each mass ratio proves nonincrease of
the mixed expected log mass when \(s\ge s_j\).
At smaller scales the satisfying branch alone can increase the
log mass, by at most \(d/s\).

At \(s=s_j\), the satisfying mass is at most
\(2^{-k}A+2^{4k}E\), since every earlier test belongs to the
small tail. If \(E/A\le2^{-5k}\), this is at most \(2^{1-k}A\).
The satisfying branch then gives a log decrease of at least
\((k-1)\log 2\). If \(E/A>2^{-5k}\), the uniform expected
log decrease is at least \(2^{-5k}/4\) before multiplying by
\(1-\delta\), which pays for the satisfying branch's increase
of at most \(4k\). The mixed expected log decrease at \(s_j\)
is at least \(k\delta/4\).

## Repeated queries and the short word

Use the sum of the scale log masses weighted by \(256^j\).
The geometric sum of all smaller-scale damage is at most
\(256^j k\delta/16\), and higher scales give no damage. Some
child reduces the potential by at least \(k\delta/8\) and hence
by at least \(\delta\). The initial potential is less than
\(2^{16k}\), and the number of equations in one query is at most
\(2^{4k}\). The potential cannot stay nonnegative through
\(2^{24k}\) such decreases, so a constant-target slice occurs
within that budget. Lean uses induction on the number of steps
and lifts short words one fibre at a time. A linear form that
vanishes on the query kernel is in the span of the queried forms.
Over the binary field this adds at most one copy of each queried
label to the word lifted from the child. The resulting word
representing \(p\) has length at most \(2^{28k}\).

A correct list for a nonconstant target has \(L\ge2\). Take
the smallest \(k\ge8\) with \(L\le2^{k^2}\). If \(k=8\),
\(\log_2(2\rho)\le225\) and \(\log_2 L\ge1\). Otherwise
\(\log_2 L>(k-1)^2\) and
\(\log_2(2\rho)\le1+28k\le256(k-1)\).
Squaring and exponentiating proves the bound.
The constants used here are conservative.
