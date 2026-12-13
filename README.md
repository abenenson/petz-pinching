# Ordinary Petz recovery after pinching a qubit

**At every intrinsic coupling σ > 0 the infimum of the good fraction over faithful
references of that coupling is exactly H(σ²).** Every member lies strictly above
this value. An explicit sequence of faithful references has coupling σ at every
step and approaches the bound. Globally, the curve attains its minimum over
positive parameters. No faithful reference attains that minimum.

[Paper](note/petz-pinching.pdf) · [LaTeX](note/petz-pinching.tex) · [Fixed coupling](PetzPinching/CouplingLaw.lean) · [Global result](PetzPinching/SharpResults.lean) · [Axiom checks](Verify.lean)

## Which inputs count?

Fix a positive definite qubit density matrix $B$ and complete diagonal pinching
$P$ in the computational basis **before** drawing a Haar pure input $A=xx^*$.
Write $S=\sqrt B$, $p_i=|x_i|^2$ and $b_i=B_{ii}$. The ordinary Petz map gives

$$R_B(PA)=S\,\mathrm{diag}(p_0/b_0,p_1/b_1)\,S.$$

The input is good if, with root fidelity $F$ and relative entropy $D$ in nats,

$$-2\log F(A,R_B(PA))\le D(A\Vert B)-D(PA\Vert PB).$$

[Bhattacharya](https://arxiv.org/pdf/2309.02074v4#page=13) asked for a lower
bound on the measure of this set for a given reference. Knowing one successful
input leaves the probability undetermined. Here $f(B)$ is the good area divided
by $4\pi$ on the Bloch sphere. It measures how often this inequality holds.
The allowed fidelity loss varies with the input.

## The curve

Intrinsic coupling is $\sigma=|S_{01}|/\min(S_{00},S_{11})$. Rephase to make
$B_{01}$ real and nonnegative, then exchange basis labels if needed so that
$b_0\ge b_1$. This preserves the good fraction and gives $\sigma=S_{01}/S_{11}$.
For $\rho>0$, $0<p<1$, $q=1-p$, set

$$m_\rho(p)=\frac{p^2+q^2+\rho p-(1+\rho)^p p^p q^q}{2\sqrt{\rho}\,q\sqrt{pq}},\qquad
H(\rho)=\frac12+\frac1\pi\int_0^1\arcsin(\min(1,m_\rho(p)))\,dp.$$

![Numerical plot of the proved infimum H(σ²) for positive coupling, with both limits at one and a separate filled point at (0,1) for diagonal references.](note/figures/limit.svg)

The curve is evaluated numerically by midpoint quadrature. The identity of the
infimum and both endpoint limits are proved. At **zero coupling** every input
is good, so $f(B)=1$. The value `limitFraction 0 = 1 / 2` is a convention of
Lean's totalized division. The formula represents area only for positive parameters.

The key step compares the physical and limiting slacks at opposite phase on
every interior latitude. At every phase cosine between $-1$ and $0$ the gain is at least
$\log(1+q a^2)-q\log(1+a^2)>0$ for $a=S_{01}/S_{00}>0$ in the ordered real
coordinates. Both endpoints have this margin, and concavity preserves it in between.
There is a positive range of populations where the limiting good arc has room
to grow. That makes the area comparison strict.

For $n=0,1,\ldots$ set $e=1/(4(n+1)(1+\sigma^2))$ and
$`T=\left(\begin{smallmatrix}1&\sigma e\\\sigma e&e\end{smallmatrix}\right)`$.
Then $T^2/\mathrm{tr}(T^2)$ gives the promised sequence. Different couplings
lead to the same limiting projector while retaining the ratio in the vanishing entries.

## Lean interface

All names are in `PetzPinching`. The default import proves these results
without external numerical hypotheses.

| Claim | Declarations |
|---|---|
| Infimum at every positive coupling and strict inequality | [sInf_couplingFractions_eq_limitFraction_of_pos, limitFraction_lt_goodFraction_of_coupling_pos](PetzPinching/CouplingLaw.lean) |
| Faithfulness, exact membership, convergence | [familyParam_posDef, tendsto_goodFraction_family](PetzPinching/LimitFamily.lean), [familyParam_coupling](PetzPinching/Coupling.lean) |
| Minimum on the positive axis | [exists_min_limitFraction](PetzPinching/LimitMinimum.lean), [sharpConstant_eq_iInf_limitFraction, exists_limitFraction_eq_sharpConstant](PetzPinching/SharpResults.lean) |
| Global non-attainment and a minimizing sequence | [sharpConstant_lt_goodFraction_of_posDef, exists_tendsto_goodFraction_sharpConstant](PetzPinching/SharpResults.lean) |
| Zero class and its infimum | [couplingFractions_zero, sInf_couplingFractions_zero](PetzPinching/CouplingLaw.lean) |
| Margin at phase cosine zero, without ordering | [zero_phase_log_margin](PetzPinching/NonAttainment.lean) |
| Strict antipodal comparison and logarithmic margin | [limitSlack_neg_one_lt_latitudeSlack, antipodal_log_margin](PetzPinching/PairedEndpoint.lean) |

Lean [defines the closed form](PetzPinching/States.lean) and [checks the entropy
and fidelity test](PetzPinching/Native.lean). The paper derives the closed form,
identifies Haar probability with normalized area and transports the calculation
to any fixed basis. Lean constructs a minimizing sequence.
The paper gives a written characterization of **all** such sequences.
The fractions approach the global infimum exactly when the ordered references
approach the first basis projector and the distance from their squared couplings
to the minimizer set of $H$ tends to zero.

### Bounds on the minimum

The library separately proves $31/50\le c_*\le299/400$ via
[le_sharpConstant](PetzPinching/LimitFamily.lean) and
[sharpConstant_le_rational](PetzPinching/LimitBoundCert.lean).
The [generated sum](scripts/limit_bound.py) for the upper estimate is built
with the library. The exact results above are independent of that sum.

Proposition 13 proves $c_*\ge 5/8+(\sqrt{2}+2)/(24\pi)>67/100$ by hand.
Proposition 14 gives the computer-assisted bracket $0.7260\le c_*\le0.7262$
using [integer interval bounds](scripts/bracket_cstar.py). Both results are
outside Lean. Run `python3 -IB scripts/bracket_cstar.py` from the repository root
to reproduce the bracket.

Use `import PetzPinching.BlochBand` for auxiliary results on
spherical area (`area_isometry`), the Bloch band bound (`goodFraction_blochBand`)
and the Margenau–Hill results (`good_of_margenauHill`).

## Build and use

Version 1.0.0 uses Lean 4.35.0 and the Mathlib and Physlib revisions in
[lake-manifest.json](lake-manifest.json). With Git, [Elan](https://github.com/leanprover/elan)
and Python 3.11 or later, run from the repository root

```sh
lake exe cache get
bash scripts/check.sh
python3 -IB scripts/test_rational.py
```

The check builds with warnings fatal, checks the headline axioms against
`propext`, `Classical.choice` and `Quot.sound`, and compiles the examples below.
It also runs the bracket tests and reproduces the enclosure of $c_*$ with
integer arithmetic.
For a local Lake dependency add the following to `lakefile.toml` with the path
to your checkout.

```toml
[[require]]
name = "petz-pinching"
path = "../petz-pinching"
```

To pin the Git dependency to this release, use the following configuration.

```toml
[[require]]
name = "petz-pinching"
git = "https://github.com/abenenson/petz-pinching"
rev = "v1.0.0"
```

At coupling one the following file prints the equality with $H(1^2)$ and the
convergence of the family. Run it with `lake env lean Example.lean`.

```lean
import PetzPinching

open PetzPinching (sInf_couplingFractions_eq_limitFraction_of_pos tendsto_goodFraction_family)

#check sInf_couplingFractions_eq_limitFraction_of_pos (σ := 1) one_pos
#check tendsto_goodFraction_family (σ := 1) one_pos
```

To check membership for the first reference and inspect the global result, use

```lean
import PetzPinching

#check PetzPinching.familyParam_coupling (σ := 1) one_pos 0
#check PetzPinching.exists_limitFraction_eq_sharpConstant
```

For complex positive-definiteness hypotheses use `open scoped ComplexOrder`.
For joint imports of Mathlib and this library in a non-module file, set
`allowNonModules = true` on the consuming package or library to avoid a
Lake warning under `--wfail`. The script also checks this import combination.

## Citation

Adam Benenson (2026). *How much of the Bloch sphere satisfies ordinary Petz
recovery?* Paper and Lean formalization, version 1.0.0.
[Citation metadata](CITATION.cff) · [Apache-2.0 license](LICENSE)

```bibtex
@misc{benenson2026petzpinching,
  author = {Adam Benenson},
  title = {How much of the {Bloch} sphere satisfies ordinary {Petz} recovery?},
  year = {2026},
  url = {https://github.com/abenenson/petz-pinching},
  note = {Paper and Lean formalization, version 1.0.0}
}
```
