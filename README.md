# From Chirality to the Standard Model

<p align="center">
  <strong>A uniqueness and no-go theorem for compact Lie-algebra embeddings</strong><br />
  <em>What if chirality fixed the structure of matter?</em>
</p>

<p align="center">
  <a href="verification/README.md#lean"><img src="https://img.shields.io/badge/Lean-checked-2e7d32?style=for-the-badge" alt="Lean checked" /></a>
  <a href="https://emad-ii.github.io/chirality-standard-model/"><img src="https://img.shields.io/badge/Explore-Interactive_website-236d88?style=for-the-badge" alt="Explore the interactive website" /></a>
  <a href="paper/paper.pdf"><img src="https://img.shields.io/badge/Read-The_paper-0f233f?style=for-the-badge" alt="Read the paper PDF" /></a>
  <a href="https://colab.research.google.com/github/emad-ii/chirality-standard-model/blob/main/Cubic_Anomaly_Master_Verification.ipynb"><img src="https://img.shields.io/badge/Run-Colab-F9AB00?style=for-the-badge&logo=googlecolab&logoColor=white" alt="Run the master verification notebook in Colab" /></a>
  <a href="media/README.md"><img src="https://img.shields.io/badge/Watch-The_films-6d557f?style=for-the-badge" alt="Watch the films and explore their source" /></a>
</p>

<p align="center">
  <img src="docs/assets/e6-formalization-hero.jpg" alt="Stylised illustration of exceptional symmetry" width="1000" />
</p>

Matter in the Standard Model is chiral. Left- and right-handed fields carry different electroweak charges. In 1957, [Wu and her collaborators](https://doi.org/10.1103/PhysRev.105.1413) made nature’s distinction between left and right experimentally unmistakable.

Usually, a model begins by choosing a gauge algebra, its matter representations and their multiplicities, then checking anomaly cancellation. Reverse the question: **can the representation come from the symmetry embedding itself, with chirality and its cubic anomaly fixing the pair?**

Within the domain below, exactly one pair survives.

## One pair. Threefold chiral content.

Start with an effective proper inclusion of finite-dimensional compact real Lie algebras $\mathfrak h\subsetneq\mathfrak g$. Effective means that no nonzero ideal of $\mathfrak g$ lies inside $\mathfrak h$. Take the **entire adjoint complement** $q=\mathfrak g/\mathfrak h$, and impose two conditions:

$$
\mathrm{End}_{\mathfrak h}(q)\cong\mathbb C,
\qquad
\mathrm{Rad}(c_V)\ne 0.
$$

The first makes $q$ real-irreducible of complex type, with $q_{\mathbb C}=V\oplus V^{\ast}$ and $V\not\cong V^{\ast}$. The second asks that the cubic trace vanish whenever one input belongs to a nonzero ideal, with the other two ranging over all of $\mathfrak h$.

The unique solution, up to duality, is

$$
\mathfrak e_8\supset\mathfrak e_6\oplus\mathfrak{su}(3)_M,
\qquad
V=\mathbf{27}\boxtimes\mathbf3,
\qquad
\mathrm{Rad}(c_V)=\mathfrak e_6.
$$

This is a **uniqueness and no-go theorem over the stated domain**: one pair satisfies the conditions; every inequivalent alternative is excluded. No exceptional algebra, rank, representation dimension or family number is selected in advance.

The conditions also yield a compact homogeneous realization $G/H$. Homogeneity is the geometry of the qualifying algebra pair, not an additional assumption about physical spacetime.

## Follow the proof

1. **Classify the embeddings.** Both conditions enter the structural reduction to simple $\mathfrak g$ and maximal semisimple $\mathfrak h$. The all-rank argument excludes rank-deficient cases and reaches six full-rank cubic tests. Only the displayed exceptional pair survives.
2. **Resolve the geometry inside $E_6$.** Exhaust all $27\cdot36\cdot40=38{,}880$ maximal-subsystem triples and their six Weyl orbits. Each triple has a unique largest pairwise derived group. The two extremal orbits give the faithful Standard Model and left-right subgroup chains through this pair-first construction.
3. **Restrict the representation.** Along the identified Standard Model chain, $\mathbf{27}\boxtimes\mathbf3$ contains three minimal family modules, three vector-like $\mathbf5\oplus\overline{\mathbf5}$ pairs and six singlets. Taking the net chiral class gives $\chi(V)=3\chi(F_{\mathrm{SM}})$; duality reverses the sign.

The [paper](paper/paper.pdf) gives the argument in full. The [interactive website](https://emad-ii.github.io/chirality-standard-model/) opens it at four levels, from the experiments and the language of symmetry to the equations and certificates. Its animated exhibits, root geometry and films all live in this repository.

## Lean-checked theorem

Lean checks both directions of the compact-pair classification under the
stated hypotheses. The same isomorphism identifies the full cubic radical
and the two oriented matter halves. The selected Standard Model group
quotient and descent are also checked. This is not a Lean proof of exceptional
compact-group integration, uniqueness of the selected Standard Model
subalgebra, or global anomaly cancellation.

[Exact theorem](CubicAnomaly/Fixed/GlobalClassification.lean) ·
[Proof scope](formal/README.md) ·
[Reproduce the checks](verification/README.md#lean) ·
[Trust model for finite computation](verification/README.md#trust-model).

## Constructing the fixed candidate in Lean

The fixed-construction package builds the exceptional pair and its matter action.
The classification theorem identifies which compact Lie-algebra pairs are
isomorphic to this model. [Construction](CubicAnomaly/Fixed.lean) ·
[Classification](CubicAnomaly/Fixed/GlobalClassification.lean).

| Constructed object | Proved consequence |
| :--- | :--- |
| The 240 exceptional coordinate roots and Geck generators | An actual simple complex Lie algebra of dimension 248, an explicit identification with its adjoint module, and a simple compact real form of real dimension 248 |
| The root-coordinate grading modulo three | Actual homogeneous subspaces of dimensions `86 + 81 + 81`, with the bracket respecting degree |
| Commuting projected matrix units | Faithful `sl(5,ℂ) × sl(3,ℂ)` and Standard Model plus family embeddings into the actual degree-zero subalgebra |
| The signed exceptional matter basis | An explicit equivalence of the actual degree-one adjoint subspace with the constructed 81-dimensional matter module, preserving the embedded gauge and family action |
| A separating Cartan operator and reversible root-action tree | Irreducibility of the actual degree-one module under the entire 86-dimensional zero-grade algebra |
| The compact zero grade and its full real orthogonal complement | An actual effective proper pair of real dimensions 86 inside 248, with complement of dimension 162 and full real commutant exactly `ℂ` |
| The unitary determinant-one block group | A surjective map from `SU(3) × SU(2) × U(1)`, an actual central cyclic kernel of order six, the quotient isomorphism, and the integral charge congruence |
| Actual group actions on the same matter spaces | The covering kernel acts trivially, and the literal central-circle actions have the expected integer powers |
| Alternating tensors and the dual defining module | The five Standard Model family actions and charges, derived by coordinate equivalences |
| The Standard Model restriction of the 81-dimensional matter module | An equivariant splitting into three 15-dimensional families and a self-dual 36-dimensional remainder; the family and full module are not self-dual |
| The actual Standard Model Lie action | Vanishing linear trace and full local symmetric cubic on the 27-dimensional module |
| The actual exceptional half under the embedded gauge and family action | The full cubic radical is exactly the Standard Model ideal in that embedded algebra; the family cubic remains nonzero |
| The actual exceptional half under the entire zero-grade algebra | The full cubic radical is exactly the explicit 78-dimensional span of six coroots and 72 root vectors |
| The canonical Hermitian half of the actual compact pair | Its full cubic radical is nonzero, so the constructed pair satisfies the original algebraic hypotheses |

The 78-dimensional radical is Lie-isomorphic to the simple E₆ root-lattice
algebra. Its centralizer is the embedded family sl₃, and its action on the
81 is three copies of the irreducible 27 with first fundamental highest
weight. The original compact isotropy is the product of its 78-dimensional
simple radical and standard su(3), with the stated action on the canonical
half. Integration of the exceptional Lie algebra inclusions and compatibility
of the group actions with differentiation remain open in Lean.
[Fixed-candidate proof scope](formal/FixedCandidate.md).

## Run it yourself

Open the [master notebook in Colab](https://colab.research.google.com/github/emad-ii/chirality-standard-model/blob/main/Cubic_Anomaly_Master_Verification.ipynb) and choose **Runtime → Run all**. Python verification uses only the standard library. Enable **Run Lean** in the notebook for the pinned Lean 4 / Mathlib checks.

For local use, open [the notebook](Cubic_Anomaly_Master_Verification.ipynb) in Jupyter, or run:

```sh
python3 verification/python/run_all.py
```

The notebook records the source revision separately from the mathematical certificate. Two root realizations and two different subsystem-enumeration algorithms reconstruct the finite results. Corrupted-data tests check that invalid certificates are rejected.

| Method | What it establishes |
| :--- | :--- |
| **Manuscript proofs** | Global classification/completeness bridges, identification of the classified Lie pairs with the finite data, compact exceptional group integrations |
| **Exact Python computation** | Independent root realizations, complete finite censuses, subgroup kernels and chiral dimensions |
| **Lean 4 / Mathlib** | All-rank classification of the oriented compact Lie-algebra pair, identification of its full cubic radical, classical ambient exclusions, exceptional rank and cubic tests, and $E_6$ incidence and intrinsic pair ordering |

The fixed package additionally constructs the simple exceptional algebra and
compact real form, its actual graded adjoint spaces, and the faithful embedding
and matter equivalence. It proves the Standard Model group quotient and charge
lattice, derived matter actions, non-self-duality and three-family splitting,
and the full local anomaly and restricted radical statements listed above.
It also proves full zero-grade irreducibility, the exact 78-dimensional
cubic radical, and the original compact-pair hypotheses for the canonical
Hermitian half.

For a finite-dimensional compact real Lie algebra with an effective proper
isotropy subalgebra, choose a complex commutant equivalence on the entire
adjoint complement. The full mixed cubic radical of the canonical half is
nonzero exactly when the pair is isomorphic to the constructed compact E₈
pair. One real Lie algebra isomorphism identifies the isotropy and its
78-dimensional radical. Its complexification carries the positive and
negative matter eigenspaces to their respective fixed eigenspaces.
[Global classification](CubicAnomaly/Fixed/GlobalClassification.lean).

The formal scope gives the precise hypotheses, the geometric
abelian-rank convention and the proof of the classical and exceptional
exclusions. The verification notes describe the checks and the trust model
for the finite computations. [Formal scope](formal/README.md) ·
[Verification notes](verification/README.md).

## Everything in one place

| Read or explore | Source |
| :--- | :--- |
| Main paper | [PDF](paper/paper.pdf) · [LaTeX](paper/paper.tex) |
| Master verification notebook | [Colab](https://colab.research.google.com/github/emad-ii/chirality-standard-model/blob/main/Cubic_Anomaly_Master_Verification.ipynb) · [Jupyter](Cubic_Anomaly_Master_Verification.ipynb) |
| Interactive website and illustrations | [Live site](https://emad-ii.github.io/chirality-standard-model/) · [source and build instructions](website/README.md) |
| Equation film and selection pilot | [Videos, captions and editable source](media/README.md) |
| Exact checks and finite formalization | [Python and certificates](verification/) · [Lean](CubicAnomaly/) · [scope and trust model](verification/README.md#trust-model) |

[Download the complete repository](https://github.com/emad-ii/chirality-standard-model/archive/refs/heads/main.zip) to keep the paper, proofs, website and films together.

## Challenge the mathematics

Use the [independent-review prompt](docs/INDEPENDENT_MATH_AUDIT.md) with the complete sources. Ask for counterexamples, omitted cases and unjustified transitions, with precise locations and checks actually performed.

<p align="center">
  <a href="https://chatgpt.com/?q=Independently%20review%20From%20Chirality%20to%20the%20Standard%20Model%20at%20https%3A%2F%2Fgithub.com%2Femad-ii%2Fchirality-standard-model.%20Read%20the%20complete%20paper%20and%20inspect%20the%20notebook%2C%20exact%20Python%20verification%20and%20finite%20Lean%20theorems.%20Audit%20the%20effective%20compact%20Lie-algebra%20domain%2C%20entire%20adjoint%20complement%2C%20complex%20type%20and%20nonzero%20cubic%20radical%3B%20verify%20that%20both%20conditions%20support%20the%20structural%20reduction.%20Check%20all-rank%20completeness%2C%20the%20six%20cubic%20tests%2C%20E6%20incidence%20and%20the%20threefold%20net%20chiral%20class.%20Seek%20counterexamples%2C%20omitted%20cases%20and%20circular%20verification.%20Cite%20exact%20locations%2C%20the%20source%20revision%20and%20checks%20actually%20run.%20Distinguish%20manuscript%20proofs%2C%20computation%20and%20Lean's%20disclosed%20trust%20model.%20Request%20the%20PDF%20and%20ZIP%20if%20you%20cannot%20access%20the%20sources."><img src="https://img.shields.io/badge/Review-ChatGPT-10a37f?style=flat-square" alt="Review with ChatGPT" /></a>
  <a href="docs/INDEPENDENT_MATH_AUDIT.md#prompt"><img src="https://img.shields.io/badge/Review-Claude-d97757?style=flat-square" alt="Get the review prompt for Claude" /></a>
  <a href="docs/INDEPENDENT_MATH_AUDIT.md#prompt"><img src="https://img.shields.io/badge/Review-Gemini-4285f4?style=flat-square" alt="Get the review prompt for Gemini" /></a>
  <a href="https://grok.com/?q=Independently%20review%20From%20Chirality%20to%20the%20Standard%20Model%20at%20https%3A%2F%2Fgithub.com%2Femad-ii%2Fchirality-standard-model.%20Read%20the%20complete%20paper%20and%20inspect%20the%20notebook%2C%20exact%20Python%20verification%20and%20finite%20Lean%20theorems.%20Audit%20the%20effective%20compact%20Lie-algebra%20domain%2C%20entire%20adjoint%20complement%2C%20complex%20type%20and%20nonzero%20cubic%20radical%3B%20verify%20that%20both%20conditions%20support%20the%20structural%20reduction.%20Check%20all-rank%20completeness%2C%20the%20six%20cubic%20tests%2C%20E6%20incidence%20and%20the%20threefold%20net%20chiral%20class.%20Seek%20counterexamples%2C%20omitted%20cases%20and%20circular%20verification.%20Cite%20exact%20locations%2C%20the%20source%20revision%20and%20checks%20actually%20run.%20Distinguish%20manuscript%20proofs%2C%20computation%20and%20Lean's%20disclosed%20trust%20model.%20Request%20the%20PDF%20and%20ZIP%20if%20you%20cannot%20access%20the%20sources."><img src="https://img.shields.io/badge/Review-Grok-111827?style=flat-square" alt="Review with Grok" /></a>
  <a href="docs/INDEPENDENT_MATH_AUDIT.md#prompt"><img src="https://img.shields.io/badge/Review-DeepSeek-4d6bfe?style=flat-square" alt="Get the review prompt for DeepSeek" /></a>
  <a href="docs/INDEPENDENT_MATH_AUDIT.md#prompt"><img src="https://img.shields.io/badge/Review-Perplexity-20808d?style=flat-square" alt="Get the review prompt for Perplexity" /></a>
</p>

ChatGPT and Grok receive a prefilled request. The other badges open the full review prompt, with links to launch each model; copy the prompt into a fresh session. Model agreement is supplementary review, not a substitute for proof.

---

**Emad Mostaque · 6 September 2026**

*For my son Noah, on his eighteenth birthday.*

[Cite the work](CITATION.cff) · [Permissions](LICENSE.md)

Repository, computational verification, interactive website and video materials created with **GPT-6 Astra**.

## Lean assumptions and checked scope

The [verification guide](verification/README.md#trust-model) identifies two distinct kinds of trust. Deductive exports use only standard Lean axioms (`propext`, `Classical.choice`, and `Quot.sound`, or a subset). Named finite certificate calculations and the classification results derived from them also depend on Lean's compiled-evaluation trust axioms. The audit rejects project axioms and unfinished proofs in both cases. Ordinary definitions name or package the mathematical objects; their checked bodies are not extra axioms. The theorem signatures state the mathematical hypotheses.
