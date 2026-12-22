# Exact maxima with cyclic symmetry in Erdős problem 112

Jesús Sánchez Santamaría

Consider an oriented graph, with no loops or opposite arcs. Forbid both
a transitive triangle (arcs xy, yz and xz) and an independent set of
size k. How many vertices can such a graph have if it admits a specified
cyclic symmetry?

| Symmetry | k | Maximum order | Lean theorem in Maxima.lean |
|---|---:|---:|---|
| Two equal cycles | 7 | 38 | Rings.bicirculant7 |
| Two equal cycles | 8 | 46 | Rings.bicirculant8 |
| Two equal cycles | 9 | 60 | Rings.bicirculant9 |
| One cycle | 9 | 60 | Rings.circulant9 |

These are restricted maxima. The unrestricted Erdős-Rado numbers remain
outside the scope of the proof. In particular there is no assertion
that every 61-vertex oriented graph has one of the forbidden patterns.

## Reading the statements

In Rotation.lean, Maximum r k a asserts existence with r rings of length
a, and an upper bound of r times a vertices for every possible common
ring length m. The vertex labels are the natural numbers below r times m.
The permutation rotate adds one within each consecutive block of m labels.
Rotational requires only that the graph be invariant under this permutation.
Every permutation with the given cycle lengths has such a labeling.
The two rings need not be interchangeable. Graph.lean defines Good for
an arbitrary adjacency function and bounds the length of every duplicate-free
list with no internal arcs. This states the independence condition without
a choice of ordering.

## Proof

1. For a graph with no independent k-set, its order is below k².
   Both the in-neighbors and the out-neighbors of any vertex form
   independent sets. Its remaining non-neighbors cannot contain an
   independent (k-1)-set. Induction gives the cutoff in Graph.lean.
2. Rotation.lean checks that each ordered pair can be rotated to a
   representative determined by its two ring labels and its offset.
   It proves both directions of the equivalence with an assignment of
   Boolean variables to offsets for all relevant parameters.
3. Witness.lean verifies the lower examples. It sorts an arbitrary
   independent set and proves that a recursive search would find it.
4. Normalize.lean checks relabelings as injections on the vertices
   and verifies the induced action on all ordered pairs. If any crossing
   arc exists we can make the first vertex of ring A point to the first
   vertex of ring B. If A has a unit step, we can then make step 1 present
   by multiplying indices by a unit. The second relabeling preserves the
   first condition. Neither existence assumption is imposed on the graph.
5. Certificate.lean reconstructs clauses for orientation, triangle avoidance,
   the two normalization implications and selected k-sets. Each listed set
   is checked for size, distinctness and range. At least one ordered pair
   in each must be an arc. Selecting only some sets is sufficient because
   even this weaker formula is unsatisfiable. The formal proof does not
   need to trust the selection algorithm, the DIMACS generator or CaDiCaL.
   A tautological implication occupies a no-loop clause in Lean to preserve
   clause numbering when converting to the LRAT format.
6. Two7.lean, Two8.lean, Two9.lean and Cyclic.lean cover all larger orders
   below the cutoff. There are 5, 8, 10 and 20 exclusions respectively.
   The one-ring check covers every order 61 through 80 separately, including
   even orders. No argument assumes that deleting vertices preserves symmetry.

## Standalone verification

The [v1.1.0 release](https://github.com/jsanchezs/erdos-112/releases/tag/v1.1.0)
contains all 38 exclusions for k = 8 and 9. Use both parts for the
two-ring case with k = 9. The five exclusions for k = 7 are in
[standalone112.zip from v1.0.0](https://github.com/jsanchezs/erdos-112/releases/download/v1.0.0/standalone112.zip).

On Linux with Python 3.10+ and [cake_lpr](https://github.com/tanyongkiam/cake_lpr/tree/2f20b1486c7c22d9e78417c6e956004b3f0bf1f2)
on your PATH, extract each archive and run `python3 check.py` inside
its directory. This checks the witness and selected sets, regenerates
the CNF files byte for byte and checks the LRAT proofs with cake_lpr.
These checks require neither Lean nor a SAT solver.

## Reproducing the Lean proof

Use Linux with Lean 4.24.0, its bundled CaDiCaL 2.1.2 and Python 3.10+
with the standard library. In this directory run

    bash build.sh

The script generates DIMACS, binary LRAT, UTF-8 transport files and
Case*.lean modules locally. The package includes all 43 lists of selected
vertex sets. The binary proofs total about 3.2 GiB. Allow at least 20 GiB
of free disk space for those proofs, their encodings and Lean build files.
The verification machine has 24 GiB of RAM. The default build checks one
order at a time to limit peak memory. A full rebuild can take hours.
After a build, `sha256sum -c checksums.sha256` compares the lists, SAT
inputs and proofs with our run. A different solver build may produce a
different valid proof. The Lean checks are decisive in that case.
After the base modules and shared library have been built, one case can
be repeated with, for example,

    export LEAN_PATH=.
    export PATH="$(lean --print-prefix)/bin:$PATH"
    python3 prove.py 7 20 2
    python3 replay.py 7 20 2

The optional select_sets.py script discovers the lists by asking a SAT
solver for a candidate, finding an independent k-set, and adding a clause
to exclude it. To regenerate a list in an empty directory, install
python-sat 1.9.dev27 and run the script with the same three arguments.
It refuses to overwrite an existing list.

The proof uses Lean's standard LRAT.check_sound theorem and native_decide.
The final axiom reports include Lean.ofReduceBool and Lean.trustCompiler
alongside propext, Classical.choice and Quot.sound. Verification therefore
relies on Lean's native evaluation machinery. No sorry or custom axioms
are required. The work was developed with OpenAI Codex.
[Erdős Problem a Day](https://erdosproblemaday.com/submission/8wtzk6)
independently checked the two-ring maximum of 38 for k = 7.

## Prior work and scope of novelty

There is a precedent for the restricted question. The [July working
report](https://erdosproblemaday.com/report/112) establishes a cyclic
maximum of 20 for a different pair of forbidden configurations, an
independent triple and a transitive tournament of order four.

The [Erdős Problem a Day review](https://erdosproblemaday.com/day/112-orden-k63-between-30-and-32-and-four-new-lower-bounds)
and [Orden's record](https://zenodo.org/records/24390891) document
the 38- and 46-vertex lower bounds. The [November 11 repository](https://github.com/rsvaultpudgy-create/erdos-112-lower-bounds/blob/d305711817c06ad6dd47ffc602fbdfa34a08ed40/README.md#L78-L85)
gives the 60-vertex circulant and reports exclusions through 65 for k=9.
Its [log](https://github.com/rsvaultpudgy-create/erdos-112-lower-bounds/blob/d305711817c06ad6dd47ffc602fbdfa34a08ed40/LOG.md#L19)
already describes 60 as the maximum in that search. The same repository
reports a two-ring exclusion for k=6 on 30 vertices. A
[more recent note](https://cyborgmathematics.com/results/erdos-112-quadratic-upper-bound)
derives unrestricted thresholds of at most 43, 57 and 73 from two
computational statements. Even taking those bounds as given leaves
two-ring orders 40 and 42 for k=7, 48 through 56 for k=8 and 62 through
72 for k=9, in increments of two. Our proofs do not use that note.

The candidate contribution is the full two-ring maximality proof for
each of k=7,8,9, together with a complete formal check of the one-ring
maximum for k=9. We make no priority claim for the constructions or the
numerical observation of 60 in the single-ring search. The literature
search does not establish priority.
