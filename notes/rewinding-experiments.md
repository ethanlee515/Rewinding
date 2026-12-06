# SSProve rewinding experiments

The case studies use a [heap-cell fork](../theories/Reflection/Fork.v) and
shared [checkpoint bounds](../theories/Reflection/CheckpointBounds.v).

## Forking at a procedure boundary

For the coin-toss game, the checkpoint is just after `commit` returns. Keep
the commitment and the heap from that run, then call `open` twice from that
heap. Interactive Schnorr extraction has the same shape. SSProve already
exposes the joint subdistribution of a return value and final heap through
`Pr_code`, so `Pr_code_bind` gives the checkpoint distribution directly.
This supplies the probability semantics that Firsov and Unruh obtain by
reflection in EasyCrypt. [Reflection, Rewinding, and Coin-Toss in EasyCrypt, §§1.4 and 3–5](../background-literature/2021-1078.pdf)

`fork_after` initializes one reserved SSProve cell and runs the component's
initialization inside it. It saves the private heap there with `get_state`
and restores it with `set_state` between branches. `fork_after_sound` gives
the joint output law and puts the second branch's final heap in the cell.
The same read and write laws supply `RewProp` for the compiled package
exports. [Heap-cell fork](../theories/Reflection/Fork.v) · [RewProp](../theories/Reflection.v)

The semantic result covers closed code, including code linked before the
transformation. `Pr_code` gives unresolved calls zero mass. For live imports,
the reduction needs a linking theorem that specifies which oracle state is
shared across runs and which state is restored.

## Explicit-heap alternative

The earlier `privatize` transform interpreted local reads and writes by
threading an explicit heap through `raw_code`, returning the heap alongside
the result and keeping sampling in SSProve. The fork passed the same
immutable heap value to both continuations. For closed code it gives the
same distribution of returned values as the heap-cell fork. Its auxiliary
state travels as a value and leaves the ambient heap untouched. The proof
of `RewProp` uses the heap-cell read and write laws directly. This gives a
second implementation to discuss in a paper on the role of memory in the
rewindability contract. [Historical `PrivateHeapFork.v`](https://github.com/ethanlee515/Rewinding/blob/b43618772f735aaff9b72e0377c8de03285d93a1/theories/Reflection/PrivateHeapFork.v)

## Probability bounds from a shared checkpoint

Let `S` be the checkpoint after initialization. Given `S`, let `a(S)` and
`b(S)` be the success probabilities of the two openings. The branches sample
independently given `S`, so the binding adversary's double-opening success
probability is `q = E[a(S)b(S)]`. Averaging over the shared `S` can correlate
the two runs.

- `two_openings` proves `E[a] + E[b] ≤ 1 + q`, even if `S` has total mass below
  one. It uses the pointwise inequality `(1 − a)(1 − b) ≥ 0`. The coefficient
  of `q` improves on the `1 + 2q` in the paper. With a fair challenge and
  deterministic, side-effect-free verification, the corresponding target-bit
  bound for coin-toss is `(1 + q)/2`. The event counts a verified opening
  whose bit XOR the challenge equals the target. The
  [coin-toss theorem](../theories/CaseStudies/CoinToss.v) applies this bound to the
  linked SSProve games for closed committer packages.
- `square_checkpoint` proves `E[p]² ≤ E[p²]` for checkpoint subdistributions.
  If the two branches run the same test, their joint success is `E[p²]`.
  For an interactive Σ-protocol with uniform challenges in a set `C`, the
  equal-challenge case costs at most `ε/|C|`, where `ε` is one-run acceptance.
  `distinct_challenge_bound` handles subdistributions. It shows that two
  accepting transcripts with different challenges occur with probability at
  least `ε² − ε/|C|`.
  [Zero-Knowledge in EasyCrypt, §4.2](../background-literature/2022-926.pdf)

## When the fork is inside a procedure

The original trace prototype used Mending to pause a single committer
program just before it received the other party's bit. It proved the joint
law of two continuations from a supplied trace and heap. The Blum port derives
both from a single execution and applies the joint law to construct the
binding attack. Its prover exports one entry point and requests a bit through
the verifier’s challenge procedure. [Trace theorem](../theories/Reflection/TraceFork.v)
· [Blum extraction](../theories/CaseStudies/Blum.v) · [Historical trace prototype](https://github.com/ethanlee515/Rewinding/blob/b43618772f735aaff9b72e0377c8de03285d93a1/experiments/CoinToss.v)

In a random-oracle signature proof, the first result identifies which hash
query to revisit. The reduction needs the continuation just before that
query and the state it had reached, including the oracle table. Mending's
`run_until_next_call` and `continue_after_call_at_trace` already stop at a call
and recover its continuation under a supplied answer. Its compiler
correctness theorem gives the law of a single linked run. The additional
theorem would describe two runs sharing the selected prefix, with an explicit
choice of which later draws are fresh. A proof that freezes the entire
private random tape needs to say how it does so. [Mending's trace compiler](https://github.com/ethanlee515/Mending/blob/0061e41a48d6548401e954e4b90d942adee8e92c/theories/NextMessage/Trace.v)

The discussion identified three milestones.

1. **Coin-toss.** [The port](../theories/CaseStudies/CoinToss.v) constructs a valid binding
   adversary from `commit` and two calls to `toss`, proves its success
   probability in the linked game, and applies `two_openings`.
2. **Interactive Schnorr.** The [case study](../theories/CaseStudies/InteractiveSchnorr.v)
   proves perfect completeness for one or more rounds and statistical witness
   extraction from a single interaction with a closed prover. The extractor
   runs two responses from the same commitment and uses SSProve's special
   soundness. The games start from the standard empty heap. A separate
   impersonation theorem would specify access to prior prover sessions.
   [SSProve's Schnorr extractor](https://github.com/SSProve/ssprove/blob/9a37fe0ab79d041f8d835e6cf18e37614b16a791/theories/Crypt/examples/Schnorr.v#L269-L285) · [Bellare–Palacio](https://cseweb.ucsd.edu/~mihir/papers/gq.pdf)
3. **Schnorr signatures.** Prove an output-selected fork for query-bounded
   SSProve packages, then account for signing simulation and random-oracle
   programming. The Bellare–Neven bound to compare against is
   `ε²/Q − ε/|C|` for `Q` candidate query slots. VCVio implements replay and
   CatCrypt runs two continuations from a saved oracle state. Both provide
   reference points for a theorem stated over SSProve's package interface.
   [Forking Lemma in EasyCrypt](https://eprint.iacr.org/2025/573) · [VCVio's replay proof](https://github.com/Verified-zkEVM/VCVio/blob/main/VCVio/CryptoFoundations/ReplayFork.lean) · [CatCrypt's adaptive forking proof](https://github.com/spitters/CatCrypt-core/blob/main/CatCryptCore/Crypto/OracleForkingLemma.lean)

## Check the theories

Run the default build from the repository root to check the shared theories
and case studies.

```sh
opam exec --switch=rewinding -- make
```

The recovered files compiled with Rocq 9.0.1, MathComp 2.6.0, Analysis 1.18.0,
and the SSProve revision in `rewinding.opam`. On this switch `Print Assumptions`
lists MathComp's propositional extensionality, dependent functional
extensionality, and constructive indefinite description. For the fork
theorems it also lists SSProve's abstract real type `Axioms.R`. The old
MathComp 2.5 experiment additionally listed the admitted interchange of
summations. Analysis 1.18.0 supplies a proof of that lemma. [SSProve's assumptions notes](https://github.com/SSProve/ssprove/blob/9a37fe0ab79d041f8d835e6cf18e37614b16a791/README.md)
