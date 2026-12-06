# Rewinding

Attempts to port reflection from EasyCrypt to SSProve.

## Build the Rocq project

With the `rewinding` opam switch active and the `rocq-released` repository
enabled, run these commands from this checkout.

```sh
opam pin add . --no-action --working-dir
opam install rewinding --deps-only --working-dir --jobs=4
make clean
make
```

[rewinding.opam](rewinding.opam) pins SSProve and Mending to exact GitHub
commits. The Blum case study uses Mending’s trace compiler to locate
the challenge call inside a general prover. Run `make clean` before
building with a different switch or after changing dependencies.

The default build checks [coin-toss](theories/CaseStudies/CoinToss.v),
[interactive Schnorr](theories/CaseStudies/InteractiveSchnorr.v),
[Fiat–Shamir for quadratic residuosity](theories/CaseStudies/FiatShamir.v), and
[Blum’s Hamiltonian-cycle protocol](theories/CaseStudies/Blum.v).
The coin-toss reduction bounds the probability of an accepted target bit by
`(1 + ε)/2` when every binder succeeds with probability at most `ε`. The
research notes describe the alternative implementations and trace prototype.
[Rewinding experiments](notes/rewinding-experiments.md)

### Fresh checkout and switch

Create and select the switch, then add Rocq's package repository.

```sh
opam switch create rewinding 5.4.1
eval "$(opam env --switch=rewinding --set-switch)"
opam repo add rocq-released https://rocq-prover.org/opam/released
opam update --repositories
```

Then install the dependencies and build as above.

## Shared theories

[`Reflection.v`](theories/Reflection.v) states and proves the rewindability
contract `RewProp` for compiled package exports. The supporting theories
cover [heap snapshots](theories/Reflection/HeapState.v), [forking from a
checkpoint](theories/Reflection/Fork.v), [retrying after a
miss](theories/Reflection/Retry.v), and [probability bounds for shared
checkpoints](theories/Reflection/CheckpointBounds.v).
Import the contract with `From Rewinding Require Import Reflection.`

## Case studies

The [EasyCrypt assumption inventory](notes/easycrypt-assumptions.md) links
the original declarations to the Rocq proofs and records remaining work.
The games and security proofs live in `theories/CaseStudies/`, with one file
per implemented protocol under the `Rewinding.CaseStudies` namespace.

* [Coin-toss](theories/CaseStudies/CoinToss.v)
* [Interactive Schnorr](theories/CaseStudies/InteractiveSchnorr.v)
* [Fiat–Shamir for quadratic residuosity](theories/CaseStudies/FiatShamir.v)
* [Blum’s Hamiltonian-cycle protocol](theories/CaseStudies/Blum.v)

## Related works

TODO explain and compare how they deal with this

* VCVio
* CatCrypt
