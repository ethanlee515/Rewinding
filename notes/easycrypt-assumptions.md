# EasyCrypt assumptions for the four case studies

This is a source inventory of the declarations in the [CPP 2022 coin-toss artifact](https://github.com/dfirsov/easycrypt-rewinding/tree/af4ec015424daea71fe5efe144792e787071ff7c) and the [zero-knowledge artifact](https://github.com/dfirsov/easycrypt-zk-code/tree/6d35e437edb723f95eaa5fdc1544800aca3e2a25). It covers every `axiom` declaration in the case-study files and their recursive artifact imports, including `declare axiom`, repeated declarations in separate sections, and clone parameters. The appendix also records the protocol-specific standard-library contracts. The EasyCrypt core logic and general-purpose standard library are outside this inventory. The lists record source declarations, so they also include hypotheses discharged by a clone or carried by a helper theorem. The audit used source and clone inspection. EasyCrypt r2022.04's print commands display individual declarations. [Print grammar][ec-print]

## What Rocq already covers

| Case study | Existing proofs | Remaining assumptions or proof work |
| --- | --- | --- |
| Coin-toss | The linked games quantify over a closed committer package. [`fork_after_sound`](../theories/Reflection/Fork.v#L37) proves the shared-checkpoint law. [`coin_toss_security`](../theories/CaseStudies/CoinToss.v#L306) and [`coin_toss_from_binding`](../theories/CaseStudies/CoinToss.v#L350) give the Rocq counterpart to [`coin_toss_alice`][coin-result]. | The binding bound `epsilon` is a hypothesis on the commitment scheme. The game takes pure Boolean verification as input. An instantiation from an effectful verification procedure would need its own equivalence proof. |
| Interactive Schnorr | [`schnorr_special_soundness`](../theories/CaseStudies/InteractiveSchnorr.v#L178), [`schnorr_proof_of_knowledge`](../theories/CaseStudies/InteractiveSchnorr.v#L289), and [iterated completeness](../theories/CaseStudies/InteractiveSchnorr.v#L355) cover the corresponding EasyCrypt results. | The Rocq theorem is parameterized by [`GroupParam`][ssprove-schnorr], a finite group with a generator and prime order. Its extraction and completeness games start from the empty heap. |
| Fiat–Shamir for quadratic residuosity | [Perfect special soundness](../theories/CaseStudies/FiatShamir.v#L133), [proof of knowledge](../theories/CaseStudies/FiatShamir.v#L655), [iterated completeness](../theories/CaseStudies/FiatShamir.v#L691), [iterated soundness](../theories/CaseStudies/FiatShamir.v#L704), and [statistical zero knowledge](../theories/CaseStudies/FiatShamir.v#L440) with [sequential composition](../theories/CaseStudies/FiatShamir.v#L530). | The ZK games assume lossless verifier methods and expose the summary and final verifier state to an arbitrary randomized observer. The simulator gives the verifier one reserved heap cell and uses the shared retry lemmas. |
| Blum’s Hamiltonian-cycle protocol | [Completeness, special soundness, proof of knowledge, soundness, and statistical zero knowledge](../theories/CaseStudies/Blum.v), with sequential completeness and zero knowledge. The [trace fork](../theories/Reflection/TraceFork.v#L277) derives the checkpoint of a single-entry-point prover from the linked game. | The commitment scheme supplies correctness, losslessness, and statistical hiding. Extraction and soundness keep the probability of breaking its binding as an explicit term. Zero knowledge assumes a lossless verifier. |

**Shared contracts.** EasyCrypt's rewindability assumptions use an injective encoding of the full state owned by the module. Reading a snapshot is lossless and preserves that state. Restoring a valid snapshot replaces the state with the saved one, and the setter is lossless. The `_plus` variants in the simulator source package those facts in Hoare and probabilistic Hoare form. The Rocq theorem `compile_package_rew_prop` proves the contract for the compiled snapshot exports, using the private heap itself as the snapshot. Coin-toss and Schnorr save and restore that cell between branches. [EasyCrypt contract][gen-rb1] · [Rocq contract](../theories/Reflection.v#L19) · [Heap-cell fork](../theories/Reflection/Fork.v#L26)

**Termination and framing.** The coin-toss and Schnorr reductions use subdistributions and can count a call that produces no result as a failure to win. This removes their corresponding EasyCrypt losslessness premises. In ZK, the losslessness and equal-guess-distribution conditions still need a proof or an explicit hypothesis for the chosen verifier and distinguisher interfaces. The existing heap theorems describe an owned, reserved cell. `run_with_heap_spec` and `restore_private_on_failure` use initialized memory and linked code, so every effect to be restored has to be inside the private component. [Coin-toss game](../theories/CaseStudies/CoinToss.v#L34) · [Heap semantics](../theories/Reflection/HeapState.v#L51) · [Fiat–Shamir ZK premises][fs-zk]

**Generic probability.** EasyCrypt proves reflection from an abstract procedure to its output and final-state distribution. In the Rocq development that distribution is already given by `Pr_code`. The shared fork and retry results use it without requiring any equations about the body of a particular adversary. [Reflection in EasyCrypt][gen-reflection] · [Fork law](../theories/Reflection/Fork.v#L37) · [Retry law](../theories/Reflection/Retry.v#L77)

**Rocq assumptions check.** `Print Assumptions` on the coin-toss reduction, the Schnorr extraction and completeness theorems instantiated with SSProve's `GP_Z3`, and the fork, challenge-bound, snapshot and retry lemmas reported MathComp's propositional extensionality, dependent functional extensionality and constructive indefinite description. The SSProve probability theorems also use the abstract real type `Axioms.R`. The Fiat–Shamir probability theorems report those same four dependencies. Blum’s probabilistic theorems and trace laws also report those four dependencies. The perfect special soundness theorem for Fiat–Shamir and the transcript-level special soundness theorem for Blum are closed under the global context. [Dependency pins](../rewinding.opam) · [Schnorr group instance][ssprove-schnorr] · [Fiat–Shamir special soundness](../theories/CaseStudies/FiatShamir.v#L133)

## Case-study declarations

### Coin-toss

| EasyCrypt declarations | Meaning and Rocq status |
| --- | --- |
| `ips`, `unpair_pair` | Injective encoding of two snapshots with a left inverse. Ordinary products carry the checkpoint and branch outputs in the Rocq fork. [EasyCrypt][coin-decls] · [Rocq](../theories/Reflection/Fork.v#L26) |
| `Aol`, `Acl`, `Sgl` | Losslessness of `A.toss`, `A.commit`, and `S.gen`. The Rocq proof handles subdistributions for all three. [EasyCrypt][coin-game] · [Rocq](../theories/CaseStudies/CoinToss.v#L306) |
| `RewPropA` | Snapshot contract for the committer. The Rocq binder calls `fork_after` after commitment and preserves the shared state for both openings. [EasyCrypt][coin-game] · [Rocq binder](../theories/CaseStudies/CoinToss.v#L109) |
| `verify_det` | The effectful verification procedure returns the pure specification `Ver` with probability one. The Rocq games use the pure predicate directly. The bound on the binding game is an explicit premise of the corollary. [EasyCrypt][coin-game] · [Rocq games](../theories/CaseStudies/CoinToss.v#L18) · [Rocq corollary](../theories/CaseStudies/CoinToss.v#L350) |

### Interactive Schnorr

| EasyCrypt declarations | Meaning and Rocq status |
| --- | --- |
| `Schnorr_Extractability.ec` declares `P_response_ll`, `P_commitment_ll`, `rewindable_P_plus` | Lossless response and commitment, and the snapshot contract for the malicious prover. The Rocq proof uses a closed prover package, subdistributions, and `fork_after`. [EasyCrypt][schnorr-pok] · [Rocq extractor](../theories/CaseStudies/InteractiveSchnorr.v#L83) · [Rocq theorem](../theories/CaseStudies/InteractiveSchnorr.v#L289) |
| `Schnorr_Basics.ec` inherits `challenge_set_size`, `challenge_set_unique`, `ips`, `unpair_pair` through its generic clone | The source instantiates the challenge list with `to_seq (support dt)`. In Rocq a nonempty finite type enumerates the challenges without duplicates. [`challenge_count`](../theories/CaseStudies/InteractiveSchnorr.v#L307) gives the size and [`trial_challenge_mass`](../theories/CaseStudies/InteractiveSchnorr.v#L219) bounds each challenge's mass. Snapshot pairing uses a product. The group and sampler contracts imported by Schnorr are listed below. [EasyCrypt clone][schnorr-basics] |

### Fiat–Shamir for quadratic residuosity

| EasyCrypt source | Declarations and Rocq status |
| --- | --- |
| [`FS_Basics.ec`][fs-basics] | `zmod_distr_uni`, `zmod_distr_inv_closed`, `zmod_distr_inv`, `zmod_distr_weight` specify uniform sampling over exactly the invertible residues. Rocq samples from [the enumeration of units](../theories/CaseStudies/FiatShamir.v#L31) with [total mass one](../theories/CaseStudies/FiatShamir.v#L61). `FS_ips` and `FS_unpair_pair` encode pairs of snapshots, for which Rocq uses ordinary products. [The clone proves the two Boolean challenge-set obligations][fs-clone]. |
| [`FS_Sim1Property.ec` parameters][fs-sim-params] | `n_pos` assumes at least one protocol round. `N_pos` allows any nonnegative retry budget. `retry` already uses a natural-number budget, including zero. |
| [`FS_Sim1Property.ec` first section][fs-sim-rewind] | `V_summitup_ll`, `V_challenge_ll`, `rewindable_V_plus` assume lossless verifier methods and the snapshot contract. [Rocq restoration](../theories/Reflection/Retry.v#L50) supplies the rewind law for a private cell. |
| [`FS_Sim1Property.ec` second section][fs-sim-second] | `rewindable_V_plus2`, `summitup_ll`, `challenge_ll`, `D_guess_ll`, `D_guess_prop` repeat the snapshot and losslessness conditions and require the same guess distribution for equal arguments and specified globals. The Rocq [coupling](../theories/CaseStudies/FiatShamir.v#L226) uses the summary and verifier state as the observer’s inputs. It shifts the sampled unit by the witness for a true guess, then [splits on the fair guess](../theories/CaseStudies/FiatShamir.v#L258). |
| [`FS_Extractability.ec`][fs-pok] and [`FS_Soundness.ec`][fs-sound] | Both declare `P_response_ll`, `P_commitment_ll`, `rewindable_P_plus`. Rocq uses the [heap-cell extractor](../theories/CaseStudies/FiatShamir.v#L567) and [distinct-challenge bound](../theories/Reflection/CheckpointBounds.v#L158). The resulting [proof of knowledge](../theories/CaseStudies/FiatShamir.v#L655) and [soundness theorem](../theories/CaseStudies/FiatShamir.v#L666) count aborted prover calls as failures. |
| [`FS_ZeroKnowledge.ec`][fs-zk] | `Sim1_run_ll`, `V_summitup_ll`, `V_challenge_ll`, `D_guess_ll`, `P_response_ll`, `P_commitment_ll`, `simn_simulate_ll`, `D_guess_prop`, `rewindable_V_plus`. Rocq assumes [losslessness of the verifier’s two methods](../theories/CaseStudies/FiatShamir.v#L306), models the observer by its output subdistribution, and uses the proved [snapshot and attempt law](../theories/CaseStudies/FiatShamir.v#L341). The bounds are `2^(-N)` for [one round](../theories/CaseStudies/FiatShamir.v#L440) and `n * 2^(-N)` for [n rounds](../theories/CaseStudies/FiatShamir.v#L530) with `N` attempts per round. [EasyCrypt ZK theorems][fs-zk-thm] |

### Blum’s Hamiltonian-cycle protocol

The formal EasyCrypt game commits to the relabelled adjacency matrix and reveals the permutation in the full opening. Rocq follows the game in the source. The Rocq verifier still exports challenge and summary methods, and the simulator returns a fixed fallback summary when its retry budget runs out. [EasyCrypt game][blum-game] · [Rocq game](../theories/CaseStudies/Blum.v#L106)

| EasyCrypt source | Declarations and Rocq status |
| --- | --- |
| [`Blum_Basics.ec` parameters][blum-params] | `K_pos` requires a positive vertex count. `HB_ips` and `HB_unpair_pair` encode snapshot pairs, for which Rocq has products. [The clone proves the two Boolean challenge-set obligations][blum-clone]. |
| [`Blum_Basics.ec` path operations][blum-graph] | `prj_path_size`, `prj_path_map`, `prj_path_in`, `prj_path_zip`, `prj_path_compl_graph`, `prj_rep`, `rep_prj`, `rep_path_map`, `rep_path_distr` specify projection and replacement of the cycle edges, their interaction with lists, and how replacement commutes with a product distribution of commitments. Rocq indexes openings by edges and proves that masking the openings commutes with sampling. The domain issue in the source remains relevant to its list-based statements. |
| [`Blum_Basics.ec` graph operations][blum-graph] | `permute_compl_graph`, `compl_graph_prop`, `permute_graph_size`, `witness_under_permutation`, `permute_graph_inv`, `perm_eq_permute` specify the complete graph, preservation of size and witnesses, and inverse relabeling. Rocq defines adjacency over finite vertex pairs and proves that relabeling preserves the Hamiltonian-cycle relation. |
| [`misc/Permutation.ec`][blum-perm] | `perm_d_uni`, `perm_d_lossless`, `perm_d_inv_closed`, `perm_d_comp_closed`, `perm_d_correct`, `perm_d_mk_perm`, `inv_left`, `inv_right`, `mk_perm_inv` specify the sampler, its support, and inversion. Rocq uses MathComp finite permutations and samples their indices uniformly. The proof uses the invariance of that sampler under multiplication by a fixed permutation. |
| [`CommitmentSpecial.ec`][blum-commitment] | `Com_sound`, `Com_lossless` specify correctness and losslessness. `eps_ge0`, `eps2_ge0` constrain the errors to `0 ≤ eps` and `0 ≤ eps2 < 1/4`. `comm_scheme_hiding_eps` bounds a two-game difference and `comm_scheme_hiding_eps2` bounds the guessing advantage. Rocq uses commitment correctness, losslessness, and a single-bit statistical hiding bound. The [extraction theorem][blum-pok] keeps binding-experiment success as an explicit error term. |
| [`Blum_Extractability.ec`][blum-pok] and [`Blum_Soundness.ec`][blum-sound] | Both declare `P_response_ll`, `P_commitment_ll`, `P_rewindable`. The [trace fork](../theories/Reflection/TraceFork.v#L277) provides the shared checkpoint. The Rocq extraction game implements the [reduction from an inconsistent opening to a binder][blum-special] and handles prover aborts as failures. |
| [`Blum_Sim1Property.ec` first section][blum-sim-rewind] | `V_summitup_ll`, `V_challenge_ll`, `P_response_ll`, `P_commitment_ll`, `rewindable_V_plus`. Verifier and honest-prover losslessness and the snapshot contract. The [generic restore law](../theories/Reflection/Retry.v#L50) is proved. |
| [`Blum_Sim1Property.ec` second section][blum-sim-second] | `statGood` supplies a valid statement and witness. `V_summitup_ll`, `D_run_ll`, `V_summitup_ll2`, `V_challenge_ll2`, `D_guess_prop`, `rewindable_V_plus` supply termination, framing and snapshots. The [clones][blum-sim-clones] leave the inherited `n_pos` and `N_pos` abstract. The [one-attempt proof][blum-sim-error] allows nonzero hiding error and uses a lower bound on success. Rocq proves both properties from the single-bit hiding bound and applies [approximate retry](../theories/Reflection/Retry.v#L222). |
| [`Blum_ZeroKnowledge.ec`][blum-zk] | `stat_wit`, `Sim1_run_ll`, `V_summitup_ll`, `V_challenge_ll`, `D_guess_ll`, `P_response_ll`, `P_commitment_ll`, `simn_simulate_ll`, `D_guess_prop`, `rewindable_V_plus`. These supply the valid instance, losslessness and framing, and snapshots. Rocq combines the simulator and restoration lemmas with a sequential hybrid over the verifier’s state. Its observer receives the summary and final verifier state. With single-bit hiding error `epsilon` and `delta` equal to that error times the number of matrix entries, the one-round bound is `2*delta/(1/2-delta) + (1/2+delta)^N` for `delta < 1/2`. The sequential bound multiplies by the number of rounds. |

Two source contracts need restrictions before they can be proved for a concrete port.

- **Path replacement.** Taking `w = []` in `prj_path_size` makes `prj_path [] s` empty for every `s`. The unconditional `rep_prj` then says that every replacement list `l` is empty, including singleton lists. A concrete round-trip theorem needs an admissible path and replacement lengths. [Graph axioms][blum-graph]
- **Commitment hiding.** `Unhider.choose` can return lists of different lengths. The commitment list preserves the selected length, so a lossless adversary can distinguish an empty list from a singleton with certainty. This violates the stated `eps2 < 1/4` guessing bound. The guessing formulation also needs a losslessness condition to use a baseline of `1/2`. Equal-length challenges and the relevant termination conditions belong in the port’s hiding game or its hypotheses. [Hiding games][blum-commitment]

## Appendix on imported declarations

The tables include the source names of helper axioms even when the case-study proof supplies them as premises or the clone discharges them. Files with zero declarations have no rows. The coin-toss import closure contains 59 declarations including `CoinToss.ec`. The three sigma-protocol case studies and their artifact imports contain 180 in total, counting each source declaration once. The counts exclude standard-library declarations.

### Coin-toss helpers

| EasyCrypt source | Declarations | Rocq counterpart |
| --- | --- | --- |
| [`RewBasics.ec`][coin-rb] | `ips`, `unpair_pair`, and two `RewProp` blocks ([first][coin-rb1], [second][coin-rb2]) | Native products and the [snapshot specs](../theories/Reflection/HeapState.v#L25). |
| `RewCommutes.ec` | Each of two theories declares `ips`, `unpair_pair`, `Bsens`, `RewProp`. [First][coin-commutes] · [second][coin-commutes2] | The case-study fork gives the needed joint distribution. The general commutation theorem for arbitrary wrappers is unported. |
| [`RewCommutesSimple.ec`][coin-commutes-simple] | `ips`, `unpair_pair`, `RewProp` | [`fork_after_sound`](../theories/Reflection/Fork.v#L37) gives two calls from the same private heap. |
| `RewSumBindingAux.ec` | `ips`, `unpair_pair`, `Afl`, `Agl`, `Ass`, `Bsens`. [Pairing][coin-aux] · [procedure hypotheses][coin-aux-section] | The [linked binder proof](../theories/CaseStudies/CoinToss.v#L253) obtains the initialized checkpoint once, with subdistribution semantics and independent continuations. |
| [`RewSumBindingGeneric.ec`][coin-gen] | `ips`, `unpair_pair`, `Afl`, `Agl`, `Bin`, `Bsens`, `Bsens'`, `Bsens''`, `Bsens'''`, `RewProp` | The paired results and initialization are represented directly in the [fork law](../theories/Reflection/Fork.v#L37). [`two_openings`](../theories/Reflection/CheckpointBounds.v#L76) supplies the sum bound used in the reduction. |
| [`RewSumBindingCommitment.ec`, `SumBinding`][coin-sb] | `ips`, `unpair_pair`, `m1nem2`, `RewProp`, `verify_det`, `Aoll`, `Acl`, `Sgl` | The case study uses distinct Boolean messages, pure verification, and the [linked binder](../theories/CaseStudies/CoinToss.v#L134). |
| [`RewSumBindingCommitment.ec`, `PedersenExample`][coin-ped] | `ips`, `unpair_pair`, `m1nem2`, `All`, `Acl`, `RewProp` | The imported file also includes this separate instantiation. The Rocq coin-toss proof is parameterized by its commitment scheme and has no Pedersen instantiation. |
| [`RewWithInit.ec`][coin-init] | `ips`, `unpair_pair`, `Bsens`, `Bsens2`, `RewProp`, `ll_A_run`, `ll_B_init` | [`fork_after_sound`](../theories/Reflection/Fork.v#L37) and [`square_checkpoint`](../theories/Reflection/CheckpointBounds.v#L101) give the shared initialization and probability inequality. |

### Sigma-protocol helpers

| EasyCrypt source | Declarations | Rocq counterpart |
| --- | --- | --- |
| [`GenericBasics.eca`][gen-basics] | `challenge_set_size`, `challenge_set_unique` | Finite challenge types in Schnorr. Boolean challenges in the two planned ports. |
| [`GenericCompleteness.eca`][gen-complete] and [`GenericSoundness.eca`][gen-sound] | `completeness`, `soundness` are one-round hypotheses used for sequential repetition. | Schnorr, Fiat–Shamir, and Blum prove one-round and iterated completeness. Fiat–Shamir also proves [iterated soundness](../theories/CaseStudies/FiatShamir.v#L704). |
| `GenericSpecialSoundness.eca` | `Computational` has `P_response_ll`, `P_commitment_ll`, `rewindable_P_plus`. `Perfect` repeats those and adds `perfect_special_soundness`. [Computational][gen-special-comp] · [Perfect][gen-special-perf] | [Schnorr special soundness](../theories/CaseStudies/InteractiveSchnorr.v#L178) proves the perfect premise for that protocol. Fiat–Shamir proves the [perfect premise](../theories/CaseStudies/FiatShamir.v#L133) for quadratic residuosity. Rocq constructs a [binding attack](../theories/CaseStudies/Blum.v#L379) from two inconsistent accepted openings for Blum. |
| `GenericZeroKnowledge.eca`, generic parameters | `ips`, `unpair_pair`, `n_pos`, `N_pos`. [Pairing][gen-zk-top] · [rounds][gen-zk-n] · [retry limit][gen-zk-N] | Products and natural-number retry budgets. |
| [`GenericZeroKnowledge.eca`, `SequentialComposition`][gen-zk-seq] | `sim_run_ll`, `V_summitup_ll`, `V_challenge_ll`, `P_response_ll`, `P_commitment_ll`, `D_guess_ll`, `D_guess_prop` | The Fiat–Shamir [sequential bound](../theories/CaseStudies/FiatShamir.v#L530) composes a uniform one-round observation bound. The [Blum sequential bound](../theories/CaseStudies/Blum.v#L1214) uses the same composition principle with a positive one-round error. |
| [`GenericZeroKnowledge.eca`, `OneShotSimulator.Computational`][gen-zk-comp] | `sim1_run_ll`, `V_summitup_ll`, `V_challenge_ll`, `D_guess_ll`, `sim1_rew_ph`, `D_guess_prop` | [Restore on a miss](../theories/Reflection/Retry.v#L50) and [the retry bound for exact success agreement](../theories/Reflection/Retry.v#L147) are proved. |
| [`GenericZeroKnowledge.eca`, `OneShotSimulator.Statistical`][gen-zk-stat] | `epsilon_pos`, `sim1_run_ll`, `V_summitup_ll`, `V_challenge_ll`, `D_guess_ll`, `D_guess_prop` | The [approximate retry theorem](../theories/Reflection/Retry.v#L222) extends the exact Fiat–Shamir retry bound to Blum’s positive one-attempt error. |
| `ExtractabilityEquations.ec` | `allcs_uniq`, `allcs_all` in the averaging helper. The extraction theory has `duni`, `dll`, `allcs_uniq`, `allcs_all`, `ss`, `A_ll`, `A_init_ll`, `rewindable_A_plus`. [Averaging][gen-extract1] · [sampler][gen-extract2] · [procedures][gen-extract3] | The generic clone proves the sampler facts from uniform sampling on a distinct nonempty list. The Rocq [distinct-challenge bound](../theories/Reflection/CheckpointBounds.v#L158) only needs the per-challenge probability cap plus the shared-checkpoint law. Schnorr discharges the cap via [`trial_challenge_mass`](../theories/CaseStudies/InteractiveSchnorr.v#L219). |
| `HybridArgumentWithParameter.ec` | Both sections declare `q_ge0`, `losslessL`, `losslessOb1`, `losslessOb2`, `losslessA`. The second also declares `A_call`, a bound on the number of oracle calls. [First][gen-hyb1] · [second][gen-hyb2] | The Rocq case studies prove the sequential hybrids with a uniform one-round observation bound. |
| `MemoryProps.ec` | `A_run_ll` in each of the first two sections, then `A_init_ll`, `A_run2_ll`, and then `A_init_ll1`, `A_run2_ll1`, `A_run1_ll1`. These are losslessness premises for state-preservation and composition lemmas. [First][gen-mem1] · [second][gen-mem2] · [third][gen-mem3] · [fourth][gen-mem4] | The existing Rocq memory lemmas cover the owned cell and fork. The ZK hybrid's concrete memory relation remains to specify and prove. |
| [`Sim1Equations.ec`][gen-sim] | `whp_axp`, `Sim1_ll`, `Sim1_rew_ph`, `D_ll`, `Estart` | The restore law covers the miss invariant. `retry` starts with the fallback marked unsuccessful. The Rocq observer can depend on the returned summary and final state. [Rocq retry](../theories/Reflection/Retry.v#L37) |
| `WhileNoSuccess.ec` | `ips`, `unpair_pair`, `A_ll`, `A_rew_ph`. [Pairing][gen-nosuccess-pair] · [loop premises][gen-nosuccess-run] | [`retry_failure_probability`](../theories/Reflection/Retry.v#L77) gives the exact all-miss probability from the restore invariant. |
| [`WhileSplit.ec`][gen-while] | `A_ll`, `A_rew_ph`, `whp_axp`, `D_ll` | [`retry_success_probability`](../theories/Reflection/Retry.v#L110) accounts for the successful contribution. [`retry_observation_bound`](../theories/Reflection/Retry.v#L147) also accounts for what the distinguisher can see after exhaustion. |
| `rewinding/RewBasics.ec` | `ips`, `unpair_pair`, and two `RewProp` blocks. [Pairing][gen-rb] · [first][gen-rb1] · [second][gen-rb2] | Products and the [snapshot implementation](../theories/Reflection/HeapState.v#L19). |
| [`rewinding/RewWithInit.ec`][gen-init] | `ips`, `unpair_pair`, `Bsens`, `Bsens2`, `RewProp`, `ll_B_init` | [`fork_after_sound`](../theories/Reflection/Fork.v#L37) constructs both branches from the same initialized state. |

### Protocol-specific EasyCrypt library contracts

| Import | Contract and Rocq status |
| --- | --- |
| [`Commitment`][coin-commitment] | Coin-toss takes the abstract commitment interface and uses its binding experiment. The interface declares procedures. The assumption that every binder has small success probability enters the Rocq [corollary](../theories/CaseStudies/CoinToss.v#L350) as a hypothesis. |
| [`CyclicGroup`][ec-cyclic] | Schnorr imports generator/log inverse laws `gpow_log`, `log_gpow`, inverse/division laws `inv_def`, `div_def`, and exponent laws `mul_pow`, `pow_pow`. Rocq uses MathComp's finite group laws and a generator supplied by [`GroupParam`][ssprove-schnorr]. These are algebraic laws, with no computational discrete-log hardness premise in the EasyCrypt extractability theorem. |
| `PrimeField`, imported by `CyclicGroup` | The algebraic declarations are `q_pos`, `non_trivial`, `addC`, `addA`, `addf0`, `addfN`, `sub_def`, `mulC`, `mulA`, `mulf1`, `mulfV`, `mulfDl`, `div_def`, `mulf_eq0`, `pow0`, `powS`, `powN`, `ofint0`, `ofintS`, `ofintN`, `toint_bounded`, `oftoint`, `toofint_mod`. The distribution has `dt_fu`, `dt1E`, `dt_ll`. Rocq uses MathComp's finite field `'Z_q`, with `q` supplied by a prime-order generator, and uniform finite sampling. The optional EasyCrypt cost theories are unused by these security statements. [Field][ec-field] · [sampler][ec-field-distr] · [Rocq group and field][ssprove-schnorr] |
| [`ZModP.ZModRing`][ec-zmod] | Fiat–Shamir clones the ring with modulus `p ≥ 2` (`ge2_p`). The residue representation clones [`Subtype`][ec-subtype] with `insubN`, `insubT`, `valP`, `valK`, `insubW`. The case study uses units of a modular ring. The Rocq port uses MathComp’s rings of residues modulo `modulus_offset + 2` and [uniform sampling over their units](../theories/CaseStudies/FiatShamir.v#L31). |
| `CyclicGroup` and `PrimeField` cost theories | `ge0_cg`, `ge0_cf`, `ge0_cdt` specify nonnegative operation and sampling costs in optional theories. The Schnorr artifact makes no cost claim. [Group costs][ec-cyclic-cost] · [field and sampling costs][ec-field-cost] |

[coin-decls]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/CoinToss.ec#L9-L10
[coin-game]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/CoinToss.ec#L111-L128
[coin-result]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/CoinToss.ec#L354-L363
[coin-rb]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewBasics.ec#L1-L10
[coin-rb1]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewBasics.ec#L81-L88
[coin-rb2]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewBasics.ec#L158-L165
[coin-commutes]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewCommutes.ec#L25-L95
[coin-commutes2]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewCommutes.ec#L286-L379
[coin-commutes-simple]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewCommutesSimple.ec#L22-L136
[coin-aux]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewSumBindingAux.ec#L13-L14
[coin-aux-section]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewSumBindingAux.ec#L141-L144
[coin-sb]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewSumBindingCommitment.ec#L17-L111
[coin-ped]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewSumBindingCommitment.ec#L237-L308
[coin-gen]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewSumBindingGeneric.ec#L19-L84
[coin-init]: https://github.com/dfirsov/easycrypt-rewinding/blob/af4ec015424daea71fe5efe144792e787071ff7c/RewWithInit.ec#L24-L139
[coin-commitment]: https://github.com/EasyCrypt/easycrypt/blob/512f0f2bd8dc8c1132f3cd138a17d57d4db9c514/theories/crypto/Commitment.ec#L10-L74
[schnorr-basics]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/Schnorr/Schnorr_Basics.ec#L34-L54
[schnorr-pok]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/Schnorr/Schnorr_Extractability.ec#L10-L36
[ec-cyclic]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/oldlibs/CyclicGroup.ec#L1-L28
[ec-cyclic-cost]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/oldlibs/CyclicGroup.ec#L91-L96
[ec-field]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/oldlibs/PrimeField.ec#L5-L63
[ec-field-distr]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/oldlibs/PrimeField.ec#L176-L194
[ec-field-cost]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/oldlibs/PrimeField.ec#L194-L209
[ec-zmod]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/algebra/ZModP.ec#L7-L19
[ec-subtype]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/theories/structure/Subtype.eca#L16-L39
[ssprove-schnorr]: https://github.com/SSProve/ssprove/blob/9a37fe0ab79d041f8d835e6cf18e37614b16a791/theories/Crypt/examples/Schnorr.v
[fs-basics]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Basics.ec#L10-L28
[fs-clone]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Basics.ec#L50-L69
[fs-pok]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Extractability.ec#L8-L28
[fs-sound]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Soundness.ec#L8-L49
[fs-sim-params]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Sim1Property.ec#L7-L21
[fs-sim-rewind]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Sim1Property.ec#L83-L105
[fs-sim-second]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Sim1Property.ec#L144-L167
[fs-sim-coupling]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_Sim1Property.ec#L433-L474
[fs-zk]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_ZeroKnowledge.ec#L23-L46
[fs-zk-thm]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/FiatShamir/FS_ZeroKnowledge.ec#L51-L95
[blum-game]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Basics.ec#L70-L145
[blum-params]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Basics.ec#L14-L23
[blum-graph]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Basics.ec#L148-L182
[blum-clone]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Basics.ec#L99-L118
[blum-pok]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Extractability.ec#L8-L38
[blum-sound]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Soundness.ec#L8-L41
[blum-special]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_SpecialSoundness.ec#L289-L315
[blum-sim-clones]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Sim1Property.ec#L8-L11
[blum-sim-rewind]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Sim1Property.ec#L56-L79
[blum-sim-second]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Sim1Property.ec#L134-L160
[blum-sim-error]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_Sim1Property.ec#L1001-L1056
[blum-zk]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/Blum_ZeroKnowledge.ec#L12-L49
[blum-commitment]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/case_studies/HamiltonBlum/CommitmentSpecial.ec#L4-L74
[blum-perm]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/Permutation.ec#L13-L30
[gen-basics]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericBasics.eca#L13-L19
[gen-complete]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericCompleteness.eca#L125-L133
[gen-sound]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericSoundness.eca#L54-L65
[gen-special-comp]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericSpecialSoundness.eca#L65-L108
[gen-special-perf]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericSpecialSoundness.eca#L335-L355
[gen-zk-top]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L11-L16
[gen-zk-n]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L69-L89
[gen-zk-seq]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L178-L185
[gen-zk-N]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L709-L728
[gen-zk-comp]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L798-L804
[gen-zk-stat]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/generic/GenericZeroKnowledge.eca#L897-L916
[gen-extract1]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/ExtractabilityEquations.ec#L17-L21
[gen-extract2]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/ExtractabilityEquations.ec#L238-L247
[gen-extract3]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/ExtractabilityEquations.ec#L303-L324
[gen-hyb1]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/HybridArgumentWithParameter.ec#L194-L205
[gen-hyb2]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/HybridArgumentWithParameter.ec#L499-L514
[gen-mem1]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/MemoryProps.ec#L14-L17
[gen-mem2]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/MemoryProps.ec#L214-L217
[gen-mem3]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/MemoryProps.ec#L303-L308
[gen-mem4]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/MemoryProps.ec#L501-L507
[gen-sim]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/Sim1Equations.ec#L44-L54
[gen-nosuccess-pair]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/WhileNoSuccess.ec#L240-L247
[gen-nosuccess-run]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/WhileNoSuccess.ec#L339-L343
[gen-while]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/misc/WhileSplit.ec#L41-L48
[gen-rb]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/rewinding/RewBasics.ec#L4-L9
[gen-rb1]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/rewinding/RewBasics.ec#L84-L95
[gen-rb2]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/rewinding/RewBasics.ec#L159-L174
[gen-init]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/rewinding/RewWithInit.ec#L24-L139
[gen-reflection]: https://github.com/dfirsov/easycrypt-zk-code/blob/6d35e437edb723f95eaa5fdc1544800aca3e2a25/rewinding/ReflectionTemp.ec#L267-L269
[ec-print]: https://github.com/EasyCrypt/easycrypt/blob/577c8820d4f34348e112814069730d16be6f970d/src/ecParser.mly#L3801-L3817
