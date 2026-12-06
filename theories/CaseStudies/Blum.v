From Stdlib Require Import Utf8.
Set Warnings "-ambiguous-paths,-notation-overridden,-notation-incompatible-format".
From mathcomp Require Import ssreflect ssrfun ssrbool eqtype choice ssrnat seq fintype finfun
  bigop order algebra fingroup perm distr reals realsum arithmetic_tactic.
From extructures Require Import ord fset fmap.
From SSProve Require Import NominalPrelude.
From SSProve.Crypt Require Import Axioms Casts.
From SSProve.Crypt.nominal Require Import Pr.
From Rewinding.Reflection Require Import HeapState Retry CheckpointBounds TraceFork.
From Mending.NextMessage Require Import Trace.

Import PackageNotation pkg_heap GRing.Theory Num.Theory Order.Theory.
Local Open Scope package_scope.
Local Open Scope ring_scope.
Set SsrOldRewriteGoalsOrder.

Section Blum.

Variable vertex_offset : nat.
Local Notation Vertex := 'I_vertex_offset.+1.
Local Notation Edge := (Vertex * Vertex)%type.
Local Notation Relabeling := {perm Vertex}.

Definition vertex := chFin vertex_offset.+1.
Definition edge := chProd vertex vertex.
Definition graph := chMap edge chBool.
Definition cycle := chFin #|{: Relabeling}|.

Definition adjacent (g : graph) (e : Edge) := odflt false (g e).

Local Definition orientation (w : cycle) : Relabeling := enum_val w.

Local Definition order_cycle (w : Relabeling) : cycle := enum_rank w.

Local Lemma order_cycleK : cancel order_cycle orientation.
Proof. exact: enum_rankK. Qed.

Local Definition relabel_cycle (p : Relabeling) (w : cycle) : cycle :=
  order_cycle (orientation w * p)%g.

Definition cycle_vertices (w : cycle) : seq Vertex := map (orientation w) (enum Vertex).

Definition cycle_edges (w : cycle) : seq Edge :=
  let vertices := cycle_vertices w in zip vertices (rot 1 vertices).

Definition hamiltonian (g : graph) (w : cycle) := all (adjacent g) (cycle_edges w).

Local Definition edges : seq Edge := enum [pred e : Edge | true].

Definition complete_graph : graph := mkfmapf (fun _ => true) (fset edges).

Definition relabel (g : graph) (p : Relabeling) : graph :=
  mkfmapf (fun e => adjacent g ((p^-1)%g (fst e), (p^-1)%g (snd e))) (fset edges).

Local Lemma all_edges e : e \in fset edges.
Proof. by rewrite in_fset mem_enum. Qed.

Local Lemma adjacent_relabel g p e :
  adjacent (relabel g p) e = adjacent g ((p^-1)%g (fst e), (p^-1)%g (snd e)).
Proof. by rewrite /adjacent /relabel mkfmapfE all_edges. Qed.

Local Definition relabel_edge (p : Relabeling) (e : Edge) : Edge :=
  (p (fst e), p (snd e)).

Local Lemma zip_relabel (p : Relabeling) (xs ys : seq Vertex) :
  zip (map p xs) (map p ys) = map (relabel_edge p) (zip xs ys).
Proof. by elim: xs ys => [|x xs IH] [|y ys] //=; rewrite IH. Qed.

Local Lemma cycle_edges_relabel (p : Relabeling) (w : cycle) :
  cycle_edges (relabel_cycle p w) = map (relabel_edge p) (cycle_edges w).
Proof.
have vertices : cycle_vertices (relabel_cycle p w) = map p (cycle_vertices w).
  rewrite /cycle_vertices /relabel_cycle order_cycleK -map_comp.
  by apply: eq_map => x; rewrite permM.
by rewrite /cycle_edges vertices -map_rot zip_relabel.
Qed.

Lemma hamiltonian_relabel (g : graph) (w : cycle) (p : Relabeling) :
  hamiltonian (relabel g p) (relabel_cycle p w) = hamiltonian g w.
Proof.
rewrite /hamiltonian cycle_edges_relabel all_map.
by apply: eq_all => [[x y]]; rewrite /= adjacent_relabel /= !permK.
Qed.

Lemma complete_graph_hamiltonian (w : cycle) : hamiltonian complete_graph w.
Proof. by apply/allP => e _; rewrite /adjacent /complete_graph mkfmapfE all_edges. Qed.

Context {Commitment Opening : choice_type}.
Variable commit : bool -> distr R (prod_choiceType Commitment Opening).
Variable check : bool -> Commitment -> Opening -> bool.

Local Notation Table A := (chMap edge A).
Definition commitments := Table Commitment.
Definition openings := Table Opening.
Definition response := chSum (chProd cycle openings) (chProd cycle openings).
Definition binding_evidence := chProd Commitment (chProd Opening Opening).

Definition check_edge (cs : commitments) (os : openings) b e :=
  match cs e, os e with
  | Some c, Some o => check b c o
  | _, _ => false
  end.

(** The graph opening discloses the relabeling and opens every entry.
    The cycle opening discloses only the openings for the listed cycle. *)
Definition verify (g : graph) (cs : commitments) (challenge : bool) (r : response) : bool :=
  match r with
  | inl (p, os) => challenge && [forall e : Edge, check_edge cs os (adjacent (relabel g (orientation p)) e) e]
  | inr (w, os) => ~~ challenge && all (check_edge cs os true) (cycle_edges w)
  end.

Definition check_binding (evidence : binding_evidence) :=
  let '(c, (o0, o1)) := evidence in check false c o0 && check true c o1.

Definition conflicting_openings (cs : commitments) (full partial : openings) e :
    option binding_evidence :=
  match cs e, full e, partial e with
  | Some c, Some o0, Some o1 => Some (c, (o0, o1))
  | _, _, _ => None
  end.

Definition extract_from_openings (g : graph) (cs : commitments) p full w partial :
    chOption (chSum cycle binding_evidence) :=
  let candidate := relabel_cycle ((orientation p)^-1)%g w in
  if hamiltonian g candidate then Some (inl candidate)
  else
    match [pick e : Edge | (e \in cycle_edges w) && ~~ adjacent (relabel g (orientation p)) e] with
    | Some e => omap inr (conflicting_openings cs full partial e)
    | None => None
    end.

Definition valid_extraction g (result : chOption (chSum cycle binding_evidence)) :=
  match result with
  | Some (inl w) => hamiltonian g w
  | Some (inr evidence) => check_binding evidence
  | None => false
  end.

Theorem blum_special_soundness g cs p full w partial :
  verify g cs true (inl (p, full)) ->
  verify g cs false (inr (w, partial)) ->
  valid_extraction g (extract_from_openings g cs p full w partial).
Proof.
rewrite /verify /= => /forallP Hfull /allP Hpartial.
rewrite /extract_from_openings.
case Hcycle: (hamiltonian g (relabel_cycle ((orientation p)^-1)%g w)); first exact: Hcycle.
case: pickP => [e /andP [mem_e /negbTE missing] | all_edges].
- have check_full := Hfull e; rewrite missing in check_full.
  have check_partial := Hpartial e mem_e.
  rewrite /conflicting_openings /check_edge in check_full check_partial *.
  by case: (cs e) check_full check_partial => [c|] //;
    case: (full e) => [o0|] //; case: (partial e) => [o1|] //= -> ->.
- have : hamiltonian (relabel g (orientation p)) w.
    apply/allP => e mem_e.
    by move: (all_edges e); rewrite mem_e /=; case: (adjacent (relabel g (orientation p)) e).
  have <- : relabel_cycle (orientation p) (relabel_cycle ((orientation p)^-1)%g w) = w.
    by rewrite /relabel_cycle order_cycleK -mulgA mulVg mulg1 /order_cycle /orientation enum_valK.
  by rewrite hamiltonian_relabel Hcycle.
Qed.

Local Definition empty_table (A : choice_type) : Table A := emptym.

Fixpoint commit_matrix (g : graph) (reveal : pred Edge) (entries : seq Edge) :
    distr R (prod_choiceType commitments openings) :=
  if entries is e :: rest then
    dlet (fun co : prod_choiceType Commitment Opening =>
      dlet (fun tables : prod_choiceType commitments openings =>
        dunit (setm (fst tables) e (fst co),
          if reveal e then setm (snd tables) e (snd co) else snd tables))
        (commit_matrix g reveal rest))
      (commit (adjacent g e))
  else dunit (empty_table Commitment, empty_table Opening).

Local Definition permutation_sample : Op :=
  (cycle; duni (enum [pred w : Value cycle | true])).

Definition honest_commitments (g : graph) : raw_code
    (chProd cycle (chProd commitments openings)) :=
  p ← sample permutation_sample ;;
  co ← sample (chProd commitments openings; commit_matrix (relabel g (orientation p)) predT edges) ;;
  @ret (chProd cycle (chProd commitments openings)) (p, co).

Definition honest_response (p : cycle) (os : openings) (w : cycle) (b : bool) : response :=
  if b then inl (p, os)
  else
    let w' := relabel_cycle (orientation p) w in
    inr (w', filterm (fun e _ => e \in cycle_edges w') os).

Definition honest_round (g : graph) (w : cycle) : raw_code chBool :=
  '(p, (cs, os)) ← honest_commitments g ;;
  b ← sample (chBool; duni [:: false; true]) ;;
  ret (verify g cs b (honest_response p os w b)).

Definition correct_commitment :=
  forall b co, co \in dinsupp (commit b) -> check b (fst co) (snd co).

Definition lossless_commitment := forall b, dweight (commit b) = 1.

Local Lemma matrix_weight g reveal entries :
  lossless_commitment -> dweight (commit_matrix g reveal entries) = 1.
Proof.
move=> lossless; elim: entries => [|e rest IH] /=; first exact: pr_dunit.
rewrite pr_dlet -(lossless (adjacent g e)) pr_exp.
apply: eq_exp => co _.
rewrite pr_dlet -IH pr_exp.
by apply: eq_exp => tables _; rewrite pr_dunit.
Qed.

Local Lemma matrix_correct g reveal entries tables :
  correct_commitment ->
  tables \in dinsupp (commit_matrix g reveal entries) ->
  forall e, e \in entries -> reveal e ->
    check_edge (fst tables) (snd tables) (adjacent g e) e.
Proof.
move=> correct; elim: entries tables => [|a entries IH] tables //=.
move/dinsupp_dlet=> [[c o] Hco /dinsupp_dlet [rest Hrest]].
move/in_dunit=> -> e.
rewrite inE => /orP [/eqP ->|Hin] reveal_e.
- by rewrite /= reveal_e /check_edge !setmE eqxx; exact: (correct _ _ Hco).
- destruct (e == a)%B eqn:E.
  + move/eqP: E=> E; subst e.
    by rewrite /= reveal_e /check_edge !setmE eqxx; exact: (correct _ _ Hco).
  + move: (IH rest Hrest _ Hin reveal_e).
    by rewrite /check_edge /= setmE E; case: (reveal a); rewrite ?setmE ?E.
Qed.

Local Lemma honest_openings_verify g w p tables :
  correct_commitment -> hamiltonian g w ->
  tables \in dinsupp (commit_matrix (relabel g (orientation p)) predT edges) ->
  forall b, verify g (fst tables) b (honest_response p (snd tables) w b).
Proof.
move=> correct cycle_g Htables b.
have full e : check_edge (fst tables) (snd tables) (adjacent (relabel g (orientation p)) e) e.
  apply: (@matrix_correct _ _ _ _ correct Htables e) => //.
  by rewrite /edges mem_enum.
case: b; first by apply/forallP.
apply/allP => e mem_e.
have /allP cycle_relabeled : hamiltonian (relabel g (orientation p))
    (relabel_cycle (orientation p) w) by rewrite hamiltonian_relabel.
have H := full e; rewrite (cycle_relabeled _ mem_e) in H.
move: H; rewrite /check_edge filtermE.
by case: (snd tables e) => [o|] //=; rewrite mem_e.
Qed.

Local Lemma uniform_enum_weight (T : finType) (x : T) :
  dweight (duni (enum T) : distr R T) = 1.
Proof.
have nonempty : (0 < size (enum T))%N.
  have : x \in enum T by rewrite mem_enum.
  by case: (enum T).
rewrite pr_predT (psum_finseq (r := enum T)) ?enum_uniq //.
- rewrite (eq_big_seq (fun _ => (size (enum T))%:R^-1)).
  + rewrite big_const_seq count_predT iter_addr addr0.
    by rewrite -(mulr_natr ((size (enum T))%:R ^-1) (size (enum T))) mulrC divff // pnatr_eq0 -lt0n.
  + by move=> y hy; rewrite ger0_norm ?ge0_mu // duni1E undup_id ?enum_uniq // hy mul1r.
- move=> y; rewrite !inE duni1E.
  by case: (y \in enum T); rewrite // mul0r eqxx.
Qed.

Theorem blum_completeness g w h :
  correct_commitment -> lossless_commitment -> hamiltonian g w ->
  \P_[Pr_code (honest_round g w) h] (fun z => fst z) = 1.
Proof.
move=> correct lossless cycle_g.
rewrite /honest_round /honest_commitments Pr_code_sample pr_dlet.
have weight_perm : dweight permutation_sample.π2 = 1 :=
  uniform_enum_weight _ (order_cycle 1%g).
rewrite -[RHS]weight_perm pr_exp; apply: eq_exp => p _.
rewrite Pr_code_sample pr_dlet -(matrix_weight (relabel g (orientation p)) predT edges lossless)
  pr_exp.
apply: eq_exp => [[cs os]] Htables.
rewrite Pr_code_sample pr_dlet.
have weight_bit : dweight fair_challenge.π2 = 1.
  rewrite pr_exp fair_challenge_expectation /=.
  by change ((2 : R) / 2 = 1); rewrite divff ?pnatr_eq0.
rewrite -[RHS]weight_bit pr_exp; apply: eq_exp => b _.
by rewrite Pr_code_ret pr_dunit (@honest_openings_verify g w p (cs, os) correct cycle_g Htables).
Qed.

Fixpoint repeat_verification (round : raw_code chBool) (rounds : nat) : raw_code chBool :=
  match rounds with
  | O => ret true
  | S remaining =>
      accepted ← round ;;
      if accepted then repeat_verification round remaining else ret false
  end.

Theorem blum_iterated_completeness g w rounds h :
  correct_commitment -> lossless_commitment -> hamiltonian g w ->
  \P_[Pr_code (repeat_verification (honest_round g w) rounds) h] (fun z => fst z) = 1.
Proof.
move=> Hcommit lossless Hw; elim: rounds h => [h|n IH h].
- by rewrite Pr_code_ret pr_dunit.
- cbn [repeat_verification].
  rewrite Pr_code_bind pr_dlet -(blum_completeness g w h Hcommit lossless Hw) pr_exp.
  apply: eq_exp => [[b mem]] _; case: b.
  + exact: IH mem.
  + by rewrite Pr_code_ret pr_dunit.
Qed.

Definition prover_run_op := mkopsig 1 graph response.
Definition prover_interface : Interface := mkfmap [:: prover_run_op].
Definition verifier_challenge_op := @challenge_signature commitments 2.
Definition prover_imports := @challenge_interface commitments 2.
Notation prover := (package prover_imports prover_interface).

Local Definition prover_code (P : prover) g := resolve P prover_run_op g.

Local Lemma prover_code_valid (P : prover) g :
  ValidCode (locs P) prover_imports (prover_code P g).
Proof.
apply: (@valid_resolve _ _ _ _ _ _ (pack_valid P)).
exact: fhas_set.
Qed.

(** The prover runs once, asks the honest verifier for one bit, and returns
    an opening. An early return, a second challenge call, or an abort loses. *)
Definition acceptance_game (P : prover) g : raw_code chBool :=
  '(cs, (b, opening)) ← code_link
    (@challenge_transcript commitments response (prover_code P g))
    (@fair_challenge_oracle commitments 2) ;;
  ret (verify g cs b opening).

Local Notation reply := (chProd chBool response).
Local Notation extracted := (chOption (chSum cycle binding_evidence)).

Local Definition extract_pair g cs (first second : reply) : extracted :=
  let '(b1, r1) := first in
  let '(b2, r2) := second in
  if [&& b1 != b2, verify g cs b1 r1 & verify g cs b2 r2] then
    match r1, r2 with
    | inl (p, full), inr (w, partial)
    | inr (w, partial), inl (p, full) => extract_from_openings g cs p full w partial
    | _, _ => None
    end
  else None.

Definition extract (P : prover) g : raw_code extracted :=
  '((cs, _), (first, second)) ←
    @fork_challenge commitments response 2 0 (prover_code P g) empty_heap ;;
  ret (extract_pair g cs first second).

Lemma blum_extract_valid (P : prover) g :
  ValidCode (heap_locations 0) [interface] (extract P g).
Proof.
unfold extract.
eapply valid_bind.
- eapply fork_challenge_valid.
  exact: prover_code_valid.
- by case=> [[cs trace] [first second]]; apply: valid_ret.
Qed.

Local Lemma extract_pair_valid g cs (first second : reply) :
  valid_extraction g (extract_pair g cs first second) =
  [&& verify g cs (fst first) (snd first), verify g cs (fst second) (snd second) &
      fst first != fst second].
Proof.
case: first second => [b r] [b' r'] /=.
rewrite /extract_pair.
case H: [&& b != b', verify g cs b r & verify g cs b' r']; last first.
  apply/esym/negbTE/negP => /and3P [H1 H2 Hdifferent].
  by move: H; rewrite H1 H2 Hdifferent.
move/and3P: H => [different H1 H2].
rewrite H1 H2 different /=.
case: b b' different H1 H2 => [|] [|] // _.
- case: r r' => [[p full]| [w partial]] [[p' full']| [w' partial']] //.
  exact: blum_special_soundness.
- case: r r' => [[p full]| [w partial]] [[p' full']| [w' partial']] //.
  by move=> Hcycle Hfull; exact: blum_special_soundness Hfull Hcycle.
Qed.

Definition success_probability (game : raw_code chBool) :=
  \P_[Pr_code game empty_heap] (fun z => fst z).

Definition witness_probability (P : prover) g :=
  \P_[Pr_code (extract P g) empty_heap]
    (fun z => if fst z is Some (inl w) then hamiltonian g w else false).

Definition binding_attack (P : prover) g : raw_code (chOption binding_evidence) :=
  result ← extract P g ;;
  ret (if result is Some (inr evidence) then Some evidence else None).

Lemma blum_binding_attack_valid (P : prover) g :
  ValidCode (heap_locations 0) [interface] (binding_attack P g).
Proof.
unfold binding_attack; eapply valid_bind.
- exact: blum_extract_valid.
- by move=> result; apply: valid_ret.
Qed.

Definition binding_game (attack : raw_code (chOption binding_evidence)) : raw_code chBool :=
  result ← attack ;;
  ret (if result is Some evidence then check_binding evidence else false).

Local Notation checkpoint :=
  (prod_choiceType (prod_choiceType commitments packed_trace_t) (Value heap_type)).
Local Notation trial_result := (prod_choiceType (Value reply) (Value heap_type)).
Local Definition checkpoints P g :=
  Pr_code (@challenge_checkpoint commitments response 2 (prover_code P g)) empty_heap.
Local Definition trials P g (point : checkpoint) :=
  Pr_code (@challenge_trial response (prover_code P g) (snd (fst point))) (snd point).
Local Definition trial_bit (z : trial_result) := fst (fst z).
Local Definition trial_accepts g (point : checkpoint) (z : trial_result) :=
  verify g (fst (fst point)) (trial_bit z) (snd (fst z)).

Local Lemma acceptanceE P g :
  success_probability (acceptance_game P g) =
  \E_[checkpoints P g] (fun point => \P_[trials P g point] (trial_accepts g point)).
Proof.
rewrite /acceptance_game /success_probability Pr_code_bind
  (@one_challenge_is_linked commitments response 2 _ _ (prover_code_valid P g))
  -(@one_challenge_factor commitments response 2 _ _ _ (prover_code_valid P g))
  Pr_code_bind dlet_dlet_ext pr_dlet.
apply: eq_exp => point _.
rewrite Pr_code_bind dlet_dlet_ext pr_dlet [RHS]pr_exp.
by apply: eq_exp => [[[b opening] mem]] _; rewrite Pr_code_ret dlet_unit_ext Pr_code_ret pr_dunit.
Qed.

Local Lemma extractionE P g :
  \P_[Pr_code (extract P g) empty_heap] (fun z => valid_extraction g (fst z)) =
  \E_[checkpoints P g] (fun point =>
    \E_[trials P g point] (fun first =>
      \P_[trials P g point] (fun second =>
        [&& trial_accepts g point first, trial_accepts g point second &
            trial_bit first != trial_bit second]))).
Proof.
rewrite /extract Pr_code_bind fork_challenge_joint
  (dlet_dlet_ext (t := checkpoints P g)) pr_dlet.
apply: eq_exp => [[[cs trace] h]] _.
rewrite (dlet_dlet_ext (t := trials P g ((cs, trace), h))) pr_dlet.
apply: eq_exp => first _.
rewrite (dlet_dlet_ext (t := trials P g ((cs, trace), h))) pr_dlet [RHS]pr_exp.
apply: eq_exp => second _.
by rewrite dlet_unit_ext Pr_code_ret pr_dunit extract_pair_valid.
Qed.

Local Lemma extraction_cases P g :
  \P_[Pr_code (extract P g) empty_heap] (fun z => valid_extraction g (fst z)) =
  witness_probability P g + success_probability (binding_game (binding_attack P g)).
Proof.
pose mu := Pr_code (extract P g) empty_heap.
pose witness_test (z : (extracted * heap)%type) :=
  if fst z is Some (inl w) then hamiltonian g w else false.
pose binding_test (z : (extracted * heap)%type) :=
  if fst z is Some (inr evidence) then check_binding evidence else false.
have Hbinding :
    success_probability (binding_game (binding_attack P g)) = \P_[mu] binding_test.
  rewrite /success_probability /binding_game (Pr_code_bind (c := binding_attack P g)).
  rewrite /binding_attack (Pr_code_bind (c := extract P g))
    (dlet_dlet_ext (t := mu)) pr_dlet [RHS]pr_exp.
  apply: eq_exp => z _.
  by case: z => [[[w|b]|] mem]; rewrite Pr_code_ret dlet_unit_ext Pr_code_ret pr_dunit.
rewrite /witness_probability -/mu -/witness_test Hbinding (prID _ witness_test).
congr (_ + _).
all: apply: eq_pr => z.
all: by case: z => [[[w|b]|] mem];
  rewrite !inE /witness_test /binding_test /= ?andbF ?andbT ?andbb ?andbN.
Qed.

Theorem blum_proof_of_knowledge P g :
  let epsilon := success_probability (acceptance_game P g) in
  epsilon ^+ 2 - epsilon / 2 - success_probability (binding_game (binding_attack P g))
    <= witness_probability P g.
Proof.
rewrite /= lerBlDr -extraction_cases extractionE acceptanceE [(_ / 2)]mulrC.
apply: (@distinct_challenge_bound R checkpoint trial_result _ (checkpoints P g)
  (trials P g) (trial_accepts g) trial_bit).
- by rewrite invr_ge0 ler0n.
- move=> state b.
  have H := @challenge_trial_mass response (prover_code P g)
    (snd (fst state)) (snd state) b.
  by rewrite mul1r in H.
Qed.

Theorem blum_soundness P g :
  (forall w, ~~ hamiltonian g w) ->
  let epsilon := success_probability (acceptance_game P g) in
  epsilon ^+ 2 - epsilon / 2 <= success_probability (binding_game (binding_attack P g)).
Proof.
move=> false_graph /=.
have zero : witness_probability P g = 0.
  rewrite /witness_probability; apply: pr_pred0_eq.
  by case=> [[[w|b]|] mem] //; exact: negbTE (false_graph w).
by move: (blum_proof_of_knowledge P g); rewrite /= zero lerBlDr add0r.
Qed.

Theorem blum_soundness_bound P g :
  (forall w, ~~ hamiltonian g w) ->
  success_probability (acceptance_game P g) <=
    Num.sqrt (success_probability (binding_game (binding_attack P g))) + 1 / 2.
Proof.
move=> false_graph.
pose p := success_probability (acceptance_game P g).
pose beta := success_probability (binding_game (binding_attack P g)).
have H : p ^+ 2 - p / 2 <= beta := blum_soundness P g false_graph.
fold p beta.
have half0 : 0 <= (1 / 2 : R) by rewrite divr_ge0 ?ler0n.
case half: (p <= 1 / 2).
- apply: le_trans half _.
  by rewrite addrC lerDl sqrtr_ge0.
have gap0 : 0 <= p - 1 / 2.
  by rewrite subr_ge0 ltW // ltNge half.
have squares : (p - 1 / 2) ^+ 2 <= beta.
  rewrite expr2.
  apply: (@le_trans _ _ (p * (p - 1 / 2))).
  - have gap_le : p - 1 / 2 <= p by lra.
    exact: (ler_wpM2r gap0 gap_le).
  - by rewrite mulrBr -expr2 mulrA mulr1.
have root := ler_wsqrtr squares.
rewrite sqrtr_sqr ger0_norm // in root.
by rewrite -lerBlDr.
Qed.

(** The commitment assumption concerns only the commitment strings.
    The hiding proof below preserves the plaintexts and randomness law
    for every edge whose opening is disclosed. *)
Definition statistical_hiding (epsilon : R) :=
  forall observe : Commitment -> R,
    (forall c, 0 <= observe c <= 1) ->
    `|\E_[commit false] (fun co => observe (fst co)) -
      \E_[commit true] (fun co => observe (fst co))| <= epsilon.

Local Notation table_pair := (prod_choiceType commitments openings).
Local Definition unit_interval {T : choiceType} (f : T -> R) :=
  forall z, 0 <= f z <= 1.

Local Lemma expectation_range (T : choiceType) (mu : distr R T) (f : T -> R) :
  unit_interval f -> 0 <= \E_[mu] f <= 1.
Proof.
move=> H.
have summable : \E?_[mu] f.
  apply: bounded_has_exp; exists 1 => z.
  by have /andP [lo hi] := H z; rewrite ger0_norm.
apply/andP; split.
- rewrite -(exp0 mu); apply: le_exp.
  + exact: has_expC.
  + exact: summable.
  + by move=> z; have /andP [] := H z.
- apply: exp_le_bd; first exact: ler01.
  move=> z; by have /andP [lo hi] := H z; rewrite ger0_norm.
Qed.

Local Lemma flip_probability (r : R) :
  0 <= r <= 1 -> \P_[dflip r] (fun b => b) = r.
Proof.
move=> range.
have <- : dflip r true = \P_[dflip r] (fun b => b).
  rewrite pr_pred1; by apply: eq_pr; case.
by rewrite dflip1E /mflip clamp_in01.
Qed.

Local Lemma expect_bind (T U : choiceType) (mu : distr R T) (next : T -> distr R U)
    (f : U -> R) :
  unit_interval f ->
  \E_[dlet next mu] f = \E_[mu] (fun z => \E_[next z] f).
Proof.
move=> f01.
have as_flip (nu : distr R U) :
    \P_[dlet (fun z => dflip (f z)) nu] (fun b => b) = \E_[nu] f.
  rewrite pr_dlet; by apply: eq_exp => z _; rewrite flip_probability.
rewrite -as_flip dlet_dlet_ext pr_dlet.
by apply: eq_exp => z _; rewrite as_flip.
Qed.

Local Definition insert_commitment (reveal : pred Edge) e
    (co : prod_choiceType Commitment Opening) (tables : table_pair) : table_pair :=
  (setm (fst tables) e (fst co),
   if reveal e then setm (snd tables) e (snd co) else snd tables).

Local Lemma matrix_expectation g reveal e entries (f : table_pair -> R) :
  unit_interval f ->
  \E_[commit_matrix g reveal (e :: entries)] f =
  \E_[commit (adjacent g e)] (fun co =>
    \E_[commit_matrix g reveal entries] (fun tables => f (insert_commitment reveal e co tables))).
Proof.
move=> f01; rewrite /= expect_bind //.
apply: eq_exp => co _; rewrite expect_bind //.
by apply: eq_exp => tables _; rewrite exp_dunit.
Qed.

Local Lemma matrix_hiding epsilon g g' (reveal : pred Edge) (entries : seq Edge) (f : table_pair -> R) :
  0 <= epsilon -> statistical_hiding epsilon -> unit_interval f ->
  (forall e, e \in entries -> reveal e -> adjacent g e = adjacent g' e) ->
  `|\E_[commit_matrix g reveal entries] f - \E_[commit_matrix g' reveal entries] f|
  <= (size entries)%:R * epsilon.
Proof.
move=> epsilon0 hiding; elim: entries f => [|e entries IH] f f01 same.
- by rewrite /= subrr normr0 mul0r.
rewrite !matrix_expectation //.
pose F g co :=
  \E_[commit_matrix g reveal entries] (fun tables => f (insert_commitment reveal e co tables)).
fold (F g) (F g').
have F01 q : unit_interval (F q).
  by move=> co; apply: expectation_range => tables; apply: f01.
have rest_close :
  `|\E_[commit (adjacent g e)] (F g) - \E_[commit (adjacent g e)] (F g')|
  <= (size entries)%:R * epsilon.
  apply: expectation_distance; [by rewrite mulr_ge0 ?ler0n | exact: F01 | exact: F01 |].
  move=> co _; apply: IH; first by move=> tables; apply: f01.
  by move=> i Hi select; apply: same select; rewrite inE Hi orbT.
have head_close :
  `|\E_[commit (adjacent g e)] (F g') - \E_[commit (adjacent g' e)] (F g')| <= epsilon.
  case Hreveal: (reveal e).
  - by rewrite (same e) ?inE ?eqxx // subrr normr0.
  - pose observe c :=
      \E_[commit_matrix g' reveal entries]
        (fun tables => f (setm (fst tables) e c, snd tables)).
    have observe01 : unit_interval observe.
      by move=> c; apply: expectation_range => tables; apply: f01.
    have -> : F g' = (fun co => observe (fst co)).
      apply: boolp.funext => co; by rewrite /F /observe /insert_commitment Hreveal.
    case: (adjacent g e); case: (adjacent g' e); rewrite ?subrr ?normr0 //.
    + by rewrite -normrN opprB; apply: hiding.
    + exact: hiding observe observe01.
pose middle := \E_[commit (adjacent g e)] (F g').
rewrite -(subrKA middle (\E_[commit (adjacent g e)] (F g))
  (- \E_[commit (adjacent g' e)] (F g'))).
apply: (le_trans (ler_normD _ _)).
rewrite /= -(addn1 (size entries)) natrD mulrDl mul1r.
exact: lerD rest_close head_close.
Qed.

Local Definition mask_openings (reveal : pred Edge) (tables : table_pair) : table_pair :=
  (fst tables, filterm (fun e _ => reveal e) (snd tables)).

Local Lemma mask_insert reveal e co tables :
  mask_openings reveal (insert_commitment predT e co tables) =
  insert_commitment reveal e co (mask_openings reveal tables).
Proof.
rewrite /mask_openings /insert_commitment /= filterm_set.
case H: (reveal e); first by [].
congr (_, _); apply/eq_fmap => i.
rewrite remmE filtermE; case: eqP => [->|//].
by rewrite H; case: (snd tables e).
Qed.

Local Lemma commit_matrix_mask g reveal entries :
  dmargin (mask_openings reveal) (commit_matrix g predT entries) = commit_matrix g reveal entries.
Proof.
rewrite /dmargin; elim: entries => [|e entries IH] /=.
- by rewrite dlet_unit_ext /mask_openings /= filterm0.
- rewrite dlet_dlet_ext; apply: eq_dlet => co.
  rewrite dlet_dlet_ext -IH dlet_dlet_ext.
  by apply: eq_dlet => tables; rewrite !dlet_unit_ext mask_insert.
Qed.

Section ZeroKnowledge.

Context {Summary : choice_type}.

Definition challenge_op := mkopsig 1 (chProd graph commitments) chBool.
Definition summarize_op := mkopsig 2 (chProd graph response) Summary.
Definition verifier_interface : Interface := mkfmap [:: challenge_op; summarize_op].
Notation verifier := (package [interface] verifier_interface).

Local Definition choose_challenge (V : verifier) g cs := resolve V challenge_op (g, cs).
Local Definition summarize (V : verifier) g r := resolve V summarize_op (g, r).

Definition verifier_lossless (V : verifier) :=
  (forall g cs h, dweight (Pr_code (choose_challenge V g cs) h) = 1) /\
  (forall g r h, dweight (Pr_code (summarize V g r) h) = 1).

Definition real_round (V : verifier) g w : raw_code Summary :=
  '(p, (cs, os)) ← honest_commitments g ;;
  b ← choose_challenge V g cs ;;
  summarize V g (honest_response p os w b).

Local Notation result := (chProd chBool Summary).
Local Notation view := (prod_choiceType Summary (Value heap_type)).
Local Notation attempt_view := (prod_choiceType result (Value heap_type)).

Local Definition try_opening (V : verifier) g (msg : commitments) (r : response)
    (guess : bool) (fallback : Summary) : raw_code result :=
  b ← choose_challenge V g msg ;;
  if (b == guess)%B then
    summary ← summarize V g r ;;
    ret (true, summary)
  else ret (false, fallback).

Local Definition cycle_opening (V : verifier) g source (w : cycle) fallback : raw_code result :=
  '(cs, os) ← sample (chProd commitments openings;
                      commit_matrix source (mem (cycle_edges w)) edges) ;;
  try_opening V g cs (inr (w, os)) false fallback.

Local Definition graph_opening (V : verifier) g (p : cycle) fallback : raw_code result :=
  '(cs, os) ← sample (chProd commitments openings;
                      commit_matrix (relabel g (orientation p)) predT edges) ;;
  try_opening V g cs (inl (p, os)) true fallback.

(** The simulator guesses which opening the verifier will request. A graph
    opening uses the real graph. A cycle opening uses a complete graph and
    a uniformly relabeled vertex order. *)
Definition simulate_attempt (V : verifier) g fallback : raw_code result :=
  guess ← sample fair_challenge ;;
  p ← sample permutation_sample ;;
  if guess then graph_opening V g p fallback
  else cycle_opening V g complete_graph p fallback.

Local Definition honest_attempt (V : verifier) g w fallback : raw_code result :=
  guess ← sample fair_challenge ;;
  p ← sample permutation_sample ;;
  if guess then graph_opening V g p fallback
  else cycle_opening V g (relabel g (orientation p)) (relabel_cycle (orientation p) w) fallback.

Local Definition private_cell := 0%N.
Local Definition verifier_memory h := set_heap empty_heap (heap_location private_cell) h.

Local Definition private_attempt (V : verifier) g fallback :=
  restore_on_failure private_cell (run_with_heap private_cell (simulate_attempt V g fallback)).

Definition simulate_round (V : verifier) g attempts (fallback : Summary) : raw_code Summary :=
  result ← retry (private_attempt V g fallback) attempts fallback ;;
  ret (snd result).

Local Definition accepts (observation : view -> distr R (Value chBool)) (z : view) :=
  \P_[observation z] (fun b => b).

Local Definition on_hit (observer : view -> R) (z : attempt_view) : R :=
  if fst (fst z) then observer (snd (fst z), snd z) else 0.

Local Lemma unit_bind (T U : choiceType) (mu : distr R T) (next : T -> distr R U) :
  (forall x, dweight (next x) = 1) -> dweight (dlet next mu) = dweight mu.
Proof.
move=> H; rewrite pr_dlet -[RHS]mulr1 -exp_cst.
by apply: eq_exp => x _.
Qed.

Local Lemma round_weight V g w h :
  lossless_commitment -> verifier_lossless V -> dweight (Pr_code (real_round V g w) h) = 1.
Proof.
move=> lossless [lossless_challenge lossless_summary].
rewrite /real_round /honest_commitments Pr_code_sample unit_bind; last first.
  move=> p; rewrite Pr_code_sample unit_bind; last first.
    case=> cs os; by rewrite Pr_code_bind unit_bind; [apply: lossless_challenge | case=> b h'; apply: lossless_summary].
  exact: matrix_weight lossless.
exact: uniform_enum_weight _ (order_cycle 1%g).
Qed.

Local Lemma try_weight V g cs r b fallback h :
  verifier_lossless V -> dweight (Pr_code (try_opening V g cs r b fallback) h) = 1.
Proof.
move=> [lossless_challenge lossless_summary].
rewrite /try_opening Pr_code_bind unit_bind; first exact: lossless_challenge.
case=> actual mem /=; case: (actual == b)%B; last by rewrite Pr_code_ret pr_dunit.
by rewrite Pr_code_bind unit_bind; [apply: lossless_summary | case=> summary mem'; rewrite Pr_code_ret pr_dunit].
Qed.

Local Lemma attempt_weight V g fallback h :
  lossless_commitment -> verifier_lossless V ->
  dweight (Pr_code (simulate_attempt V g fallback) h) = 1.
Proof.
move=> lossless Hverifier.
have after_guess (guess : bool) :
    dweight (Pr_code (p ← sample permutation_sample ;;
      if guess then graph_opening V g p fallback
      else cycle_opening V g complete_graph p fallback) h) = 1.
  rewrite Pr_code_sample unit_bind; first exact: uniform_enum_weight _ (order_cycle 1%g).
  move=> p; case: guess.
  - rewrite /graph_opening Pr_code_sample unit_bind; first exact: matrix_weight lossless.
    by case=> cs os; exact: try_weight Hverifier.
  - rewrite /cycle_opening Pr_code_sample unit_bind; first exact: matrix_weight lossless.
    by case=> cs os; exact: try_weight Hverifier.
rewrite /simulate_attempt Pr_code_sample unit_bind // pr_exp fair_challenge_expectation /=.
by change ((2 : R) / 2 = 1); rewrite divff ?pnatr_eq0.
Qed.

Local Lemma permutation_shift (w : cycle) (f : cycle -> R) :
  unit_interval f ->
  \E_[permutation_sample.π2] (fun p => f (relabel_cycle (orientation p) w)) =
  \E_[permutation_sample.π2] f.
Proof.
move=> f01.
pose translate p := relabel_cycle (orientation p) w.
pose inverse p := order_cycle ((orientation w)^-1 * orientation p)%g.
have inverseK : cancel inverse translate.
  by move=> p; rewrite /translate /inverse /relabel_cycle order_cycleK mulgA mulgV mul1g /order_cycle /orientation enum_valK.
have translateK : cancel translate inverse.
  by move=> p; rewrite /translate /inverse /relabel_cycle order_cycleK mulgA mulVg mul1g /order_cycle /orientation enum_valK.
have margin : dmargin translate permutation_sample.π2 = permutation_sample.π2.
  apply: distr_ext => y.
  rewrite dmargin_psumE (psum_finseq (r := [:: inverse y])) ?big_seq1 //.
  - rewrite inverseK eqxx mul1r /permutation_sample /= !duni1E !mem_enum !inE !mul1r.
    by rewrite ger0_norm ?invr_ge0 ?ler0n.
  - move=> p; rewrite !inE mulf_eq0 pnatr_eq0 eqb0 negb_or negbK.
    move/andP=> [/eqP Hp _].
    by rewrite -Hp translateK eqxx.
rewrite -{2}margin /dmargin expect_bind //.
by apply: eq_exp => p _; rewrite exp_dunit.
Qed.

Local Lemma honest_cycle_openings g w p e :
  hamiltonian g w -> e \in cycle_edges (relabel_cycle (orientation p) w) ->
  adjacent (relabel g (orientation p)) e = adjacent complete_graph e.
Proof.
move=> valid mem_e.
have /allP Hw : hamiltonian (relabel g (orientation p)) (relabel_cycle (orientation p) w).
  by rewrite hamiltonian_relabel.
by rewrite (Hw _ mem_e) /adjacent /complete_graph mkfmapfE all_edges.
Qed.

(** The commitment-hiding cost of one attempt, with one term per matrix entry. *)
Definition hiding_error epsilon : R := (size edges)%:R * epsilon.

Local Lemma attempts_close V g w fallback h epsilon (f : attempt_view -> R) :
  0 <= epsilon -> statistical_hiding epsilon -> hamiltonian g w -> unit_interval f ->
  `|\E_[Pr_code (honest_attempt V g w fallback) h] f -
    \E_[Pr_code (simulate_attempt V g fallback) h] f| <= hiding_error epsilon.
Proof.
move=> epsilon0 hiding valid f01.
rewrite /honest_attempt /simulate_attempt !Pr_code_sample !expect_bind // !fair_challenge_expectation /=.
rewrite !Pr_code_sample !expect_bind //.
set honest := \E_[permutation_sample.π2] _.
set simulated := \E_[permutation_sample.π2] (fun p => \E_[Pr_code (cycle_opening V g complete_graph p fallback) h] f).
have near : `|honest - simulated| <= hiding_error epsilon.
  rewrite /honest /simulated -[X in `|_ - X| <= _](permutation_shift w); last first.
    by move=> p; apply: expectation_range.
  apply: expectation_distance.
  - by rewrite /hiding_error mulr_ge0 ?ler0n.
  - by move=> p; apply: expectation_range.
  - by move=> p; apply: expectation_range.
  move=> p _.
  pose wp := relabel_cycle (orientation p) w.
  pose F (co : table_pair) :=
    \E_[Pr_code (try_opening V g (fst co) (inr (wp, snd co)) false fallback) h] f.
  have cycleE source :
      \E_[Pr_code (cycle_opening V g source wp fallback) h] f =
      \E_[commit_matrix source (mem (cycle_edges wp)) edges] F.
    rewrite /cycle_opening Pr_code_sample expect_bind //.
    by apply: eq_exp => [[cs os]] _.
  rewrite (cycleE (relabel g (orientation p))) (cycleE complete_graph).
  refine (@matrix_hiding epsilon (relabel g (orientation p)) complete_graph
    (mem (cycle_edges wp)) edges F epsilon0 hiding _ _).
  - by move=> tables; apply: expectation_range.
  - by move=> e _; apply: honest_cycle_openings.
rewrite -mulrBl.
have -> : honest + \E_[permutation_sample.π2] (fun p => \E_[Pr_code (graph_opening V g p fallback) h] f)
    - (simulated + \E_[permutation_sample.π2] (fun p => \E_[Pr_code (graph_opening V g p fallback) h] f))
  = honest - simulated by lra.
rewrite normrM.
have half_bound : 0 <= (2 : R)^-1 <= 1 by rewrite invr_ge0 ler0n invf_le1 ?ler1n.
have norm_half : `|(2 : R)^-1| <= 1 by have /andP [lo hi] := half_bound; rewrite ger0_norm.
apply: le_trans near.
by rewrite -{2}(mulr1 `|honest - simulated|); apply: ler_wpM2l; [apply: normr_ge0 | exact: norm_half].
Qed.

Local Lemma averaging_challenge (T : choiceType) (mu : distr R T) (f : bool -> T -> R) :
  (forall b, unit_interval (f b)) ->
  \E_[fair_challenge.π2] (fun b => \E_[mu] (f b)) =
  \E_[mu] (fun x => \E_[fair_challenge.π2] (fun b => f b x)).
Proof.
move=> f01; rewrite fair_challenge_expectation.
have bounded b : \E?_[mu] (f b).
  apply: bounded_has_exp; exists 1 => x.
  by have /andP [lo hi] := f01 b x; rewrite ger0_norm.
have nonnegative b x : 0 <= f b x by have /andP [] := f01 b x.
rewrite -(expect_add_pos mu _ _ (nonnegative false) (nonnegative true) (bounded false) (bounded true)).
rewrite [LHS]mulrC -[LHS]expZ.
by apply: eq_exp => x _; rewrite fair_challenge_expectation /= mulrC.
Qed.

Local Lemma on_hit_range (observer : view -> R) :
  unit_interval observer -> unit_interval (on_hit observer).
Proof.
move=> range [[b summary] mem].
case: b; first exact: (range (summary, mem)).
by rewrite /= lexx ler01.
Qed.

Local Lemma try_opening_observation V g msg r guess fallback h observer :
  unit_interval observer ->
  \E_[Pr_code (try_opening V g msg r guess fallback) h] (on_hit observer) =
  \E_[Pr_code (choose_challenge V g msg) h] (fun z =>
    if (fst z == guess)%B then \E_[Pr_code (summarize V g r) (snd z)] observer else 0).
Proof.
move=> range.
have hit01 : unit_interval (on_hit observer) by apply: on_hit_range.
rewrite /try_opening Pr_code_bind expect_bind //.
apply: eq_exp => [[b mem]] _; cbn [fst snd].
case: (b == guess)%B; last by rewrite Pr_code_ret exp_dunit.
rewrite Pr_code_bind expect_bind //.
by apply: eq_exp => [[summary mem']] _; rewrite Pr_code_ret exp_dunit.
Qed.

Local Lemma expect_half (T : choiceType) (mu : distr R T) (f : T -> R) :
  (\E_[mu] f) / 2 = \E_[mu] (fun z => (f z) / 2).
Proof.
rewrite [LHS]mulrC -[LHS]expZ.
by apply: eq_exp => z _; rewrite /= mulrC.
Qed.

Local Lemma honest_hit V g w fallback h observer :
  unit_interval observer ->
  \E_[Pr_code (honest_attempt V g w fallback) h] (on_hit observer) =
  (\E_[Pr_code (real_round V g w) h] observer) / 2.
Proof.
move=> range.
have hit01 : unit_interval (on_hit observer) by apply: on_hit_range.
pose round p (co : table_pair) b :=
  \E_[Pr_code (choose_challenge V g (fst co)) h] (fun z =>
    if (fst z == b)%B
    then \E_[Pr_code (summarize V g (honest_response p (snd co) w b)) (snd z)] observer else 0).
have round01 p co b : 0 <= round p co b <= 1.
  apply: expectation_range => [[actual mem]].
  by case: (actual == b)%B; rewrite /= ?lexx ?ler01 //; apply: expectation_range.
have opened b :
  \E_[Pr_code (p ← sample permutation_sample ;;
             if b then graph_opening V g p fallback else
             cycle_opening V g (relabel g (orientation p)) (relabel_cycle (orientation p) w) fallback) h]
       (on_hit observer) =
  \E_[permutation_sample.π2] (fun p =>
    \E_[commit_matrix (relabel g (orientation p)) predT edges] (fun co => round p co b)).
  rewrite Pr_code_sample expect_bind //.
  apply: eq_exp => p _.
  case: b.
  - rewrite /graph_opening Pr_code_sample expect_bind //.
    by apply: eq_exp => [[cs os]] _; rewrite try_opening_observation.
  - rewrite /cycle_opening Pr_code_sample expect_bind //.
    rewrite -commit_matrix_mask /dmargin expect_bind; last first.
      by move=> co; apply: expectation_range; exact: hit01.
    apply: eq_exp => [[cs os]] _.
    rewrite exp_dunit /mask_openings /= try_opening_observation //.
rewrite /honest_attempt Pr_code_sample expect_bind //.
transitivity (\E_[fair_challenge.π2] (fun b =>
  \E_[permutation_sample.π2] (fun p =>
  \E_[commit_matrix (relabel g (orientation p)) predT edges] (fun co => round p co b)))).
  by apply: eq_exp => b _; apply: opened.
rewrite averaging_challenge; last by move=> b p; apply: expectation_range.
rewrite /real_round /honest_commitments !Pr_code_sample !expect_bind // expect_half.
apply: eq_exp => p _.
rewrite averaging_challenge; last by move=> b co; apply: round01.
rewrite Pr_code_sample expect_bind // expect_half; apply: eq_exp => [[cs os]] _.
rewrite /round averaging_challenge; last first.
  by move=> b [actual mem]; case: (actual == b)%B; rewrite /= ?lexx ?ler01 //; apply: expectation_range.
rewrite Pr_code_bind expect_bind // expect_half; apply: eq_exp => [[actual mem]] _.
by rewrite fair_challenge_expectation /=; case: actual; rewrite /= ?addr0 ?add0r.
Qed.

Local Lemma private_attempt_observations V g fallback h (f : attempt_view -> R) :
  unit_interval f ->
  \E_[Pr_code (private_attempt V g fallback) (verifier_memory h)] f =
  \E_[Pr_code (simulate_attempt V g fallback) h]
    (fun z => f (fst z, verifier_memory (if fst (fst z) then snd z else h))).
Proof.
move=> range.
rewrite /private_attempt /verifier_memory restore_on_failure_spec run_with_heap_spec
  dlet_dlet_ext expect_bind //.
apply: eq_exp => [[[b summary] mem]] _.
rewrite dlet_unit_ext exp_dunit /= get_set_heap_eq.
by case: b; rewrite /= ?set_heap_contract.
Qed.

Local Lemma on_success_indicator (mu : distr R attempt_view) :
  \E_[mu] (on_hit (fun _ => 1)) = \P_[mu] (fun z => fst (fst z)).
Proof.
rewrite pr_exp; by apply: eq_exp => [[[b summary] mem]] _; case: b.
Qed.

Local Lemma private_attempt_normalized V g fallback h :
  lossless_commitment -> verifier_lossless V ->
  dweight (Pr_code (private_attempt V g fallback) (verifier_memory h)) = 1.
Proof.
move=> lossless ver.
rewrite pr_exp private_attempt_observations; last by move=> z; rewrite ler01 lexx.
by rewrite -pr_exp attempt_weight.
Qed.

Local Definition private_real V g w := run_with_heap private_cell (real_round V g w).

Local Lemma private_real_observation V g w h (observe : view -> R) :
  unit_interval observe ->
  \E_[Pr_code (private_real V g w) (verifier_memory h)] observe =
  \E_[Pr_code (real_round V g w) h] (fun z => observe (fst z, verifier_memory (snd z))).
Proof.
move=> range; rewrite /private_real /verifier_memory run_with_heap_spec expect_bind //.
by apply: eq_exp => z _; rewrite exp_dunit.
Qed.

Local Lemma hit_bound V g w fallback h epsilon observer :
  0 <= epsilon -> statistical_hiding epsilon -> hamiltonian g w -> unit_interval observer ->
  let attempt := Pr_code (private_attempt V g fallback) (verifier_memory h) in
  let real := \E_[Pr_code (private_real V g w) (verifier_memory h)] observer in
  `|\E_[attempt] (on_hit observer) - real / 2| <= hiding_error epsilon.
Proof.
move=> epsilon0 hiding valid range /=.
pose private_observer (z : view) := observer (fst z, verifier_memory (snd z)).
have private_range : unit_interval private_observer by move=> z; apply: range.
have hit01 : unit_interval (on_hit observer) := @on_hit_range observer range.
rewrite private_real_observation // private_attempt_observations //.
fold private_observer.
have -> : (fun z : attempt_view =>
       on_hit observer (fst z, verifier_memory (if fst (fst z) then snd z else h))) =
    on_hit private_observer.
  apply: boolp.funext => [[[b summary] mem]]; by case: b.
rewrite -(@honest_hit V g w fallback h private_observer private_range) -normrN opprB.
exact: (@attempts_close V g w fallback h epsilon (on_hit private_observer)
  epsilon0 hiding valid (@on_hit_range private_observer private_range)).
Qed.

Definition one_round_error epsilon attempts : R :=
  let error := hiding_error epsilon in
  (2 * error) / (1 / 2 - error) + (1 / 2 + error) ^+ attempts.

Local Lemma private_round_weight V g w h :
  lossless_commitment -> verifier_lossless V ->
  dweight (Pr_code (private_real V g w) (verifier_memory h)) = 1.
Proof.
move=> Hcommit Hverifier.
rewrite /private_real /verifier_memory run_with_heap_spec unit_bind ?round_weight //.
by move=> z; rewrite pr_dunit.
Qed.

Local Definition observe_probability (mu : distr R view)
    (observe : view -> distr R (Value chBool)) :=
  \P_[dlet observe mu] (fun b => b).

Local Lemma private_round_zk V g w h attempts fallback epsilon observe :
  lossless_commitment -> verifier_lossless V -> hamiltonian g w ->
  statistical_hiding epsilon -> 0 <= epsilon -> hiding_error epsilon < 1 / 2 ->
  `|observe_probability (Pr_code (simulate_round V g attempts fallback) (verifier_memory h)) observe
    - observe_probability (Pr_code (private_real V g w) (verifier_memory h)) observe|
  <= one_round_error epsilon attempts.
Proof.
move=> Hcommit HV Hw hiding epsilon0 Ehalf.
pose initial := verifier_memory h.
pose attempt := private_attempt V g fallback.
pose mu := Pr_code attempt initial.
pose observer := accepts observe.
pose real := observe_probability (Pr_code (private_real V g w) initial) observe.
pose delta := hiding_error epsilon.
pose p := \P_[mu] (fun z => fst (fst z)).
pose hit := \E_[mu] (on_hit observer).
pose p0 := 1 / 2 - delta.
pose conditional := hit / p.
have range : unit_interval observer by move=> z; rewrite /observer /accepts ge0_pr le1_pr.
have real01 : 0 <= real <= 1 by rewrite /real /observe_probability ge0_pr le1_pr.
have delta0 : 0 <= delta by rewrite /delta /hiding_error mulr_ge0 ?ler0n.
have p0_pos : 0 < p0 by rewrite /p0 subr_gt0.
have p_close : `|p - 1 / 2| <= delta.
  have ones : unit_interval (fun _ : view => 1) by move=> z; rewrite ler01 lexx.
  have H := @hit_bound V g w fallback h epsilon (fun _ => 1) epsilon0 hiding Hw ones.
  cbn zeta in H.
  by rewrite on_success_indicator exp_cst mulr1 (@private_round_weight V g w h Hcommit HV) in H.
have /ler_normlP [p_lower p_upper] := p_close.
have p0_le : p0 <= p by rewrite /p0; lra.
have p_pos : 0 < p := lt_le_trans p0_pos p0_le.
have mu_weight : dweight mu = 1 := @private_attempt_normalized V g fallback h Hcommit HV.
have miss : \P_[mu] (fun z => ~~ fst (fst z)) = 1 - p.
  by rewrite pr_predC mu_weight.
have hit_close : `|hit - real / 2| <= delta.
  rewrite /real /observe_probability pr_dlet.
  exact: (@hit_bound V g w fallback h epsilon observer epsilon0 hiding Hw range).
have hit01 : 0 <= hit <= p.
  have hit_range : unit_interval (on_hit observer) := @on_hit_range observer range.
  have /andP [lower _] := @expectation_range _ mu (on_hit observer) hit_range.
  apply/andP; split; first exact: lower.
  have hit_integrable : \E?_[mu] (on_hit observer).
    apply: bounded_has_exp; exists 1 => z.
    by have /andP [lo hi] := hit_range z; rewrite ger0_norm.
  have indicator_integrable : \E?_[mu] (fun z : attempt_view => (fst (fst z))%:R).
    apply: bounded_has_exp; exists 1 => [[[b summary] mem]].
    by case: b; rewrite /= ?normr0 ?normr1 ?ler01 ?lexx.
  rewrite /hit /p pr_exp.
  apply: (le_exp hit_integrable indicator_integrable).
  move=> z; case: z => [[b summary] mem].
  case: b.
  - by have /andP [_ upper] := range (summary, mem); exact: upper.
  - exact: le_refl.
have conditional01 : 0 <= conditional <= 1.
  have /andP [lo hi] := hit01.
  apply/andP; split.
  - exact: divr_ge0 lo (ltW p_pos).
  - by rewrite /conditional ler_pdivrMr // mul1r.
have error_conditional : `|conditional - real| <= (2 * delta) / p0.
  have factor : (conditional - real) * p = hit - real * p.
    by rewrite /conditional mulrBl divfK ?gt_eqF.
  have weighted : `|hit - real * p| <= 2 * delta.
    have -> : hit - real * p = (hit - real / 2) + real * (1 / 2 - p).
      by rewrite mulrBr mulrA; lra.
    apply: (le_trans (ler_normD _ _)).
    have reverse_close : `|(1 / 2 : R) - p| <= delta.
      by rewrite -normrN opprB.
    rewrite normrM.
    have /andP [r0 r1] := real01.
    rewrite ger0_norm //.
    have -> : (2 : R) * delta = delta + delta by lra.
    apply: lerD hit_close _.
    apply: (le_trans (ler_wpM2l r0 reverse_close)).
    by rewrite -{2}(mul1r delta); apply: ler_wpM2r.
  rewrite ler_pdivlMr //.
  apply: (le_trans (ler_wpM2l (normr_ge0 (conditional - real)) p0_le)).
  by rewrite -[X in _ * X <= _](ger0_norm (ltW p_pos)) -normrM factor.
have accepted : \P_[dlet (fun z : attempt_view =>
    if ~~ fst (fst z) then dunit false else observe (snd (fst z), snd z)) mu] (fun b => b)
    = (1 - \P_[mu] (fun z => ~~ fst (fst z))) * conditional.
  have cancel_p : p * conditional = hit by rewrite /conditional mulrC divfK ?gt_eqF.
  rewrite miss subKr cancel_p pr_dlet /hit.
  by apply: eq_exp => [[[b summary] mem]] _; case: b; rewrite /= ?pr_dunit.
pose tail := fun z : attempt_view => observe (snd (fst z), snd z).
have H := @retry_observation_approx Summary attempt initial tail conditional real
  ((2 * delta) / p0) (restore_private_on_failure private_cell _ empty_heap h)
  conditional01 error_conditional accepted attempts fallback.
fold mu in H; rewrite miss in H.
have actual : observe_probability (Pr_code (simulate_round V g attempts fallback) initial) observe =
    \P_[dlet tail (Pr_code (retry attempt attempts fallback) initial)] (fun b => b).
  rewrite /observe_probability /simulate_round Pr_code_bind dlet_dlet_ext.
  by congr (\P_[_] _); apply: eq_dlet => [[[b summary] mem]]; rewrite Pr_code_ret dlet_unit_ext.
rewrite actual -/real.
apply: le_trans H _.
rewrite /one_round_error -/delta -/p0.
apply: lerD; first exact: le_refl.
apply: lerXn2r.
- by rewrite nnegrE subr_ge0 /p le1_pr.
- by rewrite nnegrE addr_ge0 ?divr_ge0 ?ler0n.
- have half_sum : (1 / 2 : R) + 1 / 2 = 1.
    rewrite -mulrDl; change ((2 : R) / 2 = 1).
    by rewrite divff ?pnatr_eq0.
  rewrite /p0 in p0_le.
  lra.
Qed.

Definition real_game V g w (observe : Summary -> heap -> distr R (Value chBool)) :=
  observe_probability (Pr_code (private_real V g w) (verifier_memory empty_heap))
    (fun z => observe (fst z) (get_heap (snd z) (heap_location private_cell))).

Definition ideal_game V g attempts fallback (observe : Summary -> heap -> distr R (Value chBool)) :=
  observe_probability (Pr_code (simulate_round V g attempts fallback) (verifier_memory empty_heap))
    (fun z => observe (fst z) (get_heap (snd z) (heap_location private_cell))).

Theorem blum_statistical_zk V g w attempts fallback epsilon observe :
  lossless_commitment -> verifier_lossless V -> hamiltonian g w ->
  statistical_hiding epsilon -> 0 <= epsilon -> hiding_error epsilon < 1 / 2 ->
  `|ideal_game V g attempts fallback observe - real_game V g w observe|
  <= one_round_error epsilon attempts.
Proof. exact: private_round_zk. Qed.

Fixpoint repeat_rounds (round : raw_code Summary) (rounds : nat) (last : Summary) :
    raw_code Summary :=
  match rounds with
  | O => ret last
  | S remaining => summary ← round ;; repeat_rounds round remaining summary
  end.

Local Lemma real_memory_support V g w h (z : view) :
  z \in dinsupp (Pr_code (private_real V g w) (verifier_memory h)) ->
  exists h', snd z = verifier_memory h'.
Proof.
rewrite /private_real /verifier_memory run_with_heap_spec.
move/dinsupp_dlet=> [[summary h'] _ /in_dunit ->].
by exists h'.
Qed.

Local Lemma private_iterated_zk V g w h attempts rounds fallback last epsilon observe :
  lossless_commitment -> verifier_lossless V -> hamiltonian g w ->
  statistical_hiding epsilon -> 0 <= epsilon -> hiding_error epsilon < 1 / 2 ->
  let real := private_real V g w in
  let ideal := simulate_round V g attempts fallback in
  `|observe_probability (Pr_code (repeat_rounds ideal rounds last) (verifier_memory h)) observe -
    observe_probability (Pr_code (repeat_rounds real rounds last) (verifier_memory h)) observe|
  <= rounds%:R * one_round_error epsilon attempts.
Proof.
move=> Hcommit HV Hw hiding epsilon0 delta_lt; cbn zeta.
pose real := private_real V g w.
pose ideal := simulate_round V g attempts fallback.
pose error := one_round_error epsilon attempts.
have half0 : 0 <= (1 / 2 : R) by rewrite divr_ge0 ?ler0n.
have delta0 : 0 <= hiding_error epsilon by rewrite /hiding_error mulr_ge0 ?ler0n.
have error0 : 0 <= error.
  rewrite /error /one_round_error; apply: addr_ge0.
  - apply: divr_ge0.
    + by rewrite mulr_ge0 ?ler0n.
    + by rewrite subr_ge0 ltW.
  - exact: exprn_ge0 (addr_ge0 half0 delta0).
fold real ideal error; elim: rounds h last => [h last|n IH h last].
- by rewrite /= subrr normr0 mul0r.
- pose rest round (z : view) := dlet observe (Pr_code (repeat_rounds round n (fst z)) (snd z)).
  have layer (round next : raw_code Summary) :
      observe_probability (Pr_code (summary ← round ;; repeat_rounds next n summary)
        (verifier_memory h)) observe =
      observe_probability (Pr_code round (verifier_memory h)) (rest next).
    by rewrite /observe_probability Pr_code_bind dlet_dlet_ext.
  cbn [repeat_rounds]; rewrite (layer ideal ideal) (layer real real).
  pose middle := observe_probability (Pr_code real (verifier_memory h)) (rest ideal).
  have tail : `|middle - observe_probability (Pr_code real (verifier_memory h)) (rest real)|
      <= n%:R * error.
    rewrite /middle /observe_probability !pr_dlet.
    apply: expectation_distance; [by rewrite mulr_ge0 ?ler0n | | |].
    * by move=> z; rewrite ge0_pr le1_pr.
    * by move=> z; rewrite ge0_pr le1_pr.
    * move=> z /real_memory_support [h' Heq].
      rewrite /rest Heq.
      exact: IH.
  have first : `|observe_probability (Pr_code ideal (verifier_memory h)) (rest ideal) - middle|
      <= error.
    exact: (@private_round_zk V g w h attempts fallback epsilon (rest ideal) Hcommit HV Hw hiding epsilon0 delta_lt).
  rewrite -(subrKA middle (observe_probability (Pr_code ideal (verifier_memory h)) (rest ideal))
    (- observe_probability (Pr_code real (verifier_memory h)) (rest real))).
  apply: (le_trans (ler_normD _ _)).
  rewrite -(addn1 n) natrD mulrDl (mul1r error) (addrC (n%:R * error) error).
  exact: lerD first tail.
Qed.

Definition real_repeated_game V g w rounds fallback
    (observe : Summary -> heap -> distr R (Value chBool)) :=
  observe_probability (Pr_code (repeat_rounds (private_real V g w) rounds fallback)
    (verifier_memory empty_heap))
    (fun z => observe (fst z) (get_heap (snd z) (heap_location private_cell))).

Definition ideal_repeated_game V g attempts rounds fallback
    (observe : Summary -> heap -> distr R (Value chBool)) :=
  observe_probability (Pr_code (repeat_rounds (simulate_round V g attempts fallback) rounds fallback)
    (verifier_memory empty_heap))
    (fun z => observe (fst z) (get_heap (snd z) (heap_location private_cell))).

Theorem blum_iterated_zk V g w attempts rounds fallback epsilon observe :
  lossless_commitment -> verifier_lossless V -> hamiltonian g w ->
  statistical_hiding epsilon -> 0 <= epsilon -> hiding_error epsilon < 1 / 2 ->
  `|ideal_repeated_game V g attempts rounds fallback observe -
    real_repeated_game V g w rounds fallback observe|
  <= rounds%:R * one_round_error epsilon attempts.
Proof. exact: private_iterated_zk. Qed.

End ZeroKnowledge.

End Blum.
