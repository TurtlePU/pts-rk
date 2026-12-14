(** Pure root-beta proof rewriting over the ORIGINAL annotated source.
    Structural failure is distinct from resource rejection. The accepted
    theorem identifies the computed output, not a newly chosen certificate.
    No native PTS program or enclosing-binder preservation is asserted. *)
From Stdlib Require Import Lists.List Sorting.Permutation Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping ResourceSubstitutionTransform
  ResourceSubstitutionSplice ResourceSubstitutionRevival.
Import ListNotations.

Module ResourceSubstitutionComputedBeta.
Import ResourceTyping.ResourceTyping ResourceSubstitutionTransform.ResourceSubstitutionTransform.

Inductive rewrite_result :=
| Rewritten (output:code) (used:list(code*code))
| BadRootProof
| BadStream
| WorkerFailure (why:error).

Definition contract_beta {n}(body:Term nat(S n))(input:code) : rewrite_result :=
 match input with
 |Pair(Atom CApplication)(Pair(Pair(Atom CAbstraction)db)ds)=>
   match read_stream ds with
   |None=>BadStream
   |Some qs=>match close_walk 0 body db qs with
     |Done output used _=>Rewritten output used
     |Failed why=>WorkerFailure why end
   end
 |_=>BadRootProof
 end.

Lemma contract_beta_from_walk n(body:Term nat(S n))db ds qs output used :
 read_stream ds=Some qs -> walk 0 body db qs=Done output used [] ->
 contract_beta body(rapp(rabs db)ds)=Rewritten output used.
Proof.
 intros Hr Hw;unfold contract_beta;cbn[rapp rabs];rewrite Hr.
 unfold close_walk;now rewrite Hw.
Qed.

(** Parse the ACTUAL source argument certificates, preserving each entry and
    its context. This supplies worker inputs without choosing new proofs. *)
Lemma infer_args_read_stream selected n(u:Term nat n) As ds D :
 infer_args selected u(fold_right rcons rnil As)ds=Some D ->
 exists qs Ds,read_stream ds=Some qs /\ Inputs selected u As qs Ds /\ concat Ds=D.
Proof.
 revert ds D;induction As as[|A As IH];intros ds D H.
 - destruct ds as[t|h fields];[destruct t;try discriminate|discriminate].
   inversion H;subst D;exists [],[];repeat split;constructor.
 - destruct ds as[t|h fields];[discriminate|].
   destruct h as[t|h a];[destruct t;try discriminate|discriminate].
   destruct fields as[t|q rest];[discriminate|].
   cbn[fold_right infer_args check_args rcons]in H.
   fold(infer_args selected u(fold_right rcons rnil As)rest)in H.
   destruct(infer selected u q)as[[E T]|]eqn:Hq;[|discriminate].
   destruct(infer_args selected u(fold_right rcons rnil As)rest)as[F|]eqn:Hr;
     [|discriminate].
   destruct(code_eqb T A)eqn:He;[|discriminate].
   apply code_eqb_exact in He;subst T;inversion H;subst D.
   destruct(IH rest F Hr)as[qs[Ds[Hp[Hi HC]]]].
   exists(q::qs),(E::Ds);split.
   + cbn[read_stream];now rewrite Hp.
   + split;[constructor;assumption|cbn[concat];now rewrite HC].
Qed.

Lemma bound_arguments_read_stream selected n(u:Term nat n) G ds D :
 infer_args selected u(bound G)ds=Some D ->
 exists qs Ds,read_stream ds=Some qs /\
 Inputs selected u(ResourceSubstitutionSplice.selected_types 0 G)qs Ds /\ concat Ds=D.
Proof.
 rewrite ResourceSubstitutionSplice.bound_selected.
 apply infer_args_read_stream.
Qed.

Theorem accepted_contract_beta_certificate selected n(ann:Term nat n)body u db ds K B :
 infer selected(app(lam ann body)u)(rapp(rabs db)ds)=Some(K,B) ->
 exists output used H,
 contract_beta body(rapp(rabs db)ds)=Rewritten output used /\
 infer selected(subst body u)output=Some(H,B) /\ Permutation H K.
Proof.
 intro Hsrc;cbn[infer rapp rabs]in Hsrc.
 destruct(infer selected body db)as[[G T]|]eqn:Hbody;[|discriminate].
 change(match infer_args selected u(bound G)ds with
   Some D=>Some(outer G++D,T)|None=>None end=Some(K,B))in Hsrc.
 destruct(infer_args selected u(bound G)ds)as[D|]eqn:Hargs;[|discriminate].
 inversion Hsrc;subst K B.
 destruct(bound_arguments_read_stream selected n u G ds D Hargs)
   as[qs[Ds[Hread[Hinputs Hcontexts]]]].
 destruct(walk_subst_at selected 0 n body u db G T qs Ds Hbody Hinputs [])
   as[output[H[Hwalk[Htarget Hsplice]]]].
 rewrite app_nil_r in Hwalk.
 exists output,(combine(ResourceSubstitutionSplice.selected_types 0 G)qs),H.
 split.
 - eapply contract_beta_from_walk;[exact Hread|exact Hwalk].
 - split.
   + exact Htarget.
   + rewrite <-Hcontexts;apply ResourceSubstitutionSplice.splice_zero_permutation;exact Hsplice.
Qed.

(** Acceptance reconstructs the root proof shape and its exact argument
    stream. The returned proof is precisely contract_beta's computed value. *)
Theorem accepted_contract_beta selected n(ann:Term nat n)body u input K B :
 infer selected(app(lam ann body)u)input=Some(K,B) ->
 exists output used H,
 contract_beta body input=Rewritten output used /\
 infer selected(subst body u)output=Some(H,B) /\ Permutation H K.
Proof.
 destruct input as[t|h fields];[discriminate|].
 destruct h as[t|h a];[destruct t;try discriminate|discriminate].
 destruct fields as[t|df ds];[discriminate|].
 destruct df as[t|h db];[discriminate|].
 destruct h as[t|h a];[destruct t;try discriminate|discriminate].
 exact(accepted_contract_beta_certificate selected n ann body u db ds K B).
Qed.

(** These equations test error precedence, literal stream use and skipped
    erasing premises. The unchecked worker does not validate the proof labels. *)
Definition one q:=rcons q rnil.
Definition two p q:=rcons p(one q).
Definition three p q r:=rcons p(two q r).

Theorem missing_replacement A :
 contract_beta(@var nat 1 fzero)(rapp(rabs(rvar A))rnil)=
 WorkerFailure NeedReplacement.
Proof. reflexivity. Qed.
Theorem unused_replacement q :
 contract_beta(@𝓤 nat 1 0)(rapp(rabs rconst)(one q))=
 WorkerFailure UnusedStream.
Proof. reflexivity. Qed.
Theorem malformed_stream q :
 contract_beta(@var nat 1 fzero)
  (rapp(rabs(rvar ground))(rcons q ground))=BadStream.
Proof. reflexivity. Qed.
Theorem malformed_root :
 contract_beta(@var nat 1 fzero)(rabs(rvar ground))=BadRootProof.
Proof. reflexivity. Qed.
Theorem replacement_not_traversed A q :
 contract_beta(@var nat 1 fzero)(rapp(rabs(rvar A))(one q))=
 Rewritten q [(A,q)].
Proof. reflexivity. Qed.
Theorem unsupported_body :
 contract_beta(@Π nat 1(𝓤 0)(𝓤 0))(rapp(rabs rconst)rnil)=
 WorkerFailure UnsupportedProduct.
Proof. reflexivity. Qed.
Theorem malformed_argument_list F :
 contract_beta(@app nat 2(var(fsucc fzero))(var fzero))
  (rapp(rabs(rapp(rvar F)ground))rnil)=WorkerFailure BadArgumentList.
Proof. reflexivity. Qed.
Theorem erased_argument_not_traversed F :
 contract_beta(@app nat 2(var(fsucc fzero))(Π(𝓤 0)(𝓤 0)))
  (rapp(rabs(rapp(rvar F)rnil))rnil)=
 Rewritten(rapp(rvar F)rnil)[].
Proof. reflexivity. Qed.

Theorem function_first_repeated_arguments F A qf q1 q2 :
 contract_beta(@app nat 1(var fzero)(var fzero))
  (rapp(rabs(rapp(rvar F)(two(rvar A)(rvar A))))(three qf q1 q2))=
 Rewritten(rapp qf(two q1 q2))[(F,qf);(A,q1);(A,q2)].
Proof. reflexivity. Qed.

(** Two genuinely accepted distinct certificates for the same argument and
    same ground result remain two literal replacement occurrences. *)
Definition empty_function:=arrow rnil ground.
Definition unary_function:=arrow(one ground)ground.
Definition binary_function:=arrow(two ground ground)ground.
Definition replacement_term:Term nat 1:=app(var fzero)(𝓤 0).
Definition first_replacement:=rapp(rvar empty_function)rnil.
Definition second_replacement:=rapp(rvar unary_function)(one rconst).
Theorem distinct_accepted_replacements :
 first_replacement<>second_replacement /\
 infer 0 replacement_term first_replacement=Some([(0,empty_function)],ground) /\
 infer 0 replacement_term second_replacement=Some([(0,unary_function)],ground).
Proof. split;[discriminate|split;reflexivity]. Qed.
Theorem equal_labels_keep_distinct_slots :
 contract_beta(@app nat 2(var(fsucc fzero))(var fzero))
  (rapp(rabs(rapp(rvar binary_function)(two(rvar ground)(rvar ground))))
    (two first_replacement second_replacement))=
 Rewritten(rapp(rvar binary_function)(two first_replacement second_replacement))
  [(ground,first_replacement);(ground,second_replacement)].
Proof. reflexivity. Qed.
Theorem equal_labels_accepted_source_and_output :
 let body:=@app nat 2(var(fsucc fzero))(var fzero) in
 let input:=rapp(rabs(rapp(rvar binary_function)(two(rvar ground)(rvar ground))))
   (two first_replacement second_replacement) in
 let output:=rapp(rvar binary_function)(two first_replacement second_replacement) in
 let G:=[(0,binary_function);(0,empty_function);(0,unary_function)] in
 infer 0(app(lam(𝓤 0)body)replacement_term)input=Some(G,ground) /\
 infer 0(subst body replacement_term)output=Some(G,ground).
Proof. split;reflexivity. Qed.

(** The pure operation also runs on rejected inputs. Its concrete behavior
    realizes the existing revival boundary; it does not preserve rejection. *)
Theorem computed_revival (ann:Term nat 1) :
 contract_beta ResourceSubstitutionRevival.body ResourceSubstitutionRevival.source_proof=
  Rewritten ResourceSubstitutionRevival.target_proof
    [(ResourceSubstitutionRevival.F,ResourceSubstitutionRevival.argument_proof)] /\
 infer 0(ResourceSubstitutionRevival.source ann)ResourceSubstitutionRevival.source_proof=None /\
 infer 0 ResourceSubstitutionRevival.target ResourceSubstitutionRevival.target_proof=
  Some(ResourceSubstitutionRevival.common_context,ground).
Proof.
 split;[reflexivity|split].
 - apply ResourceSubstitutionRevival.source_rejects.
 - apply ResourceSubstitutionRevival.target_accepts.
Qed.

(** Four literal source sites, including the lambda annotation, use only
    three resource proofs. The inner resource occurrence is lifted past y. *)
Definition triple_body {n}(j:Fin n):Term nat(S n):=
 app(app(app(var(fsucc j))(var fzero))
   (lam(var fzero)(var(fsucc fzero))))(var fzero).
Definition triple_input F A B C q1 q2 q3:=
 rapp(rabs(rapp(rapp(rapp(rvar F)(one(rvar A)))
   (one(rabs(rvar B))))(one(rvar C))))(three q1 q2 q3).
Definition triple_output F q1 q2 q3:=
 rapp(rapp(rapp(rvar F)(one q1))(one(rabs q2)))(one q3).
Theorem triple_computed n(j:Fin n) F A B C q1 q2 q3 :
 contract_beta(triple_body j)(triple_input F A B C q1 q2 q3)=
 Rewritten(triple_output F q1 q2 q3)[(A,q1);(B,q2);(C,q3)].
Proof. reflexivity. Qed.
Theorem triple_original_substitution n(j:Fin n)(u:Term nat n) :
 subst(triple_body j)u=
 app(app(app(var j)u)(lam u(shift u)))u.
Proof. reflexivity. Qed.
Fixpoint source_sites {n}(k:nat)(t:Term nat n):nat:=
 match t with
 |𝓤 _=>0
 |var i=>if Nat.eqb(fin_number i)k then 1 else 0
 |Π A B|lam A B=>source_sites k A+source_sites(S k)B
 |app f x=>source_sites k f+source_sites k x end.
Theorem triple_four_source_sites : source_sites 0(triple_body(@fzero 0))=4.
Proof. reflexivity. Qed.

End ResourceSubstitutionComputedBeta.
Print Assumptions ResourceSubstitutionComputedBeta.accepted_contract_beta.
Print Assumptions ResourceSubstitutionComputedBeta.contract_beta_from_walk.
Print Assumptions ResourceSubstitutionComputedBeta.function_first_repeated_arguments.
Print Assumptions ResourceSubstitutionComputedBeta.distinct_accepted_replacements.
Print Assumptions ResourceSubstitutionComputedBeta.triple_computed.
Print Assumptions ResourceSubstitutionComputedBeta.triple_original_substitution.
Print Assumptions ResourceSubstitutionComputedBeta.triple_four_source_sites.
