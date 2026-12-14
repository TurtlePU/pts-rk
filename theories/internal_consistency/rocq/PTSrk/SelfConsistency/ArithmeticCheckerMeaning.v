(** Standard interpretation of every opcode in the fixed arithmetic checker
    program. These meanings are external verification targets, not primitives
    in its arithmetic trace formula. *)
From Stdlib Require Import Lists.List PArith.Pnat NArith.NArith.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context.
From PTSrk.SelfConsistency Require Import StructuralCodes CodeSubstitution ContextLookupCodes
 ExplicitRuleCodes ExplicitProofChecker ExplicitBinaryProofs ProofBinaryCodec
 ElementaryArithmeticSyntax ArithmeticTreeCodes ArithmeticHornProofs ArithmeticCheckerProgram
 ArithmeticCheckerOperations.
Import ListNotations.
Module ArithmeticCheckerMeaning.
Import ContextLookupCodes.ContextLookupCodes ExplicitRuleCodes.ExplicitRuleCodes
 ExplicitProofChecker.ExplicitProofChecker ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerOperations.ArithmeticCheckerOperations.
Definition enc:=ArithmeticTreeCodes.encode.
Definition meaning op args:Prop:=match op,args with
 |Positive,[c;n]=>exists p,enc(encode_positive p)=c /\ Pos.to_nat p=n
 |Natural,[c;n]=>enc(encode_nat n)=c
 |Scope,[n;c]=>exists t:Term nat n,enc(encode_term t)=c
 |Context,[n;g]=>exists G:Ctx nat n,enc(encode_ctx G)=g
 |Shift,[k;c;d]=>exists a b,enc a=c /\ enc b=d /\ raw_rename(shift_index k)a=Some b
 |Substitute,[k;u;c;d]=>exists v a b,enc v=u /\ enc a=c /\ enc b=d /\ raw_replace(replacement k v)a=Some b
 |Lookup,[g;i;A]=>exists G B,enc G=g /\ enc B=A /\ raw_lookup G i=Some B
 |Maximum,[a;b;m]=>Nat.max a b=m
 |Rule,[r;j;ps]=>exists ri,enc(encode_instance ri)=r /\
    enc(encode_judgment(conclusion ri))=j /\ enc(encode_list(map encode_judgment(premises ri)))=ps
 |Children,[ps;js]=>exists qs cs,enc(encode_list cs)=ps /\
    enc(encode_list(map encode_judgment qs))=js /\ Forall2 quotes qs cs
 |Tree,[c;j]=>exists q t,enc t=c /\ enc(encode_judgment q)=j /\ quotes q t
 |Binary,[c;p;l]=>exists t,enc t=c /\ ProofBinaryCodec.encode t=p /\ length(ProofBinaryCodec.binary t)=l
 |ProofQuery,[p]=>ExplicitBinaryProofs.proof_check p=true
 |BottomQuery,[p]=>ExplicitBinaryProofs.proof_of_bottom p=true
 |Code,[c]=>exists t,enc t=c
 |_,_=>False end.
Definition correct x:=forall op args,call op args=x->meaning op args.
Lemma correct_call op args:correct(call op args)<->meaning op args.
Proof.
 split;[intro H;apply H;reflexivity|intros H oq ys E].
 apply call_injective in E as[-> ->];exact H.
Qed.
Definition clause_valid(c:ArithmeticHornProofs.clause):Prop:=forall v,
 List.Forall(ArithmeticHornProofs.satisfies v)(ArithmeticHornProofs.guards c)->
 List.Forall(fun t=>correct(ElementaryArithmeticSyntax.term_value v t))(ArithmeticHornProofs.premises c)->
 correct(ElementaryArithmeticSyntax.term_value v(ArithmeticHornProofs.head c)).
Lemma correct_constructor op args body tests:
 (forall v,Forall(ArithmeticHornProofs.satisfies v)tests->
  Forall(fun t=>correct(ElementaryArithmeticSyntax.term_value v t))body->
  meaning op(map(ElementaryArithmeticSyntax.term_value v)args))->
 clause_valid(make op args body tests).
Proof. intros H v HG HP;cbn [make ArithmeticHornProofs.head];rewrite invoke_value;apply correct_call,H;assumption. Qed.
End ArithmeticCheckerMeaning.
Print Assumptions ArithmeticCheckerMeaning.correct_call.
