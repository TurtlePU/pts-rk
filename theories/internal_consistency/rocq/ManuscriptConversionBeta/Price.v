(** Price the written contraction using its three literal raw payloads.
    One source level pays the binder lift and the rebuilt key. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallBounds ArithmeticPairDeductions
 ArithmeticShiftPolynomial ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticEquality.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require Import TypingViews.
From ManuscriptSourceSix Require SignedRows.
From ManuscriptPassCertificateCost Require Double Nested.
From ManuscriptPricedJoin Require Key.
From ManuscriptPricedCuts Require Cut.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation Q:=Double.ceiling.
Local Abbreviation score:=Double.score.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation key:=SignedRows.contraction.
Definition shape:=Key.unary_key SContract(Key.pair(Key.field 0)(Key.pair(Key.field 1)(Key.field 2))).
Lemma shape_fee:Key.fee shape=7. Proof. reflexivity. Qed.
Lemma key_ren a b u f:rn f(key a b u)=key(rn f a)(rn f b)(rn f u).
Proof. unfold SignedRows.contraction;rewrite ArithmeticArgumentPruning.unary_rename,!ArithmeticCallSyntax.pair_rename;reflexivity. Qed.
Lemma at_fields G C S k z A b u l ar br ur d j
 (raw:derives G(model C S(Succ C)))(lift:derives G(fact S(Succ C)Shift[Zero;z;l]))
 (ann:derives G(fact S(Succ C)Substitute[k;z;A;ar]))(body:derives G(fact S(Succ C)Substitute[Succ k;l;b;br]))
 (arg:derives G(fact S(Succ C)Substitute[k;z;u;ur]))(active:le G z(Q d))
 (payload:le G(pair_term A(pair_term b u))(Q j)):
 le G(key ar br ur)(Q(score d(Succ j))).
Proof.
 pose(a0:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.left_bound G A(pair_term b u)))payload).
 pose(tail:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G A(pair_term b u)))payload).
 pose(b0:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.left_bound G b u))tail).
 pose(u0:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _(ArithmeticPairDeductions.right_bound G b u))tail).
 pose(next:=transitive _ _ _ _ active(Double.bump 1 G d)).
 pose(l0:=Nested.square _ _ _ _ active(ArithmeticShiftPolynomial.bound _ _ _ _ _ _ raw lift)).
 pose(x:=Cut.accepted G C S k z A ar (Succ d)j raw ann next a0).
 pose(y:=Cut.accepted G C S(Succ k)l b br (Succ d)j raw body l0 b0).
 pose(v:=Cut.accepted G C S k z u ur (Succ d)j raw arg next u0).
 eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;apply symmetry,Double.step|].
 exact(Key.paid shape G(fun i=>nth i[ar;br;ur]Zero)(score(Succ d)j)
   ltac:(intros [|[|[|i]]];first[exact x|exact y|exact v|destruct i;apply zero])).
Qed.
Theorem accepted G C S k z A b u l ar br ur d h
 (raw:derives G(model C S(Succ C)))(lift:derives G(fact S(Succ C)Shift[Zero;z;l]))
 (ann:derives G(fact S(Succ C)Substitute[k;z;A;ar]))(body:derives G(fact S(Succ C)Substitute[Succ k;l;b;br]))
 (arg:derives G(fact S(Succ C)Substitute[k;z;u;ur]))(active:le G z(Q d))(source:le G(key A b u)(Q h)):
 le G(key ar br ur)(Q(score d h)).
Proof.
 eapply(Nested.peel G h(atom SContract)(pair_term A(pair_term b u))_ source).
 intros J f m j pred _ fields.
 pose proof(m _ raw)as src;rewrite model_rename in src.
 pose proof(m _ lift)as L;pose proof(m _ ann)as A';pose proof(m _ body)as B';pose proof(m _ arg)as U'.
 rewrite fact_rename in L,A',B',U'. rewrite !ArithmeticCallSyntax.pair_rename in fields.
 cbn [rename_formula];rewrite key_ren.
 eapply right_equality;[unfold Double.ceiling;do 2 apply exponential;unfold Double.score;apply addition_right,multiplication_right,symmetry,pred|].
 exact(at_fields J _ _ _ _ _ _ _ _ _ _ _ _ j src L A' B' U'(m _ active)fields).
Qed.
Print Assumptions accepted.
