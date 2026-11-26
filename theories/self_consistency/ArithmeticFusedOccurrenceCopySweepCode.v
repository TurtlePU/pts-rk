(** A bounded record of an annotated lambda's interface on both sides of
    one physical pass. The term and the stamp for each body refer to the
    very same rank observer as the pass. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticContextInsertionSyntax ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticBinaryConstructors ArithmeticCallSyntax
 ArithmeticOccurrenceRouteAlternatives ArithmeticRankedRedexProgram ArithmeticUniformStampObservers ArithmeticUniformSweepActions
 ArithmeticRankedOccurrenceInduction ArithmeticTypedEnvironmentSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedOccurrenceCopySweepCode.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation lam:=(binary TLam). Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size. Local Abbreviation entry:=ArithmeticRankedRedexProgram.fact.
Local Abbreviation test:=ArithmeticRankedOccurrenceInduction.test. Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.

Definition side V R n t l i j (s:fs) k:=
 And (Eq t (lam (s k)(s (1+k))))
 (And (Eq l (bind (s(2+k)) i (s(3+k))(s(4+k))))
 (entry R V (s(5+k))(Succ n)(s(1+k))(s(4+k)) j (s(6+k)))).
Definition both (p:fs) t l n u a (s:fs):=
 And (side (p 0)(p 1)n t l (s 0)(s 1)s 2)
     (side (p 0)(p 1)n u a (s 0)(s 1)s 9).
Definition language:ArithmeticOccurrenceRouteAlternatives.language.
Proof.
 refine (ArithmeticOccurrenceRouteAlternatives.Cases (fun _=>16)(fun _=>both) _ _ _ _).
 - intros b p q t l n u a s v E H;unfold both,side;cbn [Nat.add];rewrite !(E 0),!(E 1).
   do 16 (match goal with |-context[s ?i]=>rewrite (H i) by lia end);reflexivity.
 - intros;unfold both,side,bind;cbn [rename_formula];rewrite !ArithmeticBinaryConstructors.binary_rename,
   !ArithmeticCallSyntax.pair_rename,!ArithmeticRankedRedexProgram.fact_rename;reflexivity.
 - intros;unfold both,side,bind;cbn [subst_formula];rewrite !ArithmeticContextInsertionSyntax.binary_subst,
   !ArithmeticCallSyntax.pair_subst,!ArithmeticRankedRedexProgram.fact_subst;reflexivity.
 - intros;unfold both,side;repeat first [apply ArithmeticCheckerFacts.fact_bounded|apply bounded_eq|apply bounded_and].
Defined.
Definition options (p:fs)(i:nat):=match i with 0=>rank p|_=>p 4 end.
Definition packet p n t l u a:=ArithmeticOccurrenceRouteAlternatives.branch language true (options p) t l n u a.
Definition keeps p n t l u a:=Imp (lambda t) (packet p n t l u a).
Lemma keeps_ext p q n t l u a (E:forall i,p i=q i):keeps p n t l u a=keeps q n t l u a.
Proof. unfold keeps,packet;f_equal;apply ArithmeticOccurrenceRouteAlternatives.branch_ext;intros [|i];[unfold options,rank;repeat rewrite E;reflexivity|apply E]. Qed.
Lemma keeps_ren p n t l u a f:rename_formula f (keeps p n t l u a)=keeps (ren f p)(rn f n)(rn f t)(rn f l)(rn f u)(rn f a).
Proof. unfold keeps,packet;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticOccurrenceRouteAlternatives.branch_ren.
 reflexivity.
Qed.
Lemma keeps_sub p n t l u a f:subst_formula f (keeps p n t l u a)=keeps (sub f p)(st f n)(st f t)(st f l)(st f u)(st f a).
Proof. unfold keeps,packet;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.lambda_subst,ArithmeticOccurrenceRouteAlternatives.branch_sub.
 reflexivity.
Qed.
Lemma keeps_bounded p n t l u a:bounded (keeps p n t l u a).
Proof. apply bounded_imp;[apply ArithmeticTypedEnvironmentSyntax.lambda_bounded|apply ArithmeticOccurrenceRouteAlternatives.branch_bounded]. Qed.
End ArithmeticFusedOccurrenceCopySweepCode.
