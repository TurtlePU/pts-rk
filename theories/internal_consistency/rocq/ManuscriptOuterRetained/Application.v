(** Install the principal application in a private model that contains the
    two actual addresses. Only its selected key is charged to the pass. *)
From Stdlib Require Import List.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerFacts ArithmeticAdditionCancellation
 ArithmeticArgumentPruning ArithmeticTypedSourceApplicationRules ArithmeticCallSyntax ArithmeticBinaryConstructors
 ArithmeticDigitBounds ArithmeticModelCarrier ArithmeticFactTransport.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptPositiveRouting Require HitTyping Settings.
From ManuscriptPricedReturn Require Site.
From ManuscriptHitCommon Require Receiver.
From ManuscriptReachSetup Require Models.
From ManuscriptPassJoins Require CertificateJoin.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOuterRetained Require Site.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality.
Local Abbreviation rn:=rename_term.
Local Abbreviation act f:=(mapped(rn f)).
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation ap:=TypingProgram.ap.
Definition key (a t:env):=CertificateJoin.app_code(a 3)(a 4)(a 5)(a 6)(t 2)(t 4)(t 11)(t 12).
Definition type_site(a t:env) T:=CertificateJoin.type_address(a 0)(a 1)(a 2)(key a t)(ap(t 2)(t 4))T(a 12).
Definition label_site(a t:env):=CertificateJoin.label_address(key a t)(ap(t 3)(t 5)).
Definition width(e a t:env) O T:=Add(Add(Receiver.seed(e 2)(e 6)(e 8))O)(Add(type_site a t T)(label_site a t)).

Local Lemma install G e a t O S T U P H K (s:Site.input G e a t)
 (old:derives G(model O S(Succ O)))(cut:derives G(fact S(Succ O)Substitute[Zero;t 4;a 6;T]))
 (dst:Receiver.worlds G U P H K)(sufficient:le G(width e a t O T)U):
 derives G(CertificateLabels.paired U K U H(a 0)(a 1)(a 2)(key a t)(t 6)(t 7)T(a 12)).
Proof.
 pose(M:=Site.models s).
 pose(src:=ManuscriptPricedReturn.Site.destination G e M).
 pose(a0:=Add(Receiver.seed(e 2)(e 6)(e 8))O);pose(b:=Add(type_site a t T)(label_site a t)).
 pose(left:=transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G a0 b)sufficient).
 pose(right:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G a0 b)sufficient).
 pose(inc:=Receiver.larger _ _ _ _ _ _ (Receiver.source G(e 2)(e 6)(e 8))
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G _ O)left)).
 pose(o:=transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G _ O)left).
 pose(fn:=Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst inc(Site.operator s)).
 pose(arg:=Receiver.pair _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ src dst inc(Site.operand s)).
 pose(orig:=Site.original(Site.physical_rows s)).
 assert(guard:forall i op xs,nth_error(TypingProgram.original TypingProgram.elim_app a)i=Some(op,xs)->
   derives G(fact P(Succ U)op xs)).
 { intros i op xs found;apply(Receiver.raw_row _ _ _ _ _ _ _ _ _ _ _ _ _ src dst inc).
   exact(Settings.original G e M op xs(orig i op xs found)). }
 pose(written:=CertificateJoin.application G U H U K U P(a 0)(a 1)(a 2)(a 3)(a 4)(a 5)(a 6)
   (t 2)(t 4)(t 11)(t 12)(t 3)(t 5)(a 11)(a 12)(a 13)T
   (Models.six dst)(Models.labels dst)(reflexive _ _)(reflexive _ _)fn arg
   (guard 0 _ _ eq_refl)(guard 1 _ _ eq_refl)(guard 2 _ _ eq_refl)
   (ArithmeticModelCarrier.original_fact _ _ _ _ _ _ _ o old(Models.raw dst)cut)
   (transitive _ _ _ _ (ArithmeticAdditionCancellation.extend_right G _ _)right)
   (transitive _ _ _ _ (ArithmeticDigitBounds.extend_left G _ _)right)).
 pose(shape:=Site.shape G e a t s);apply and_intro.
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [a 0;a 1;a 2;key a t;ap(t 2)(t 4);T;a 12]);[|exact(and_left _ _ _ written)].
   repeat split;first[apply eq_reflexivity|exact(and_left _ _ _ shape)|exact tt].
 - eapply(ArithmeticFactTransport.transport _ _ _ _ [key a t;ap(t 3)(t 5)]);[|exact(and_right _ _ _ written)].
   repeat split;first[apply eq_reflexivity|exact(and_right _ _ _ shape)|exact tt].
Qed.

Lemma key_ren a t f:rn f(key a t)=key(act f a)(act f t).
Proof. unfold key,CertificateJoin.app_code,TypingProgram.node;
 rewrite ArithmeticArgumentPruning.unary_rename,ArithmeticTypedSourceApplicationRules.codes_rename;reflexivity. Qed.
Lemma width_ren e a t O T f:rn f(width e a t O T)=width(act f e)(act f a)(act f t)(rn f O)(rn f T).
Proof. unfold width,type_site,label_site,CertificateJoin.type_address,CertificateJoin.label_address;cbn [rename_term].
 rewrite !ArithmeticCallSyntax.invoke_rename;cbn [map];rewrite !key_ren;unfold ap;rewrite !ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Theorem with_row G e a t O S T Z (site:Site.input G e a t)
 (old:derives G(model O S(Succ O)))(cut:derives G(fact S(Succ O)Substitute[Zero;t 4;a 6;T]))
 (use:forall J f,TypingViews.moves G J f->forall U P H K,Receiver.worlds J U P H K->
 derives J(CertificateLabels.paired U K U H(rn f(a 0))(rn f(a 1))(rn f(a 2))(key(act f a)(act f t))
  (rn f(t 6))(rn f(t 7))(rn f T)(rn f(a 12)))->derives J(rename_formula f Z)):derives G Z.
Proof.
 eapply(Receiver.allocate G(width e a t O T));intros J f m P H K _ _ _ dst.
 pose proof(m _ old)as raw;rewrite model_rename in raw.
 pose proof(m _ cut)as row;rewrite fact_rename in row.
 apply(use J f m _ P H K dst).
 eapply (install J(act f e)(act f a)(act f t)(rn f O)(rn f S)(rn f T));[exact(Site.move _ _ _ _ _ _ m site)|exact raw|exact row|exact dst|rewrite width_ren;apply reflexive].
Qed.
Print Assumptions with_row.
