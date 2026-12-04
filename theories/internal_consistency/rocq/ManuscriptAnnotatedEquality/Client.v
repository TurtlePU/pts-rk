(** Install the signed proof from the comparison phase in the prescribed
    typing receiver. The source branch supplies both measured endpoint
    typings; their keys may be larger than the equality key. *)
From Stdlib Require Import List Lia.
From ManuscriptAnnotatedEquality Require Query Fold Clock.
From ManuscriptFinalConv Require Evidence Replay.
From ManuscriptWholePair Require Schema.
From ManuscriptFormedBinder Require Agreement FormationChoice.
From ManuscriptFormationHeight Require Depth DepthView.
From ManuscriptHeightEquality Require TraceEntry.
From ManuscriptArithmeticDecoration Require TagPackets SubjectTags Storage.
From ManuscriptArithmeticTyping Require TypingViews TypingProgram.
From ManuscriptObservationCost Require Import BoundedWalk Payment.
From PTSrk.SelfConsistency Require Import ArithmeticSourcePremiseInduction ArithmeticDigitBounds ArithmeticTypedSourceApplicationRules ArithmeticPairDeductions
 ArithmeticAdditionCancellation ArithmeticArgumentPruning ArithmeticCallBounds.
Import ListNotations StructuralCodes ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax
 ElementaryArithmetic.ElementaryArithmetic ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation t:=Query.trace.
Definition install(t:env) tags W R V H(i:nat):=match i with 0=>t 20|1=>t 21|2=>tags|3=>W|4=>R|5=>V|6=>H
 |S(S(S(S(S(S(S j))))))=>t j end.
Definition side G t tags d C s A (o:Agreement.occurrence G t tags d C s A):=
 Query.side t tags d C s A(Agreement.proof _ _ _ _ _ _ _ o)(Agreement.classifier _ _ _ _ _ _ _ o)
 (Agreement.marks _ _ _ _ _ _ _ o)(Agreement.height _ _ _ _ _ _ _ o).
Lemma receipt G t tags d C s A(o:Agreement.occurrence G t tags d C s A):derives G(side _ _ _ _ _ _ _ o).
Proof. destruct o as [p T l h tr tag dim bound]. apply and_intro;[exact tr|];apply and_intro;[exact tag|].
 exact(and_intro _ _ _ dim bound). Qed.
Local Ltac part:=first[apply reflexive|
 lazymatch goal with |-derives ?G (Le ?s (pair_term ?l ?r))=>first[
 eapply transitive with(t:=l);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.left_bound]|
 eapply transitive with(t:=r);[part|apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound]]end].
Lemma at_stage G e c d C s r T n A B y (raw:derives G(fact(e 1)(Succ(e 0))Tree[c;ej d C s r T]))
 (depth:derives G(fact(t e 1)(Succ(t e 0))Natural[d;n]))
 (left:Agreement.occurrence G(t e)(e 2)d C s A)(right:Agreement.occurrence G(t e)(e 2)d C r B)
 (cap:le G c(t e 8))(digit:derives G(Clock.mark(t e)c y))(rw:le G y(e 3))(sw:le G y(e 5))
 (proof:derives G(Query.task e c(ej d C s r T))):derives G(Evidence.packet(e 5)(e 6)y n A B).
Proof.
 pose(L:=receipt _ _ _ _ _ _ _ left). pose(R:=receipt _ _ _ _ _ _ _ right).
 destruct left as [p X l h old tag dim paid],right as [q Y m k old' tag' dim' paid'].
 pose(v:=fun i=>nth i[d;C;s;r;T;n;A;B;p;X;l;h;q;Y;m;k;y]Zero).
 eapply(Query.read G e c _ v proof).
 - assert(first:le G(t e 0)(Query.limit e)).
   { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticAdditionCancellation.extend_right]. }
   assert(full:le G(Storage.ceiling(t e 0))(Query.limit e)).
   { eapply transitive;[apply ArithmeticDigitBounds.extend_left|apply ArithmeticAdditionCancellation.extend_right]. }
   assert(hfit:le G(t e 8)(Query.limit e)).
   { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|apply ArithmeticDigitBounds.extend_left]. }
   assert(stage:le G(e 5)(Query.limit e)).
   { eapply transitive;[apply ArithmeticAdditionCancellation.extend_right|].
     eapply transitive;apply ArithmeticDigitBounds.extend_left. }
   assert(input:le G(e 0)(Query.limit e))by(do 2(eapply transitive;[apply ArithmeticDigitBounds.extend_left|]);apply ArithmeticDigitBounds.extend_left).
   intros [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|i]]]]]]]]]]]]]]]]] inside;try lia;cbn[v nth].
   1-5:eapply transitive;[|exact input];eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 raw)];cbn [nth];unfold ej,unary;part.
   all:try exact(transitive _ _ _ _ sw stage);try exact(transitive _ _ _ _ paid hfit);try exact(transitive _ _ _ _ paid' hfit).
   all:try solve[eapply transitive;[|exact full];first[exact(Payment.within _ _ _ _ _ 1 tag)|exact(Payment.within _ _ _ _ _ 1 tag')|exact(Payment.within _ _ _ _ _ 2 tag)|exact(Payment.within _ _ _ _ _ 2 tag')]].
   all:eapply transitive;[|exact first].
   all:first[exact(Payment.within _ _ _ _ _ 1 depth)|exact(Payment.within _ _ _ _ _ 0 old)|exact(Payment.within _ _ _ _ _ 0 old')|
    eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 old)];cbn[nth];unfold tj,unary;part|
    eapply transitive;[|exact(Payment.within _ _ _ _ _ 1 old')];cbn[nth];unfold tj,unary;part].
 - exact(and_intro _ _ _(eq_reflexivity _ _)(and_intro _ _ _ depth(and_intro _ _ _ cap(and_intro _ _ _ digit
    (and_intro _ _ _ rw(and_intro _ _ _ sw(and_intro _ _ _ L R))))))).
Qed.
Lemma widen G V H y z n A B (p:derives G(Evidence.packet V H y n A B))(grow:le G y z):
 derives G(Evidence.packet V H z n A B).
Proof. eapply(Evidence.read _ _ _ _ _ _ _ _ p);intros J f m x u ep r;rewrite Evidence.moved.
 eapply Evidence.put;[exact(and_left _ _ _ r)|exact(and_left _ _ _(and_right _ _ _ r))|
 exact(and_left _ _ _(and_right _ _ _(and_right _ _ _ r)))|
 exact(transitive _ _ _ _ (and_right _ _ _(and_right _ _ _(and_right _ _ _ r)))(m _ grow))]. Qed.
Print Assumptions at_stage.

From ManuscriptFullCutApplication Require Choices.
Definition chosen G e tags d C s A i (o:FormationChoice.selected G e tags d C s A i):
 Agreement.occurrence G e tags d C s A.
Proof. destruct o as [p u l h formed measured paid];exact(Agreement.from_formation _ _ _ _ _ _ _ _ _ _ _ _ formed measured paid). Qed.
Local Arguments Replay.receiver {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.six {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.tree {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.equality_cap {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.typing_cap {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.digit {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.decoded {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.raw_room {G t p q z d C n X Y u W R V H}.
Local Arguments Replay.six_room {G t p q z d C n X Y u W R V H}.
Theorem service (cases:Fold.handlers):Replay.service.
Proof.
 intros G trace tags p q z d C n X Y u W R V H A B i j trace_world s L R0.
 pose(e:=install trace tags W R V H).
 assert(w:Fold.world G e)by(exact(Fold.World G e eq_refl eq_refl trace_world(Replay.receiver s)(Replay.six s))).
 pose(orig:=Replay.tree s).
 pose(data:=Fold.run cases G e p(ej d C X Y(unary TSort u))w orig).
 eapply(Clock.before_typing G trace p q 0 z _ ltac:(lia)(Agreement.entry _ _ _ trace_world)(Replay.equality_cap s)
   (Replay.typing_cap s)(Replay.digit s));intros J f m y stage room;rewrite Evidence.moved.
 pose proof(m _ orig)as tr;rewrite fact_rename in tr;cbn [map]in tr;rewrite ArithmeticTypedSourceApplicationRules.ej_rename in tr.
 pose proof(m _ (Replay.decoded s))as dn;rewrite fact_rename in dn.
 pose proof data as result;rewrite <-Query.value in result;pose proof(m _ result)as rec.
 rewrite ArithmeticSourcePremiseInduction.result_rename,Query.value,ArithmeticTypedSourceApplicationRules.ej_rename in rec.
 eapply widen;[|exact room].
 eapply(at_stage J(act f e)(rn f p)(rn f d)(rn f C)(rn f X)(rn f Y)(rn f(unary TSort u))(rn f n)(rn f A)(rn f B)y tr dn).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(chosen _ _ _ _ _ _ _ _ L)).
 - exact(Choices.occurrence_move _ _ _ _ _ _ _ _ _ m(chosen _ _ _ _ _ _ _ _ R0)).
 - exact(m _ (Replay.equality_cap s)).
 - exact stage.
 - exact(transitive _ _ _ _ room(m _ (Replay.raw_room s))).
 - exact(transitive _ _ _ _ room(m _ (Replay.six_room s))).
 - exact rec.
Qed.
Print Assumptions service.
