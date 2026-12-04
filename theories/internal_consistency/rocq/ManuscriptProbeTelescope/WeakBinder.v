(** Extend both mapped telescopes by the same newest declaration. The
    receiving type context carries an original serialization certificate. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCallSyntax ArithmeticContextInsertionSyntax ArithmeticTermTowerBounds ArithmeticCallBounds
 ArithmeticSerializationSyntax ArithmeticSerializationStructural ArithmeticSerializationBounds.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingRows.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptPassPreservation Require VariablePremises.
From ManuscriptProbeDepth Require DepthRoom DepthEndpoint DomainScope.
From ManuscriptProbeTelescope Require Import WeakState.
From ManuscriptProbeTelescope Require ContextSize TypeMap GradeMap.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation ext:=TypingProgram.extend.
Local Abbreviation cert:=ArithmeticSerializationSyntax.certificate.
Local Abbreviation limit:=ArithmeticSerializationBounds.limit.

Local Lemma telescope G X K U P b n F L A k g y
 (M:derives G(TypingProgram.model X P(Succ U)K))(price:derives G(Le(Workspace.price b)X))
 (fit:Workspace.small G (fun j=>nth j [Succ n;F;L;A;k;g;y] Zero) b)
 (pre:derives G(VariablePremises.wf X K(Succ n)F L))
 (decl:derives G(fact K(Succ X)Code[Succ n;A;y]))(grade:derives G(fact P(Succ U)Natural[k;g])):
 derives G(VariablePremises.wf X K(Succ(Succ n))(ext F A)(ext L g)).
Proof.
 pose(a:=fun j=>nth j [Succ n;F;L;A;k;g;y] Zero).
 apply(TypingRows.install _ X P(Succ U)K ctx_cons a M).
 - intros j _;eapply transitive;[apply fit|eapply transitive;[apply ArithmeticTermTowerBounds.increasing|exact price]].
 - apply and_intro;[exact pre|apply and_intro;[exact decl|apply eq_reflexivity]].
 - apply and_intro;[exact grade|apply eq_reflexivity].
 - apply eq_reflexivity.
 - pose(t:=invoke Children [Succ(Var 0);ext(Var 1)(Var 3);ext(Var 2)(Var 5)]).
   pose proof(Workspace.pay G t a b ltac:(vm_compute;lia) fit) as paid.
   unfold t,ext in paid;rewrite ArithmeticCallSyntax.invoke_subst in paid;cbn [map] in paid;
   rewrite !ArithmeticContextInsertionSyntax.binary_subst in paid.
   exact(transitive _ _ _ _ paid price).
Qed.

Theorem lift G p n D E F L A k g y
 (R:derives G(resources p))(C:derives G(context p n D E F L))
 (er:derives G(fact(p 1)(Succ(p 0))Code[n;A;y]))
 (natrow:derives G(fact(p 2)(Succ(p 3))Natural[k;g]))
 (depth:derives G(Le(Succ n)(p 0)))(domain:derives G(Le A(p 0)))(grade:derives G(Le g(p 0))):
 derives G(context p(Succ n)(ext D A)(ext E g)(ext F A)(ext L g)).
Proof.
 pose proof(and_left _ _ _ R) as tables.
 pose proof(and_left _ _ _(and_right _ _ _ R)) as scope_space.
 pose proof(and_right _ _ _(and_right _ _ _ R)) as bounds.
 assert(Vb:derives G(Le(p 0)(p 10))) by(apply ArithmeticCallBounds.forget_successor;take bounds).
 assert(Xb:derives G(Le(ContextSize.ceiling(p 0))(p 10))) by(take bounds).
 assert(nfit:derives G(Le n(p 0))) by(apply ArithmeticCallBounds.forget_successor,depth).
 pose proof(and_left _ _ _ C) as sizes.
 pose proof(ContextSize.lift _ _ _ _ _ _ _ sizes domain grade) as next_sizes.
 assert(Fb:derives G(Le F(p 10))) by(eapply transitive;[exact(ContextSize.fits _ _ _ _ nfit (and_left _ _ _ sizes))|exact Xb]).
 assert(Lb:derives G(Le L(p 10))) by(eapply transitive;[exact(ContextSize.fits _ _ _ _ nfit (and_right _ _ _ sizes))|exact Xb]).
 assert(FAb:derives G(Le(ext F A)(p 10))) by(eapply transitive;[exact(ContextSize.fits _ _ _ _ depth(and_left _ _ _ next_sizes))|exact Xb]).
 assert(Ab:derives G(Le A(p 10))) by(exact(transitive _ _ _ _ domain Vb)).
 assert(gb:derives G(Le g(p 10))) by(exact(transitive _ _ _ _ grade Vb)).
 assert(serialize:forall t,derives G(Le t(p 10))->derives G(Le(limit t)(p 6))).
 { intros t fit;eapply transitive;[apply ArithmeticSerializationBounds.limit_monotone,fit|take bounds]. }
 assert(receiver:derives G(model(p 6)(p 7)(Succ(p 6)))) by(take tables).
 assert(decl:derives G(cert(p 6)(p 7)A)).
 { eapply(DomainScope.binary G (p 0)(p 1)(p 3)(p 2)(p 8)(p 9));
   first[exact receiver|exact er|take tables|take scope_space]. }
 assert(prefix:derives G(cert(p 6)(p 7)F)) by(take C).
 apply and_intro;[exact next_sizes|apply and_intro;[|apply and_intro;[|apply and_intro]]].
 - eapply(telescope G (p 4)(p 5)(p 6)(p 7)(p 10)n F L A k g y);[take tables|take bounds| |take C| |].
   + intros [|[|[|[|[|[|[|j]]]]]]];cbn [nth];
     first[exact(transitive _ _ _ _ depth Vb)|exact Fb|exact Lb|exact Ab|exact gb|
       exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 er)Vb)|
       exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 0 natrow)ltac:(take bounds))|
       destruct j;apply zero].
   + eapply(DepthEndpoint.code G (p 0)(p 1)(p 3)(p 2)(p 4)(p 5)(p 6)(p 7));
     first[exact er|take tables].
   + exact(DepthRoom.promote _ (service p) _ _ tables natrow).
 - exact(ArithmeticSerializationStructural.binary_certificate _ _ _ GExtend _ _ receiver (serialize _ FAb) prefix decl).
 - eapply(TypeMap.lift _ _ _ _ _ (p 10));[take tables|exact receiver| |take C| |].
   + apply and_intro;[take bounds|apply and_intro;[exact FAb|take bounds]].
   + exact(ArithmeticSerializationStructural.certificate_code _ _ _ _ receiver (serialize _ Fb) prefix).
   + exact(ArithmeticSerializationStructural.certificate_code _ _ _ _ receiver (serialize _ Ab) decl).
 - eapply(GradeMap.lift _ _ (p 2)(Succ(p 3)) _ _ (p 7)(Succ(p 6)) _ (p 10));[take tables|take tables|exact Vb| |take C].
   apply and_intro;[exact Lb|apply and_intro;[exact gb|take bounds]].
Qed.
Print Assumptions lift.
