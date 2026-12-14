(** Assemble the literal root request. Both clock coordinates use the payload
    register; the fixed expression for their combined score fits 32 levels. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds ArithmeticCallBounds ArithmeticBinaryConstructors.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptArithmeticTyping Require Import TypingProgram TypingViews GradeInduction.
From ManuscriptPassLabels Require CertificateLabels.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptPassTelescope Require Import LookupBanks.
From ManuscriptPassVariableDeletion Require Contexts.
From ManuscriptProbeTelescope Require TypedContext TypingInduction.
From ManuscriptPassCertificateCost Require Double.
From ManuscriptDeletionWalk Require Import Invariant Services.
From ManuscriptCompactHit Require Prepared.
From ManuscriptReachPrice Require Guard.
From ManuscriptReachRoot Require Layout.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation le G n m:=(derives G(Le n m)).
Local Abbreviation w:=Layout.request.
Local Abbreviation x:=Layout.coords.
Local Abbreviation ext:=TypingProgram.extend.
Record checked G (p a:env):Type:=CheckRoot{
 judgment:derives G(TypingInduction.judgment p(x a));
 request_inputs:derives G(Invariant.inputs p(x a)(w p a));
 fits:forall j,j<16->le G(w p a j)(p 25);
 price:derives G(Guard.state(p 30)Zero(a 5)(w p a))
}.
Lemma clock G (p:env) (room:le G(p 20)(p 21)):
 le G(Double.ceiling(Double.score(p 20)(p 20)))(it 32(p 21)).
Proof.
 pose proof(ArithmeticTermTowerBounds.expression_bound (Double.ceiling(Double.score(Var 0)(Var 0)))G
 (fun _=>p 20)(p 21)(fun _=>room))as h.
 eapply transitive;[exact h|apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia].
Qed.
Theorem from_rows G p next a (bank:Prepared.bank G p next)
 (body:derives G(Layout.body p a))(operand:derives G(Layout.operand p a))(cuts:derives G(Layout.cuts p a))
 (window:le G(p 20)(p 21))(key:le G(a 10)(Guard.seed(p 30)))(wire:le G(a 11)(Double.ceiling(p 30)))
 (subject:le G(a 13)(p 20))(marks:le G(a 14)(p 20))(family:le G(a 15)(p 20)):
 checked G p a.
Proof.
 pose(env0:=Prepared.fixed _ _ _ bank);pose(old:=and_left _ _ _(Prepared.fees _ _ _ bank)).
 pose(six:=receiver _ p 0 _ eq_refl env0).
 pose(v:=p 30).
 pose(mid:=fun i=>transitive _ _ _ _ (Workspace.field _ _ _ _ _ i(and_left _ _ _ body))old).
 pose(payload:=and_left _ _ _(and_right _ _ _(Prepared.widths _ _ _ bank))).
 assert(cover:forall j,j<=1088->le G(it j v)(p 20)).
 { intros j bound;eapply right_equality;[apply symmetry;exact payload|apply ArithmeticTermTowerBounds.height_monotone;exact bound]. }
 pose(lo:=cover 0 ltac:(lia));pose(er:=cover 108 ltac:(lia)).
 pose(fin:=transitive _ _ _ _ window(transitive _ _ _ _ (ArithmeticTermTowerBounds.increasing 32 G(p 21))(receiver _ p 11 _ eq_refl env0))).
 pose(opkey:=transitive _ _ _ _ key er).
 pose(full:=transitive _ _ _ _ wire (cover 2 ltac:(lia))).
 pose(nfit:=ArithmeticCallBounds.forget_successor _ (a 0) _ (mid 0)).
 pose(D:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.first_bound G GExtend(a 1)(a 3)))(mid 1)).
 pose(A:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.second_bound G GExtend(a 1)(a 3)))(mid 1)).
 pose(E:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.first_bound G GExtend(a 2)(a 4)))(mid 2)).
 pose(i:=transitive _ _ _ _ (ArithmeticCallBounds.forget_successor _ _ _
 (ArithmeticBinaryConstructors.second_bound G GExtend(a 2)(a 4)))(mid 2)).
 pose(credit_room:=ArithmeticTermTowerBounds.increasing 2 G(p 20)).
 pose(rawfit:=receiver _ p 12 _ eq_refl env0).
 pose(mcut:=and_left _ _ _(and_right _ _ _ cuts)).
 constructor;[exact(and_left _ _ _ body)| | |].
 - apply and_intro.
   + apply and_intro.
     * exact(and_intro _ _ _ (transitive _ _ _ _ (mid 6)(transitive _ _ _ _ lo
       (transitive _ _ _ _ fin(receiver _ p 9 _ eq_refl env0))))
       (and_intro _ _ _ subject(and_intro _ _ _ marks family))).
     * apply and_intro;[apply eq_reflexivity|apply and_intro;[apply zero|]].
       apply and_intro.
       -- apply(Contexts.initial G (Invariant.bank p)(p 14)(p 15)(p 22)(a 0)(a 1)(a 2)(a 11)(a 3)(a 4)
           (raw_banks _ p env0)six).
          exact(TypedContext.from_typing _ _ _ _ _ _ _ _ _ _ _ _ six(and_left _ _ _ operand)).
       -- exact(and_intro _ _ _ operand(and_intro _ _ _ (and_right _ _ _ body)cuts)).
   + exact(and_intro _ _ _ credit_room(and_intro _ _ _ (transitive _ _ _ _ opkey credit_room)
       (and_intro _ _ _ (transitive _ _ _ _ (mid 3)(transitive _ _ _ _ lo credit_room))(clock _ _ window)))).
 - pose(up:=fun t (r:le G t v)=>transitive _ _ _ _ r(transitive _ _ _ _ lo fin)).
   pose(pay:=fun t (r:le G t(p 20))=>transitive _ _ _ _ r fin).
   intros j hj;destruct j as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|j]]]]]]]]]]]]]]]];try lia.
   + apply zero.
   + exact(up _ nfit).
   + apply zero.
   + exact(up _ D).
   + exact(up _ E).
   + exact(pay _ full).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 1 mcut)rawfit).
   + exact(up _ A).
   + exact(up _ i).
   + exact(pay _ opkey).
   + exact(transitive _ _ _ _ (Workspace.field _ _ _ _ _ 2 mcut)rawfit).
   + exact(pay _ subject).
   + exact(pay _ marks).
   + exact(pay _ family).
   + exact fin.
   + exact fin.
 - apply Guard.root;[exact(mid 3)|exact wire|].
   pose(up:=fun t (r:le G t v)=>transitive _ _ _ _ r(ArithmeticTermTowerBounds.increasing 108 G v)).
   unfold Guard.carried.
   repeat match goal with
    | |-Install.fit _ _ (_::_)=>apply Conversion.cons_fit
    | |-Install.fit _ _ []=>exact(Conversion.nil_fit _ _)
   end;[exact(up _ D)|exact(up _ E)|exact key|exact(up _ A)|exact(up _ i)].
Qed.
Print Assumptions from_rows.
