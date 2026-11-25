(** Equal-grade returns descend in the original typing table. The initial
    occurrence is reconstructed from the actual later call. Re-entry can
    instead reuse either child occurrence in the same branch history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticTypedEnvironmentSyntax
 ArithmeticHereditaryNormalSetup ArithmeticFormulaActions ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer
 ArithmeticGuardedReturnPlateau ArithmeticGuardedPlateauSource ArithmeticGuardedPlateauChildren ArithmeticTypingRowDescent
 ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticFactTransport ArithmeticBinaryConstructors ArithmeticSourceModelWitnesses.
Module ArithmeticGuardedPlateauDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticEquality.ArithmeticEquality
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row. Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend).
Local Abbreviation sort:=(unary TSort). Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation rn:=rename_term.
Local Abbreviation lower:=ArithmeticTypingRowDescent.result. Local Abbreviation common:=ArithmeticGuardedPlateauSource.common.
Local Abbreviation low:=ArithmeticTypingRowDescent.carrier. Local Abbreviation code:=ArithmeticGuardedPlateauSource.code.
Definition key n D t T:=query Typing [n;D;t;T].
Lemma key_ren n D t T f:rn f (key n D t T)=key (rn f n) (rn f D) (rn f t) (rn f T).
Proof. unfold key,query;rewrite ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition recurred G O j x y (eq:derives G (Eq x y)) (h:derives G (lower false O j x)):derives G (lower false O j y).
Proof.
 eapply ArithmeticTypingRowDescent.use_point;[exact h|]. intros J f move table L ht hl entry.
 rewrite ArithmeticTypingRowDescent.result_ren. eapply ArithmeticTypingRowDescent.introduce_point;[exact ht|exact hl|].
 apply and_intro;[exact (and_left _ _ _ entry)|]. eapply ArithmeticCallCongruence.member_equal;[exact (move _ eq)|exact (and_right _ _ _ entry)].
Defined.
Definition earlier G O j n D a t T table L A B da db cert
 (s:ArithmeticGuardedPlateauChildren.siblings G O j n D a t T table L A B da db cert):
 derives G (And (lower false O j (key (Succ n) (ext D A) t B))
                (lower false O j (key (Succ n) (ext D A) B (sort db)))).
Proof.
 apply and_intro;eapply ArithmeticTypingRowDescent.introduce_point;
 [exact (ArithmeticGuardedPlateauChildren.table_room s)|exact (ArithmeticGuardedPlateauChildren.last_room s)| |
  exact (ArithmeticGuardedPlateauChildren.table_room s)|exact (ArithmeticGuardedPlateauChildren.last_room s)|].
 - apply and_intro;[exact (ArithmeticGuardedPlateauChildren.clock s)|exact (and_right _ _ _ (ArithmeticGuardedPlateauChildren.body s))].
 - apply and_intro;[exact (ArithmeticGuardedPlateauChildren.clock s)|exact (and_right _ _ _ (ArithmeticGuardedPlateauChildren.classifier s))].
Defined.
Section Consecutive.
Context (G:list formula) (P Q S:parameters) (s v:nat->term) (b x h y d c x1 h1 y1 d1 A u:term)
 (mq:derives G (conditions Q)) (ms:derives G (conditions S))
 (i:derives G (inc P S)) (i1:derives G (inc Q S))
 (older:derives G (row P s b x h y d)) (later:derives G (row Q v c x1 h1 y1 d1))
 (depth:derives G (Eq (s 0)(v 0))) (ctx:derives G (Eq (s 1)(v 1)))
 (cls:derives G (Eq (s 6)(pi (v 3)(v 4)))) (returned:derives G (Eq (v 5)(lam A u)))
 (plateau:derives G (Le (s 10)(v 10))).
Let n:=Succ (v 0). Let D:=ext (v 1)(v 3). Let T:=v 4.
Let typed:=and_left _ _ _ (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ later))).
Definition step j (fits:derives G (Le (Succ j) (low Q))) (entry:derives G (lower false Q (Succ j) (key n D c T))) goal
 (use:forall J f ann body,mv G J f->derives J (Eq (rn f c) (lam ann body))->
 derives J (common (rename_parameters f Q) (rn f j) (rn f n) (rn f D) ann body (rn f T))->derives J (rename_formula f goal)):
 derives G goal.
Proof.
 eapply (ArithmeticGuardedReturnPlateau.plateau G P Q S s v b x h y d c x1 h1 y1 d1 ms i i1 older later depth ctx cls A u goal mq returned plateau).
 intros J f ann t move literal;eapply (use J f ann t move literal).
 pose proof (move _ entry) as row1;rewrite ArithmeticTypingRowDescent.result_ren,key_ren in row1.
 pose proof (move _ typed) as typed1;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename in typed1.
 assert (eq0:derives J (Eq (key (rn f n) (rn f D) (rn f c) (rn f T)) (code (rn f n) (rn f D) ann t (rn f T)))).
 { eapply ArithmeticFactTransport.call_equal;repeat first [split|exact literal|apply eq_reflexivity|exact tt]. }
 eapply ArithmeticGuardedPlateauSource.descend;[exact (move _ fits)| |eapply recurred;[exact eq0|exact row1]].
 eapply left_equality;[apply successor;exact eq0|exact (and_left _ _ _ typed1)].
Defined.
Definition initial goal
 (use:forall J f ann body,mv G J f->derives J (Eq (rn f c) (lam ann body))->
 derives J (common (rename_parameters f Q) (rn f (normal_bound Q)) (rn f n) (rn f D) ann body (rn f T))->derives J (rename_formula f goal)):
 derives G goal.
Proof. eapply step;[apply reflexive|exact (ArithmeticTypingRowDescent.from_typing _ _ _ _ _ _ mq typed)|exact use]. Defined.
End Consecutive.
End ArithmeticGuardedPlateauDescent.
Print Assumptions ArithmeticGuardedPlateauDescent.earlier.
Print Assumptions ArithmeticGuardedPlateauDescent.initial.
