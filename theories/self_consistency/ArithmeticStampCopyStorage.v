(** A single elementary observer stores all decoration-copy rows for a ranked
    substitution. Its capacity uses the two rank carriers and the raw checker. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticAdditionCancellation ArithmeticDigitBounds ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankedCompactRows ArithmeticRankedSubstitutionRequest ArithmeticRankedSubstitutionFrame ArithmeticRankedSubstitutionNodeData ArithmeticRankedSubstitutionResult ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses ArithmeticStampCopyProgram ArithmeticStampCopyCases ArithmeticStampCopyConstructors ArithmeticStampCopyResult.
Module ArithmeticStampCopyStorage.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rq:=ArithmeticRankedSubstitutionRequest.request.
Local Abbreviation src:=ArithmeticRankedRedexCases.source.
Local Abbreviation stamp:=ArithmeticRankedRedexCases.stamp.
Local Abbreviation grade:=ArithmeticRankedRedexCases.grade.
Local Abbreviation flag:=ArithmeticRankedRedexCases.flag.
Local Abbreviation shape:=ArithmeticRankedSubstitutionNodeData.shape.
Local Abbreviation csrc:=ArithmeticStampCopyProgram.source.
Local Abbreviation cstamp:=ArithmeticStampCopyProgram.stamp.
Local Abbreviation cres:=ArithmeticStampCopyProgram.result.
Local Abbreviation cq:=ArithmeticStampCopyProgram.query.
Local Abbreviation cnd:=ArithmeticStampCopyProgram.Binder.
Local Abbreviation capp:=ArithmeticStampCopyProgram.AppNode.
Local Abbreviation check:=ArithmeticCheckerFacts.fact.
Definition scalar (p:fs):=Add (p 0) (Add (p 4) (Add (p 11) (p 13))).
Definition cost (p:fs):=let w:=scalar p in cq w w w w w.
Definition params (p:fs) i:=match i with 0=>p 37|1=>p 38|2=>p 14|_=>Succ(p 13) end.
Record tables G p:=Tables { graph:derives G (ArithmeticStampCopyCases.model_at (params p)); room:derives G (Le (cost p) (p 37)) }.
Arguments graph {G p} _.
Arguments room {G p} _.
Definition lift G p K f (v:ArithmeticSourceModelWitnesses.extends G K f) (T:tables G p):tables K (ren f p).
Proof. constructor;[pose proof (v _ (graph T)) as z;unfold ArithmeticStampCopyCases.model_at in z;rewrite ArithmeticStampCopyProgram.model_rename in z;exact z|exact (v _ (room T))]. Defined.
Local Ltac summand:=first [apply reflexive|match goal with |-derives _ (Le _ (Add ?l ?r))=>first [eapply transitive with (t:=l);[summand|apply ArithmeticAdditionCancellation.extend_right]|eapply transitive with (t:=r);[summand|apply ArithmeticDigitBounds.extend_left]] end].
Definition old G p:derives G (Le (p 0) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition fresh G p:derives G (Le (p 4) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition arg G p:derives G (Le (p 11) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition raw G p:derives G (Le (p 13) (scalar p)). Proof. unfold scalar;summand. Defined.
Definition bcut G p r s k j m x u (R:rq G p r s k j m x u):derives G (Le k (scalar p)).
Proof. eapply transitive;[|apply raw];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 13)) Substitute [k;x;src r s;u] 0 (ArithmeticRankedSubstitutionRequest.substitution R)). Defined.
Definition bfield G p r s k j m x u (R:rq G p r s k j m x u) i:derives G (Le (nth i [s 0;s 1;src r s;stamp r s;grade r s;flag r] Zero) (scalar p)).
Proof. eapply transitive;[|apply old];exact (ArithmeticRankedCompactRows.field _ p _ _ _ _ _ _ i (ArithmeticRankedSubstitutionFrame.source (ArithmeticRankedSubstitutionRequest.node R))). Defined.
Definition blocal G p r s k j m x u (R:rq G p r s k j m x u) i (n:i<ArithmeticRankedRedexCases.arity r):derives G (Le (s i) (scalar p)).
Proof. eapply transitive;[|apply old];exact (ArithmeticRankedSubstitutionFrame.locals (ArithmeticRankedSubstitutionRequest.node R) i n). Defined.
Definition bpayload G p m u g o l h (P:derives G (ArithmeticRankedSubstitutionResult.payload p m u g o l h)):derives G (Le l (scalar p)).
Proof. eapply transitive;[|apply fresh];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 4)) Context [p 9;m;u;l;g;h] 3 (and_left _ _ _ (and_right _ _ _ P))). Defined.
Definition bnumeral G p c i (N:derives G (check (p 14) (Succ(p 13)) Natural [c;i])):derives G (Le i (scalar p)).
Proof. eapply transitive;[|apply raw];apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound _ _ (Succ(p 13)) Natural [c;i] 1 N). Defined.
Theorem install G p q (s:fs) (T:tables G p) (L:forall i,i<ArithmeticStampCopyCases.arity q->derives G (Le (s i) (scalar p)))
 (A:derives G (Le (s 0) (scalar p))) (K:derives G (Le (s 1) (scalar p)))
 (U:derives G (Le (csrc q s) (scalar p))) (B:derives G (Le (cstamp q s) (scalar p))) (V:derives G (Le (cres q s) (scalar p)))
 (C:derives G (ArithmeticStampCopyCases.constraints q s)) (F:ArithmeticStampCopyCases.data G q (params p) s):
 derives G (ArithmeticStampCopyCases.entry (params p) (s 0) (s 1) (csrc q s) (cstamp q s) (cres q s)).
Proof.
 eapply ArithmeticStampCopyConstructors.install;[exact (graph T)| | |exact C|exact F].
 - intros i e;eapply transitive;[exact (L i e)|];eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat (scalar p) 5) 0)|exact (room T)].
 - eapply transitive;[|exact (room T)];unfold ArithmeticStampCopyConstructors.head_code,cost,cq,invoke;cbn [tuple_term];repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [apply reflexive|assumption].
Defined.
End ArithmeticStampCopyStorage.
Print Assumptions ArithmeticStampCopyStorage.install.
